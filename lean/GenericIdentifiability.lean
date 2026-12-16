import Mathlib

/-!
# Generic identifiability of bilinear layers (Lean skeleton)

Statement: over `ℂ` or `ℝ`, for `d ≥ 33` and `N = round(8d/3)`, generic weights
of a bilinear layer `F(x)=Σₙ (wₙ·x)(vₙ·x)uₙ` determine the neurons up to permutation, rescaling
`(α w, β v, u/(αβ))` and swapping `w ↔ v`.

Layout
* Part 0: the known symmetries preserve the layer.
* Part 1: the fibre of a single neuron.
* Part 2: definitions (parameters, tensors, tangent spaces, genericity).
* Part 3: elementary facts on `symMul`.
* Part 4: polarisation.
* Part 5: injectivity of the Gauss map.
* Part 6: the three `sorry`s: `BC_nondefective`, `MM_identifiable_proj`, `secant_proper`.
* Part 7: arithmetic inequality.
* Part 8: dimension of tangent spaces.
* Part 9: full Terracini rank implies independence of the `zₙ`.
* Part 10: generic independence.
* Part 11: identifiability of the points at the level of vectors.
* Part 12: descent to the symmetry relation.
* Part 13: transfer of genericity from `ℂ` to `ℝ`.
* Part 14: the main theorems.
-/

section Part0
/-! ## Part 0: symmetries of the layer -/

/-- The parameters of a bilinear layer with `N` neurons. -/
structure BilinearLayer (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (N : ℕ) where
  w : Fin N → Module.Dual K V
  v : Fin N → Module.Dual K V
  u : Fin N → V

namespace BilinearLayer

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {N : ℕ}

/-- The function the layer computes: `F(x) = Σₙ (wₙ x)(vₙ x) uₙ`. -/
def eval (P : BilinearLayer K V N) (x : V) : V :=
  ∑ n, (P.w n x * P.v n x) • P.u n

/-! ## Permuting neurons -/

/-- Relabel the neurons by a permutation `σ`. -/
def permute (P : BilinearLayer K V N) (σ : Equiv.Perm (Fin N)) : BilinearLayer K V N :=
  ⟨P.w ∘ σ, P.v ∘ σ, P.u ∘ σ⟩

theorem eval_permute (P : BilinearLayer K V N) (σ : Equiv.Perm (Fin N)) :
    (P.permute σ).eval = P.eval := by
  funext x
  -- a sum over `Fin N` does not care about reindexing by a bijection
  exact Equiv.sum_comp σ (fun n => (P.w n x * P.v n x) • P.u n)

/-! ## Rescaling neurons -/

/-- Rescale neuron `n` by `wₙ ↦ αₙ wₙ`, `vₙ ↦ βₙ vₙ`, `uₙ ↦ (αₙ βₙ)⁻¹ uₙ`. -/
def rescale (P : BilinearLayer K V N) (α β : Fin N → K) : BilinearLayer K V N :=
  ⟨fun n => α n • P.w n, fun n => β n • P.v n, fun n => (α n * β n)⁻¹ • P.u n⟩

theorem eval_rescale (P : BilinearLayer K V N) (α β : Fin N → K)
    (hα : ∀ n, α n ≠ 0) (hβ : ∀ n, β n ≠ 0) :
    (P.rescale α β).eval = P.eval := by
  funext x
  -- compare the two sums term by term
  refine Finset.sum_congr rfl fun n _ => ?_
  -- unfold, then merge the two scalar multiplications into one
  simp only [rescale, LinearMap.smul_apply, smul_eq_mul, smul_smul]
  -- the scalars agree: α w · β v · (αβ)⁻¹ = w · v
  congr 1
  field_simp [hα n, hβ n]

/-! ## Swapping `w` and `v` -/

/-- Swap `wₙ ↔ vₙ` for the neurons `n ∈ s`. -/
def swapAt (P : BilinearLayer K V N) (s : Finset (Fin N)) : BilinearLayer K V N :=
  ⟨fun n => if n ∈ s then P.v n else P.w n,
   fun n => if n ∈ s then P.w n else P.v n,
   P.u⟩

theorem eval_swapAt (P : BilinearLayer K V N) (s : Finset (Fin N)) :
    (P.swapAt s).eval = P.eval := by
  funext x
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [swapAt]
  -- case on whether `n ∈ s`; the swapped case is commutativity of `*`
  split_ifs
  · rw [mul_comm]
  · rfl

end BilinearLayer

end Part0

/-! ## Part 1: the fibre of a single neuron -/
namespace GenId
open Module

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

lemma exists_t_ne_zero (a b c e : K) (ha : a ≠ 0) (he : e ≠ 0) :
    ∃ t : K, (a + t * b) * (c + t * e) ≠ 0 := by
  by_contra hcon
  have hcon : ∀ t : K, (a + t * b) * (c + t * e) = 0 := fun t => by
    by_contra h; exact hcon ⟨t, h⟩
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  have hc : c = 0 := by
    have : a * c = 0 := by simpa using h0
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha
    · exact h
  subst hc
  have h1' : a + b = 0 := by
    have : (a + b) * e = 0 := by simpa using h1
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h he
  have h2' : a + 2 * b = 0 := by
    have : (a + 2 * b) * (2 * e) = 0 := by simpa using h2
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (mul_ne_zero two_ne_zero he)
  have hb : b = 0 := by linear_combination h2' - h1'
  apply ha; rw [hb] at h1'; simpa using h1'

lemma ker_le_or {V : Type*} [AddCommGroup V] [Module K V] (f g f' g' : Dual K V) (c : K)
    (h : ∀ x, f' x * g' x = c * (f x * g x)) :
    LinearMap.ker f ≤ LinearMap.ker f' ∨ LinearMap.ker f ≤ LinearMap.ker g' := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  rw [not_le_iff_exists_mem_notMem] at hA hB
  obtain ⟨x1, hx1, hx1'⟩ := hA
  obtain ⟨x2, hx2, hx2'⟩ := hB
  have hx1' : f' x1 ≠ 0 := hx1'
  have hx2' : g' x2 ≠ 0 := hx2'
  obtain ⟨t, ht⟩ := exists_t_ne_zero (f' x1) (f' x2) (g' x1) (g' x2) hx1' hx2'
  apply ht
  have h1 : f x1 = 0 := hx1
  have h2 : f x2 = 0 := hx2
  have hker : f (x1 + t • x2) = 0 := by rw [map_add, map_smul, h1, h2]; simp
  have := h (x1 + t • x2)
  rw [hker, zero_mul, mul_zero, map_add, map_add, map_smul, map_smul] at this
  simpa [smul_eq_mul] using this


lemma exists_prod_ne_zero {V : Type*} [AddCommGroup V] [Module K V] {f g : Dual K V}
    (hf : f ≠ 0) (hg : g ≠ 0) : ∃ x, f x * g x ≠ 0 := by
  obtain ⟨x1, hx1⟩ := DFunLike.ne_iff.mp hf
  obtain ⟨x2, hx2⟩ := DFunLike.ne_iff.mp hg
  obtain ⟨t, ht⟩ := exists_t_ne_zero (f x1) (f x2) (g x1) (g x2) (by simpa using hx1) (by simpa
      using hx2)
  refine ⟨x1 + t • x2, ?_⟩
  simpa [smul_eq_mul] using ht

omit [CharZero K] in
lemma eq_smul_of_mul_eq {V : Type*} [AddCommGroup V] [Module K V] {f g g' : Dual K V} (β : K)
    (hf : f ≠ 0) (h : ∀ x, f x * g' x = f x * (β * g x)) : g' = β • g := by
  obtain ⟨x0, hx0⟩ := DFunLike.ne_iff.mp hf
  have hx0' : f x0 ≠ 0 := by simpa using hx0
  have key : ∀ y, f y ≠ 0 → g' y = β * g y := fun y hy => mul_left_cancel₀ hy (h y)
  ext y
  by_cases hy : f y = 0
  · have h1 : f (x0 + y) ≠ 0 := by rw [map_add, hy, add_zero]; exact hx0'
    have h2 := key _ h1
    have h3 := key x0 hx0'
    simp only [map_add] at h2
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linear_combination h2 - h3
  · simpa using key y hy

omit [CharZero K] in
lemma smul_of_ker_le {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f f' : Dual K V} (h : LinearMap.ker f ≤ LinearMap.ker f') : ∃ α : K, f' = α • f := by
  have := mem_span_of_iInf_ker_le_ker (𝕜 := K) (L := fun _ : Unit => f) (K := f') (by simpa using h)
  rw [Set.range_const, Submodule.mem_span_singleton] at this
  obtain ⟨α, hα⟩ := this
  exact ⟨α, hα.symm⟩

/-- **Fibre of a neuron.** If two neurons compute the same function (`u ≠ 0`, `f,g ≠ 0`) then they
differ by the
rescaling `(α,β)` and possibly a swap `f ↔ g`. -/
theorem fibre {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f g f' g' : Dual K V} {u u' : V}
    (hf : f ≠ 0) (hg : g ≠ 0) (hu : u ≠ 0)
    (h : ∀ x, (f x * g x) • u = (f' x * g' x) • u') :
    ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧ u' = (α * β)⁻¹ • u ∧
      ((f' = α • f ∧ g' = β • g) ∨ (f' = α • g ∧ g' = β • f)) := by
  obtain ⟨x0, hx0⟩ := exists_prod_ne_zero hf hg
  have hP' : f' x0 * g' x0 ≠ 0 := by
    intro h0
    have := h x0
    rw [h0, zero_smul] at this
    exact hx0 ((smul_eq_zero.mp this).resolve_right hu)
  have hf'0 : f' x0 ≠ 0 := left_ne_zero_of_mul hP'
  have hg'0 : g' x0 ≠ 0 := right_ne_zero_of_mul hP'
  -- u' = c' • u
  set c' : K := (f x0 * g x0) / (f' x0 * g' x0) with hc'
  have hc'0 : c' ≠ 0 := div_ne_zero hx0 hP'
  have hu' : u' = c' • u := by
    have h0 := h x0
    have : u' = (f' x0 * g' x0)⁻¹ • ((f x0 * g x0) • u) := by
      rw [h0, smul_smul, inv_mul_cancel₀ hP', one_smul]
    rw [this, smul_smul, hc', div_eq_inv_mul]
  -- pointwise: P' x = c'⁻¹ P x
  have hP : ∀ x, f' x * g' x = c'⁻¹ * (f x * g x) := by
    intro x
    have h1 := h x
    rw [hu', smul_smul] at h1
    have h2 : (f x * g x) = (f' x * g' x * c') := smul_left_injective K hu h1
    rw [h2]; field_simp
  have hker := ker_le_or f g f' g' c'⁻¹ hP
  rcases hker with hA | hB
  · obtain ⟨α, hα⟩ := smul_of_ker_le hA
    have hα0 : α ≠ 0 := by
      rintro rfl; apply hf'0; simp [hα]
    have hg' : g' = (c'⁻¹ * α⁻¹) • g := by
      refine eq_smul_of_mul_eq _ hf ?_
      intro x
      have := hP x
      rw [hα] at this
      simp only [LinearMap.smul_apply, smul_eq_mul] at this ⊢
      field_simp at this ⊢
      linear_combination this
    have hβ0 : c'⁻¹ * α⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hc'0) (inv_ne_zero hα0)
    refine ⟨α, c'⁻¹ * α⁻¹, hα0, hβ0, ?_, Or.inl ⟨hα, hg'⟩⟩
    rw [hu']; congr 1; field_simp
  · obtain ⟨β, hβ⟩ := smul_of_ker_le hB
    have hβ0 : β ≠ 0 := by
      rintro rfl; apply hg'0; simp [hβ]
    have hf' : f' = (c'⁻¹ * β⁻¹) • g := by
      refine eq_smul_of_mul_eq _ hf ?_
      intro x
      have := hP x
      rw [hβ] at this
      simp only [LinearMap.smul_apply, smul_eq_mul] at this ⊢
      field_simp at this ⊢
      linear_combination this
    have hα0 : c'⁻¹ * β⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hc'0) (inv_ne_zero hβ0)
    refine ⟨c'⁻¹ * β⁻¹, β, hα0, hβ0, ?_, Or.inr ⟨hf', hβ⟩⟩
    rw [hu']; congr 1; field_simp


end GenId

/-! ## Part 2: definitions -/
namespace GenId
open Module

section Defs
variable {K : Type*} [Field K] {d : ℕ}

/-- Coordinates of the parameters of `N` neurons in dimension `d`:
`(n,0,i) ↦ (wₙ)ᵢ`, `(n,1,i) ↦ (vₙ)ᵢ`, `(n,2,i) ↦ (uₙ)ᵢ`. -/
abbrev Idx (N d : ℕ) := Fin N × Fin 3 × Fin d

/-- The `w`-vector of neuron `n`. -/
def vecW {N : ℕ} (θ : Idx N d → K) (n : Fin N) : Fin d → K := fun i => θ (n, 0, i)
/-- The `v`-vector of neuron `n`. -/
def vecV {N : ℕ} (θ : Idx N d → K) (n : Fin N) : Fin d → K := fun i => θ (n, 1, i)
/-- The `u`-vector of neuron `n`. -/
def vecU {N : ℕ} (θ : Idx N d → K) (n : Fin N) : Fin d → K := fun i => θ (n, 2, i)

/-- The linear functional `x ↦ ∑ᵢ aᵢ xᵢ` on `Kᵈ`. -/
def dualOf (a : Fin d → K) : Dual K (Fin d → K) := ∑ i, a i • (LinearMap.proj i : (Fin d →
    K) →ₗ[K] K)

lemma dualOf_apply (a x : Fin d → K) : dualOf a x = ∑ i, a i * x i := by
  simp [dualOf]

lemma dualOf_smul (α : K) (a : Fin d → K) : dualOf (α • a) = α • dualOf a := by
  ext x; simp [dualOf_apply, Finset.mul_sum, mul_assoc]

lemma dualOf_ne_zero {a : Fin d → K} (ha : a ≠ 0) : dualOf a ≠ 0 := by
  intro h
  apply ha
  funext i
  have := LinearMap.congr_fun h (Pi.single i 1)
  simpa [dualOf_apply, Pi.single_apply] using this

lemma dualOf_injective {a b : Fin d → K} (h : dualOf a = dualOf b) : a = b := by
  funext i
  have := LinearMap.congr_fun h (Pi.single i 1)
  simpa [dualOf_apply, Pi.single_apply] using this

/-- The bilinear layer with parameter coordinates `θ`. -/
def toLayer {N : ℕ} (θ : Idx N d → K) : BilinearLayer K (Fin d → K) N :=
  ⟨fun n => dualOf (vecW θ n), fun n => dualOf (vecV θ n), vecU θ⟩

/-- The layer map `Φ(θ) = F_θ`. -/
def Φ {N : ℕ} (θ : Idx N d → K) : (Fin d → K) → (Fin d → K) := (toLayer θ).eval

/-- Symmetry relation: related by a neuron permutation, per-neuron rescaling and a set of `w ↔ v`
swaps
(the symmetries of Part 0). -/
def Equivalent {V : Type*} [AddCommGroup V] [Module K V] {N : ℕ} (P Q : BilinearLayer K V N) : Prop
    :=
  ∃ (σ : Equiv.Perm (Fin N)) (α β : Fin N → K) (s : Finset (Fin N)),
    (∀ n, α n ≠ 0) ∧ (∀ n, β n ≠ 0) ∧ Q = ((P.permute σ).rescale α β).swapAt s

/-- Genericity: outside the zero set of a nonzero polynomial in the parameters. -/
def IsGeneric {ι : Type*} (S : (ι → K) → Prop) : Prop :=
  ∃ q : MvPolynomial ι K, q ≠ 0 ∧ ∀ θ : ι → K, MvPolynomial.eval θ q ≠ 0 → S θ

/-- `round(8d/3)`: `8d/3` is never a half-integer, and `(8d+1)/3` (floor division) is the nearest
integer. -/
def Nof (d : ℕ) : ℕ := (8 * d + 1) / 3

/-! Tensors: `Sym²(Kᵈ) ⊗ Kᵈ` is modelled as `Fin d → Matrix (Fin d) (Fin d) K` (output coordinate
`k` ↦ symmetric matrix). -/

/-- `a⊗b + b⊗a` (twice the symmetrised product). -/
def symMul (a b : Fin d → K) : Matrix (Fin d) (Fin d) K := Matrix.vecMulVec a b + Matrix.vecMulVec
    b a

/-- Tensors in `Sym²(Kᵈ) ⊗ Kᵈ`: an output coordinate `k` maps to a symmetric matrix. -/
abbrev Ten (K : Type*) [Field K] (d : ℕ) := Fin d → Matrix (Fin d) (Fin d) K

/-- The point `z = sym(w v) ⊗ u` of the variety `Z` (up to the harmless factor 2). -/
def zvec (w v u : Fin d → K) : Ten K d := fun k => u k • symMul w v

/-- Differential of `(w,v,u) ↦ zvec w v u` in the direction `(a,b,c)`. -/
def dzvec (w v u a b c : Fin d → K) : Ten K d := fun k => u k • symMul a v + u k • symMul w b + c k
    • symMul w v

/-- Tangent space of the affine cone `Z̃` at `zvec w v u`. -/
def tangent (w v u : Fin d → K) : Submodule K (Ten K d) :=
  Submodule.span K (Set.range fun p : (Fin d → K) × (Fin d → K) × (Fin d →
      K) => dzvec w v u p.1 p.2.1 p.2.2)

/-- Terracini span `Σₙ Tₙ` at parameters `θ`. -/
def terracini {N : ℕ} (θ : Idx N d → K) : Submodule K (Ten K d) :=
  ⨆ n, tangent (vecW θ n) (vecV θ n) (vecU θ n)

/-- `Σₙ zvec` (the tensor of the layer). -/
def sumz {N : ℕ} (θ : Idx N d → K) : Ten K d := ∑ n, zvec (vecW θ n) (vecV θ n) (vecU θ n)

/-- Injectivity of the Gauss map `[z] ↦ T_z` of the (projective) variety `Z`, on points with
nonzero data. -/
def GaussInjective (K : Type*) [Field K] (d : ℕ) : Prop :=
  ∀ w v u w' v' u' : Fin d → K, w ≠ 0 → v ≠ 0 → u ≠ 0 → w' ≠ 0 → v' ≠ 0 → u' ≠ 0 →
    tangent w v u = tangent w' v' u' → ∃ c : K, c ≠ 0 ∧ zvec w' v' u' = c • zvec w v u

end Defs

/-! ## Part 3: elementary lemmas on `symMul` -/
section Lemmas
variable {K : Type*} [Field K] {d : ℕ}

lemma symMul_apply (a b : Fin d → K) (i j : Fin d) : symMul a b i j = a i * b j + b i * a j := by
  simp [symMul, Matrix.vecMulVec_apply]

lemma quad_symMul (a b x : Fin d → K) :
    ∑ i, ∑ j, x i * x j * symMul a b i j = 2 * ((∑ i, a i * x i) * (∑ i, b i * x i)) := by
  have h1 : ∑ i, ∑ j, x i * x j * (a i * b j) = (∑ i, a i * x i) * (∑ j, b j * x j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, x i * x j * (b i * a j) = (∑ i, a i * x i) * (∑ j, b j * x j) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [symMul_apply, mul_add, Finset.sum_add_distrib, h1, h2]
  ring

end Lemmas
end GenId

/-! ## Part 4: polarisation -/
namespace GenId
open Module
section Polar
variable {K : Type*} [Field K] {d : ℕ}

lemma quad_zero [CharZero K] {D : Fin d → Fin d → K} (hsymm : ∀ i j, D i j = D j i)
    (h : ∀ x : Fin d → K, ∑ i, ∑ j, x i * x j * D i j = 0) : ∀ i j, D i j = 0 := by
  have hii : ∀ i, D i i = 0 := fun i => by
    have := h (Pi.single i 1)
    simpa [Pi.single_apply] using this
  intro i j
  by_cases hij : i = j
  · subst hij; exact hii i
  · have := h (Pi.single i 1 + Pi.single j 1)
    simp [Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib] at this
    have h2 : D i j + D j i = 0 := by
      have := this; rw [hii i, hii j] at this; linear_combination this
    rw [hsymm j i] at h2
    have : (2 : K) * D i j = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero

lemma symMul_comm (a b : Fin d → K) (i j : Fin d) : symMul a b i j = symMul a b j i := by
  simp only [symMul_apply]; ring

lemma Φ_apply {N : ℕ} (θ : Idx N d → K) (x : Fin d → K) (k : Fin d) :
    Φ θ x k = ∑ n, ((∑ i, vecW θ n i * x i) * (∑ i, vecV θ n i * x i)) * vecU θ n k := by
  simp [Φ, BilinearLayer.eval, toLayer, dualOf_apply, Finset.sum_apply]

lemma sumz_apply {N : ℕ} (θ : Idx N d → K) (k i j : Fin d) :
    sumz θ k i j = ∑ n, vecU θ n k * symMul (vecW θ n) (vecV θ n) i j := by
  simp [sumz, zvec, Matrix.sum_apply, Finset.sum_apply]

/-- **Polarisation.** Equal layer functions have equal tensors. -/
theorem sumz_eq_of_Φ_eq [CharZero K] {N : ℕ} {θ θ' : Idx N d → K} (h : Φ θ = Φ θ') :
    sumz θ = sumz θ' := by
  have swap : ∀ F : Fin d → Fin d → Fin N → K,
      ∑ i, ∑ j, ∑ n, F i j n = ∑ n, ∑ i, ∑ j, F i j n := by
    intro F
    calc ∑ i, ∑ j, ∑ n, F i j n = ∑ i, ∑ n, ∑ j, F i j n :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ n, ∑ i, ∑ j, F i j n := Finset.sum_comm
  funext k
  ext i j
  have e : ∀ (θ'' : Idx N d → K) (x : Fin d → K),
      ∑ i, ∑ j, x i * x j * sumz θ'' k i j = 2 * Φ θ'' x k := by
    intro θ'' x
    simp only [sumz_apply, Finset.mul_sum]
    rw [swap]
    rw [Φ_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have q := quad_symMul (vecW θ'' n) (vecV θ'' n) x
    calc ∑ i, ∑ j, x i * x j * (vecU θ'' n k * symMul (vecW θ'' n) (vecV θ'' n) i j)
        = vecU θ'' n k * ∑ i, ∑ j, x i * x j * symMul (vecW θ'' n) (vecV θ'' n) i j := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [q]; ring
  have key : ∀ x : Fin d → K, ∑ i, ∑ j, x i * x j * (sumz θ k i j - sumz θ' k i j) = 0 := by
    intro x
    simp only [mul_sub, Finset.sum_sub_distrib, e, h]
    ring
  have hs : ∀ i j, (sumz θ k i j - sumz θ' k i j) = (sumz θ k j i - sumz θ' k j i) := by
    intro i j; simp only [sumz_apply, symMul_comm _ _ i j]
  have := quad_zero (D := fun i j => sumz θ k i j - sumz θ' k i j) hs key i j
  exact sub_eq_zero.mp this

end Polar
end GenId

/-! ## Part 5: the Gauss map is injective -/
namespace GenId
open Module
section Gauss
variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

omit [CharZero K] in
lemma symMul_zero_left (b : Fin d → K) : symMul (0 : Fin d → K) b = 0 := by
  ext i j; simp [symMul_apply]

omit [CharZero K] in
lemma symMul_zero_right (a : Fin d → K) : symMul a (0 : Fin d → K) = 0 := by
  ext i j; simp [symMul_apply]

lemma symMul_ne_zero {w v : Fin d → K} (hw : w ≠ 0) (hv : v ≠ 0) : symMul w v ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_prod_ne_zero (dualOf_ne_zero hw) (dualOf_ne_zero hv)
  rw [dualOf_apply, dualOf_apply] at hx
  have := quad_symMul w v x
  rw [h] at this
  simp at this
  rcases this with h | h <;> simp [h] at hx

/-- contraction of the `Kᵈ` (output) factor against `ξ`. -/
def contractB (ξ : Fin d → K) : Ten K d →ₗ[K] Matrix (Fin d) (Fin d) K :=
  ∑ k, ξ k • (LinearMap.proj k : Ten K d →ₗ[K] Matrix (Fin d) (Fin d) K)

omit [CharZero K] in
lemma contractB_apply (ξ : Fin d → K) (t : Ten K d) : contractB ξ t = ∑ k, ξ k • t k := by
  simp [contractB]

/-- contraction of the `Sym²` factor against a functional `η`. -/
def contractM (η : Matrix (Fin d) (Fin d) K →ₗ[K] K) : Ten K d →ₗ[K] (Fin d → K) :=
  LinearMap.pi fun k => η ∘ₗ (LinearMap.proj k : Ten K d →ₗ[K] Matrix (Fin d) (Fin d) K)

omit [CharZero K] in
lemma contractM_apply (η : Matrix (Fin d) (Fin d) K →ₗ[K] K) (t : Ten K d) (k : Fin d) : contractM
    η t k = η (t k) := by
  simp [contractM]

omit [CharZero K] in
lemma contractB_dzvec (ξ w v u a b c : Fin d → K) :
    contractB ξ (dzvec w v u a b c) =
      (∑ k, ξ k * u k) • (symMul a v + symMul w b) + (∑ k, ξ k * c k) • symMul w v := by
  simp only [contractB_apply, dzvec, smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul]

omit [CharZero K] in
lemma contractM_dzvec (η : Matrix (Fin d) (Fin d) K →ₗ[K] K) (w v u a b c : Fin d → K) :
    contractM η (dzvec w v u a b c) = (η (symMul a v) + η (symMul w b)) • u + η (symMul w v) • c :=
        by
  ext k
  simp [contractM_apply, dzvec]
  ring

lemma exists_symMul_not_mem (hd : 2 ≤ d) {w v : Fin d → K} (hw : w ≠ 0) (hv : v ≠ 0) :
    ∃ a : Fin d → K, symMul a v ∉ Submodule.span K {symMul w v} := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨Pi.single j 1, ?_⟩
  intro hmem
  obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.mp hmem
  have hq : ∀ x : Fin d → K,
      (dualOf ((Pi.single j 1 : Fin d → K) - l • w) x) * (dualOf v x) = 0 := by
    intro x
    have e1 := quad_symMul (Pi.single j 1 : Fin d → K) v x
    have e2 := quad_symMul w v x
    rw [← hl] at e1
    simp only [Matrix.smul_apply, smul_eq_mul] at e1
    have e3 : ∑ i, ∑ j, x i * x j * (l * symMul w v i j) = l * ∑ i, ∑ j,
        x i * x j * symMul w v i j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e3, e2] at e1
    have hsub : dualOf ((Pi.single j 1 : Fin d → K) - l • w) x
        = (∑ i, (Pi.single j 1 : Fin d → K) i * x i) - l * ∑ i, w i * x i := by
      simp only [dualOf_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hsub, dualOf_apply]
    linear_combination (-1 / 2 : K) * e1
  have hzero : (Pi.single j 1 : Fin d → K) - l • w = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := exists_prod_ne_zero (dualOf_ne_zero hne) (dualOf_ne_zero hv)
    exact hx (hq x)
  have := congrFun hzero i
  simp [hj] at this
  rcases this with h | h
  · subst h
    have := congrFun hzero j
    simp at this
  · exact hi h

/-- **The Gauss map of `Z` is injective** (for `d ≥ 2`): the tangent space determines the point. -/
theorem gaussInjective (hd : 2 ≤ d) : GaussInjective K d := by
  intro w v u w' v' u' hw hv hu hw' hv' hu' hT
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  -- Step 1: the Sym²-factors are proportional
  obtain ⟨i, hi⟩ : ∃ i, u' i ≠ 0 := by
    by_contra h; push Not at h; exact hu' (funext h)
  obtain ⟨j, hji⟩ := exists_ne i
  let ξ : Fin d → K := fun k => (if k = j then u' i else 0) - (if k = i then u' j else 0)
  have hξu : ∑ k, ξ k * u' k = 0 := by
    simp [ξ, sub_mul, Finset.sum_sub_distrib]; ring
  have hξj : ∑ k, ξ k * (Pi.single j 1 : Fin d → K) k = u' i := by
    simp [ξ, Pi.single_apply, hji]
  have hmemT' : ∀ t ∈ tangent w' v' u', contractB ξ t ∈ Submodule.span K {symMul w' v'} := by
    intro t ht
    have : tangent w' v' u' ≤ (Submodule.span K {symMul w' v'}).comap (contractB ξ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rw [contractB_dzvec, hξu, zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact this ht
  have e1 : dzvec w v u 0 0 (Pi.single j 1) ∈ tangent w v u :=
    Submodule.subset_span ⟨((0 : Fin d → K), (0 : Fin d → K), (Pi.single j 1 : Fin d → K)), rfl⟩
  rw [hT] at e1
  have h1 := hmemT' _ e1
  rw [contractB_dzvec, symMul_zero_left, symMul_zero_right, hξj] at h1
  simp only [add_zero, smul_zero, zero_add] at h1
  have h1' : symMul w v ∈ Submodule.span K {symMul w' v'} := by
    have := Submodule.smul_mem _ (u' i)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hi, one_smul] at this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1'
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact symMul_ne_zero hw hv hc.symm
  -- Step 2: the output factors are proportional
  obtain ⟨a, ha⟩ := exists_symMul_not_mem hd hw hv
  obtain ⟨η, hη, hηmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hηM : η (symMul w v) = 0 := by
    have : η (symMul w v) ∈ (Submodule.span K {symMul w v}).map η :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
    rw [hηmap] at this; simpa using this
  have hηM' : η (symMul w' v') = 0 := by
    rw [← hc, map_smul] at hηM
    exact (smul_eq_zero.mp hηM).resolve_left hc0
  have hmemT'' : ∀ t ∈ tangent w' v' u', contractM η t ∈ Submodule.span K {u'} := by
    intro t ht
    have : tangent w' v' u' ≤ (Submodule.span K {u'}).comap (contractM η) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rw [contractM_dzvec, hηM', zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact this ht
  have e2 : dzvec w v u a 0 0 ∈ tangent w v u :=
    Submodule.subset_span ⟨(a, (0 : Fin d → K), (0 : Fin d → K)), rfl⟩
  rw [hT] at e2
  have h2 := hmemT'' _ e2
  rw [contractM_dzvec, symMul_zero_right, map_zero, add_zero, smul_zero, add_zero] at h2
  have h2' : u ∈ Submodule.span K {u'} := by
    have := Submodule.smul_mem _ (η (symMul a v))⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hη, one_smul] at this
  obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp h2'
  have he0 : e ≠ 0 := by
    rintro rfl; rw [zero_smul] at he; exact hu he.symm
  -- conclusion
  refine ⟨(e * c)⁻¹, inv_ne_zero (mul_ne_zero he0 hc0), ?_⟩
  funext k
  have hk : u k = e * u' k := by rw [← he]; simp
  have : zvec w v u k = (e * c) • zvec w' v' u' k := by
    simp only [zvec, hk, ← hc, smul_smul, mul_assoc]
    rw [mul_comm c (u' k)]
  rw [Pi.smul_apply, this, smul_smul, inv_mul_cancel₀ (mul_ne_zero he0 hc0), one_smul]

end Gauss
end GenId

/-! ## Part 6: cited theorems and one standard fact (sorried) -/
namespace GenId
open Module

/-- **[BC] Blomenhofer–Casarotti, arXiv 2312.12335, Theorem 1.1**, specialised.

Theorem 1.1: `G` a group, `V` an irreducible `G`-closed
affine cone of dimension `N_V` in an irreducible `G`-module `L` ⇒ `V` is `m`-nondefective for
`m ≤ dim L / N_V − N_V` (over `ℂ`).

Specialisation: `G = GL_d × GL_d`, `L = Sym²(ℂᵈ) ⊗ ℂᵈ` (`dim L = d²(d+1)/2`), `V = Z̃ =
closure{sym(wv)⊗u}`
(`dim V = 3d−2`), `m = h+1` with `h = Nof d = round(8d/3)`. The hypothesis `h+1 ≤ dim L/(3d−2) −
(3d−2)` holds
exactly for `d ≥ 33` (hand/exact-arithmetic check, not re-proved here).
"`m`-nondefective" means `dim σ_m(V) = m·dim V`; by Terracini's lemma (char 0) this is equivalent
to the
existence of a point where the `m` tangent spaces span a space of dimension `m·dim V`, which is
what we state.

**Faithfulness caveats.** (1) The passage nondefective ⇒ ∃ point with full Terracini rank is
Terracini's lemma,
which is folded into this `sorry` rather than stated separately. (2) The hypotheses of [BC]
(`G`-closedness,
irreducibility of `V` and `L`) are verified on paper, not in Lean. -/
theorem BC_nondefective (d : ℕ) (hd : 33 ≤ d) :
    ∃ θ : Idx (Nof d + 1) d → ℂ, finrank ℂ (terracini θ) = (Nof d + 1) * (3 * d - 2) := by
  sorry

/-- **[MM] Massarenti–Mella, arXiv 2210.13524, Theorem 1.5** (char 0, algebraically closed),
specialised.

Theorem 1.5: `X` irreducible, non-degenerate of dimension `n`;
`(h+1)n + h ≤ N` (ambient projective dimension); the Gauss map of `X` is non-degenerate
(generically finite);
`X` is not `(h+1)`-defective ⇒ `X` is `h`-identifiable: a generic point of `σ_h(X)` lies on a
unique `h`-secant
`(h−1)`-plane through points of `X`, i.e. is `[Σ zₙ]` for a unique set `{[zₙ]}` of `h` points of
`X`.

Specialisation: `X = Z = P(Z̃) ⊂ P(Sym²⊗ℂᵈ)`, `n = 3d−3`, `N = d²(d+1)/2 − 1`, `h = Nof d`.
Hypotheses as Lean props: `hineq` is `(h+1)(3d−2) ≤ d²(d+1)/2`, equivalent to `(h+1)n+h ≤ N`;
`hGauss` = injectivity of the Gauss map (stronger than non-degenerate; proved above); `hnd` =
non-`(h+1)`-defectivity
via Terracini (a point with full rank `(h+1)(3d−2)`).

Conclusion, as close to the paper as possible: for generic `θ`, any `θ'` with `Σ zₙ(θ') = Σ zₙ(θ)`
*and all
`zₙ(θ') ≠ 0`* (so that the `[zₙ(θ')]` are `h` genuine points of `Z`) has `[zₙ(θ'(σ n))] = [zₙ(θ
n)]` as points of
projective space, for a permutation `σ`.  Scalars `c ≠ 0` are *not* fixed here; the upgrade to
equality of vectors is
proved in `MM_identifiable` below from generic linear independence.

**Faithfulness caveats.** (1) "Points of `Z`" are `[zvec w v u]` with `zvec ≠ 0`; every nonzero
element of the
cone `Z̃` is of this form (a nonzero element of `Z̃` is `sym(wv)⊗u`), so no boundary points are
missed, but this
description of `Z̃` as the image of `θ ↦ zvec` is used without proof. (2) Irreducibility and
non-degeneracy of `Z`
are used implicitly by the paper's hypotheses and not stated. (3) "Generic" is a nonzero
polynomial, a
representative of a dense Zariski open set. -/
theorem MM_identifiable_proj (d : ℕ) (hd : 2 ≤ d)
    (hineq : 2 * ((Nof d + 1) * (3 * d - 2)) ≤ d * d * (d + 1))
    (hGauss : GaussInjective ℂ d)
    (hnd : ∃ θ : Idx (Nof d + 1) d → ℂ, finrank ℂ (terracini θ) = (Nof d + 1) * (3 * d - 2)) :
    IsGeneric (fun θ : Idx (Nof d) d → ℂ =>
      ∀ θ' : Idx (Nof d) d → ℂ, sumz θ' = sumz θ →
        (∀ n, zvec (vecW θ' n) (vecV θ' n) (vecU θ' n) ≠ 0) →
        ∃ σ : Equiv.Perm (Fin (Nof d)), ∀ n, ∃ c : ℂ, c ≠ 0 ∧
          zvec (vecW θ' (σ n)) (vecV θ' (σ n)) (vecU θ' (σ n)) =
            c • zvec (vecW θ n) (vecV θ n) (vecU θ n)) := by
  sorry

/-- **Secant varieties of lower order are proper** (consequence of non-defectivity, [BC] / [MM]
setting).

For generic `θ` (`h = Nof d` neurons), the tensor `Σ zₙ(θ)` is not a sum `Σ zₙ(θ')` in which some
`zₙ(θ') = 0`,
i.e. it does not lie in the image `σ_{h−1}(Z̃)` of the `(h−1)`-neuron map.  Reason: that image has
dimension
`≤ (h−1)(3d−2)`, while at a generic `θ` the differential of the `h`-neuron map has rank `h(3d−2)`
(from `hnd`, by
restricting the full-rank point of `h+1` neurons to `h` neurons and semicontinuity of rank), so
`σ_{h−1}(Z̃)` is a proper closed
subvariety of the irreducible `σ_h(Z̃)`, and a generic `Σ zₙ(θ)` lies outside it.  Not formalised
(needs dimension theory of
constructible images); this is the step "`σ_h(X)` is strictly larger than `σ_{h−1}(X)`" implicit
in [MM]'s
definition of `h`-identifiability (decompositions with fewer than `h` points). -/
theorem secant_proper (d : ℕ) (hd : 2 ≤ d)
    (hnd : ∃ θ : Idx (Nof d + 1) d → ℂ, finrank ℂ (terracini θ) = (Nof d + 1) * (3 * d - 2)) :
    IsGeneric (fun θ : Idx (Nof d) d → ℂ =>
      ∀ θ' : Idx (Nof d) d → ℂ, (∃ n, zvec (vecW θ' n) (vecV θ' n) (vecU θ' n) = 0) →
          sumz θ' ≠ sumz θ) := by
  sorry

/-! ## Part 7: arithmetic -/

/-- `(h+1)(3d−2) ≤ d²(d+1)/2` for `h = Nof d`, `d ≥ 15` (the inequality `(h+1)n+h ≤ N` of [MM]). -/
theorem ineq_MM (d : ℕ) (hd : 15 ≤ d) : 2 * ((Nof d + 1) * (3 * d - 2)) ≤ d * d * (d + 1) := by
  have h3 : 3 * Nof d ≤ 8 * d + 1 := Nat.mul_div_le (8 * d + 1) 3
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨m, hm⟩ : ∃ m, m = 3 * (15 + e) - 2 := ⟨_, rfl⟩
  have hm2 : m + 2 = 3 * (15 + e) := by omega
  rw [← hm]
  set N := Nof (15 + e) with hN
  have h1 : (3 * N + 3) * m ≤ (8 * (15 + e) + 4) * m := Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 * ((8 * (15 + e) + 4) * m) ≤ 3 * ((15 + e) * (15 + e) * (15 + e + 1)) := by
    have : m = 3 * e + 43 := by omega
    subst this
    nlinarith [sq_nonneg e, Nat.zero_le e, mul_nonneg (Nat.zero_le e) (Nat.zero_le e)]
  have : 3 * (2 * ((N + 1) * m)) ≤ 3 * ((15 + e) * (15 + e) * (15 + e + 1)) := by nlinarith
  exact Nat.le_of_mul_le_mul_left this (by norm_num)

end GenId

/-! ## Part 8: dimension of tangent spaces -/
namespace GenId
open Module

section TangentDim
variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- `(a,b,c) ↦ dzvec` as a linear map. -/
noncomputable def tangentMap (w v u : Fin d → K) :
    ((Fin d → K) × (Fin d → K) × (Fin d → K)) →ₗ[K] Ten K d where
  toFun p := dzvec w v u p.1 p.2.1 p.2.2
  map_add' p q := by
    funext k; ext i j
    simp [dzvec, symMul_apply]; ring
  map_smul' c p := by
    funext k; ext i j
    simp [dzvec, symMul_apply]; ring

omit [CharZero K] in
lemma tangentMap_apply (w v u : Fin d → K) (p) : tangentMap w v u p =
    dzvec w v u p.1 p.2.1 p.2.2 := rfl

omit [CharZero K] in
lemma tangent_eq_range (w v u : Fin d → K) : tangent w v u = LinearMap.range (tangentMap w v u) :=
    by
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact ⟨p, rfl⟩)
  · rintro _ ⟨p, rfl⟩; exact Submodule.subset_span ⟨p, rfl⟩

omit [CharZero K] in
lemma zvec_mem_tangent (w v u : Fin d → K) : zvec w v u ∈ tangent w v u := by
  apply Submodule.subset_span
  refine ⟨(w, 0, 0), ?_⟩
  funext k
  simp [dzvec, zvec, symMul_zero_right]

omit [CharZero K] in
lemma finrank_range_le_dim {X : Type*} [AddCommGroup X] [Module K X] (f : (Fin d → K) →ₗ[K] X) :
    finrank K (LinearMap.range f) ≤ d := by
  have := LinearMap.finrank_range_le f
  simpa using this

omit [CharZero K] in
lemma finrank_tangent_degenerate (w v u : Fin d → K) (h : ¬ (w ≠ 0 ∧ v ≠ 0 ∧ u ≠ 0)) :
    finrank K (tangent w v u) ≤ d := by
  rw [tangent_eq_range]
  by_cases hw : w = 0
  · have hle : LinearMap.range (tangentMap w v u) ≤
        LinearMap.range ((tangentMap w v u).comp (LinearMap.inl K (Fin d → K) ((Fin d →
            K) × (Fin d → K)))) := by
      rintro _ ⟨p, rfl⟩
      refine ⟨p.1, ?_⟩
      funext k
      simp [tangentMap_apply, dzvec, hw, symMul_zero_left]
    exact (Submodule.finrank_mono hle).trans (finrank_range_le_dim _)
  by_cases hv : v = 0
  · have hle : LinearMap.range (tangentMap w v u) ≤
        LinearMap.range ((tangentMap w v u).comp ((LinearMap.inr K (Fin d → K) ((Fin d →
            K) × (Fin d → K))).comp
          (LinearMap.inl K (Fin d → K) (Fin d → K)))) := by
      rintro _ ⟨p, rfl⟩
      refine ⟨p.2.1, ?_⟩
      funext k
      simp [tangentMap_apply, dzvec, hv, symMul_zero_right]
    exact (Submodule.finrank_mono hle).trans (finrank_range_le_dim _)
  have hu : u = 0 := by
    by_contra hu; exact h ⟨hw, hv, hu⟩
  have hle : LinearMap.range (tangentMap w v u) ≤
      LinearMap.range ((tangentMap w v u).comp ((LinearMap.inr K (Fin d → K) ((Fin d →
          K) × (Fin d → K))).comp
        (LinearMap.inr K (Fin d → K) (Fin d → K)))) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨p.2.2, ?_⟩
    funext k
    simp [tangentMap_apply, dzvec, hu]
  exact (Submodule.finrank_mono hle).trans (finrank_range_le_dim _)

omit [CharZero K] in
lemma finrank_tangent_le (hd : 2 ≤ d) (w v u : Fin d → K) : finrank K (tangent w v u) ≤ 3 * d - 2
    := by
  by_cases h : w ≠ 0 ∧ v ≠ 0 ∧ u ≠ 0
  · obtain ⟨hw, hv, hu⟩ := h
    rw [tangent_eq_range]
    have hrn := LinearMap.finrank_range_add_finrank_ker (tangentMap w v u)
    have hdom : finrank K ((Fin d → K) × (Fin d → K) × (Fin d → K)) = 3 * d := by
      simp [Module.finrank_prod]; omega
    rw [hdom] at hrn
    let k1 : (Fin d → K) × (Fin d → K) × (Fin d → K) := (w, -v, 0)
    let k2 : (Fin d → K) × (Fin d → K) × (Fin d → K) := (w, 0, -u)
    have hk1 : tangentMap w v u k1 = 0 := by
      funext k; ext i j; simp [k1, tangentMap_apply, dzvec, symMul_apply]; ring
    have hk2 : tangentMap w v u k2 = 0 := by
      funext k; ext i j; simp [k2, tangentMap_apply, dzvec, symMul_apply]
    have hli : LinearIndependent K ![k1, k2] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h1 := congrArg (fun p => p.2.1) hst
      have h2 := congrArg (fun p => p.2.2) hst
      simp [k1, k2] at h1 h2
      refine ⟨?_, ?_⟩
      · rcases h1 with h1 | h1
        · exact h1
        · exact absurd h1 hv
      · rcases h2 with h2 | h2
        · exact h2
        · exact absurd h2 hu
    have hspan : Submodule.span K (Set.range ![k1, k2]) ≤ LinearMap.ker (tangentMap w v u) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hk1
      · exact hk2
    have h2 := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli] at h2
    simp at h2
    omega
  · have := finrank_tangent_degenerate w v u h
    omega

lemma zvec_ne_zero_of_finrank (hd : 2 ≤ d) {w v u : Fin d → K}
    (h : finrank K (tangent w v u) = 3 * d - 2) : zvec w v u ≠ 0 := by
  intro hz
  by_cases hnz : w ≠ 0 ∧ v ≠ 0 ∧ u ≠ 0
  · obtain ⟨hw, hv, hu⟩ := hnz
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
    have := congr_fun hz k
    simp only [zvec, Pi.zero_apply] at this
    exact smul_ne_zero hk (symMul_ne_zero hw hv) this
  · have := finrank_tangent_degenerate w v u hnz
    omega

end TangentDim
end GenId

namespace GenId
open Module
/-! ## Part 9: full Terracini rank implies independence of the `zₙ` -/
section IndepFull
variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- If the tangent spaces at `M` points span a space of the maximal dimension `M(3d−2)`, the
points `zₙ` are
linearly independent (and nonzero). -/
theorem indep_of_full (hd : 2 ≤ d) {M : ℕ} {θ : Idx M d → K}
    (h : finrank K (terracini θ) = M * (3 * d - 2)) :
    LinearIndependent K (fun n => zvec (vecW θ n) (vecV θ n) (vecU θ n)) := by
  classical
  let T : Fin M → Submodule K (Ten K d) := fun n => tangent (vecW θ n) (vecV θ n) (vecU θ n)
  let Ψ : (∀ n, T n) →ₗ[K] Ten K d := ∑ n, (T n).subtype ∘ₗ LinearMap.proj n
  have hΨ : ∀ t, Ψ t = ∑ n, ((t n : T n) : Ten K d) := by
    intro t; simp [Ψ, LinearMap.sum_apply]
  have hle : terracini θ ≤ LinearMap.range Ψ := by
    refine iSup_le fun n => ?_
    intro x hx
    refine ⟨Pi.single n ⟨x, hx⟩, ?_⟩
    rw [hΨ, Finset.sum_eq_single n]
    · simp
    · intro m _ hm; simp [hm]
    · simp
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_pi_fintype] at hrn
  have hbound : ∀ n, finrank K (T n) ≤ 3 * d - 2 := fun n => finrank_tangent_le hd _ _ _
  have hge : M * (3 * d - 2) ≤ finrank K (LinearMap.range Ψ) := by
    rw [← h]; exact Submodule.finrank_mono hle
  have hsum : ∑ n, finrank K (T n) ≤ M * (3 * d - 2) := by
    calc ∑ n, finrank K (T n) ≤ ∑ _n : Fin M, (3 * d - 2) := Finset.sum_le_sum fun n _ => hbound n
      _ = M * (3 * d - 2) := by simp
  have hker : finrank K (LinearMap.ker Ψ) = 0 := by omega
  have hker' : LinearMap.ker Ψ = ⊥ := Submodule.finrank_eq_zero.mp hker
  have heq : ∀ n, finrank K (T n) = 3 * d - 2 := by
    intro n
    by_contra hne
    have hlt : finrank K (T n) < 3 * d - 2 := lt_of_le_of_ne (hbound n) hne
    have : ∑ m, finrank K (T m) < ∑ _m : Fin M, (3 * d - 2) :=
      Finset.sum_lt_sum (fun m _ => hbound m) ⟨n, Finset.mem_univ _, hlt⟩
    simp at this
    omega
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let t : ∀ n, T n := fun n => ⟨g n • zvec (vecW θ n) (vecV θ n) (vecU θ n),
    Submodule.smul_mem _ _ (zvec_mem_tangent _ _ _)⟩
  have ht : t ∈ LinearMap.ker Ψ := by
    rw [LinearMap.mem_ker, hΨ]; simpa [t] using hg
  rw [hker'] at ht
  intro n
  have h0 : (t n : Ten K d) = 0 := by
    have := congr_fun (Submodule.mem_bot K |>.mp ht) n
    simpa using congrArg Subtype.val this
  have hz := zvec_ne_zero_of_finrank hd (heq n)
  simp only [t] at h0
  exact (smul_eq_zero.mp h0).resolve_right hz

end IndepFull
end GenId

namespace GenId
open Module
/-! ## Part 10: generic independence -/
section GenIndep
variable {K : Type*} [Field K] [CharZero K] {d N : ℕ}

/-- coordinates of a tensor as a function on `Fin d × Fin d × Fin d` -/
def coordL : Ten K d →ₗ[K] ((Fin d × Fin d × Fin d) → K) where
  toFun t x := t x.1 x.2.1 x.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharZero K] in
lemma coordL_injective : Function.Injective (coordL : Ten K d →ₗ[K] _) := by
  intro s t h
  funext k; ext i j
  exact congr_fun h (k, i, j)

/-- The tensor `zvec` of neuron `n`, as a function of its coordinates. -/
def coordZ (θ : Idx N d → K) (n : Fin N) : (Fin d × Fin d × Fin d) → K :=
  coordL (zvec (vecW θ n) (vecV θ n) (vecU θ n))

omit [CharZero K] in
lemma coordZ_apply (θ : Idx N d → K) (n : Fin N) (x : Fin d × Fin d × Fin d) :
    coordZ θ n x = θ (n, 2, x.1) * (θ (n, 0, x.2.1) * θ (n, 1, x.2.2) + θ (n, 1, x.2.1) * θ (n, 0,
        x.2.2)) := by
  show zvec (vecW θ n) (vecV θ n) (vecU θ n) x.1 x.2.1 x.2.2 = _
  simp [zvec, symMul_apply, vecU, vecW, vecV]

/-- **Genericity of linear independence of the `zₙ`**: if the `zₙ` are independent at one
parameter, they are
independent outside the zero set of a nonzero polynomial (a maximal minor after composing with
suitable functionals). -/
theorem generic_indep (θ1 : Idx N d → K)
    (h1 : LinearIndependent K (fun n => zvec (vecW θ1 n) (vecV θ1 n) (vecU θ1 n))) :
    ∃ p : MvPolynomial (Idx N d) K, p ≠ 0 ∧ ∀ θ : Idx N d → K, MvPolynomial.eval θ p ≠ 0 →
      LinearIndependent K (fun n => zvec (vecW θ n) (vecV θ n) (vecU θ n)) := by
  classical
  have h1' : LinearIndependent K (coordZ θ1) := h1.map' coordL (LinearMap.ker_eq_bot.mpr
      coordL_injective)
  let f : (Fin N → K) →ₗ[K] ((Fin d × Fin d × Fin d) → K) := Fintype.linearCombination K (coordZ θ1)
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [Fintype.linearIndependent_iff] at h1'
    funext n
    exact h1' c (by simpa [f, Fintype.linearCombination_apply] using hc) n
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let φ : Fin N → ((Fin d × Fin d × Fin d) → K) →ₗ[K] K := fun j => (LinearMap.proj j).comp g
  have hφ1 : ∀ j n, φ j (coordZ θ1 n) = if j = n then 1 else 0 := by
    intro j n
    have : g (f (Pi.single n 1)) = Pi.single n 1 := by
      have := LinearMap.congr_fun hg (Pi.single n 1); simpa using this
    have hfn : f (Pi.single n 1) = coordZ θ1 n := by simp [f, Fintype.linearCombination_apply]
    rw [hfn] at this
    simp only [φ, LinearMap.comp_apply, LinearMap.proj_apply, this, Pi.single_apply]
  let coef : Fin N → (Fin d × Fin d × Fin d) → K := fun j x => φ j (fun y => if x = y then 1 else 0)
  have hφ : ∀ j (y : (Fin d × Fin d × Fin d) → K), φ j y = ∑ x, y x * coef j x := by
    intro j y
    have := LinearMap.pi_apply_eq_sum_univ (φ j) y
    simpa [coef, mul_comm] using this
  let P : Fin N → Fin N → MvPolynomial (Idx N d) K := fun j n =>
    ∑ x : Fin d × Fin d × Fin d, MvPolynomial.C (coef j x) *
      (MvPolynomial.X (n, 2, x.1) * (MvPolynomial.X (n, 0, x.2.1) * MvPolynomial.X (n, 1, x.2.2) +
        MvPolynomial.X (n, 1, x.2.1) * MvPolynomial.X (n, 0, x.2.2)))
  have hP : ∀ θ j n, MvPolynomial.eval θ (P j n) = φ j (coordZ θ n) := by
    intro θ j n
    rw [hφ]
    simp only [P, map_sum, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, coordZ_apply]
    refine Finset.sum_congr rfl fun x _ => by ring
  let p : MvPolynomial (Idx N d) K := (Matrix.of P).det
  have hp : ∀ θ, MvPolynomial.eval θ p = (Matrix.of fun j n => φ j (coordZ θ n)).det := by
    intro θ
    have := RingHom.map_det (MvPolynomial.eval θ) (Matrix.of P)
    simp only [p]
    rw [this]
    congr 1
    ext j n
    simp [hP]
  have hp1 : MvPolynomial.eval θ1 p = 1 := by
    rw [hp]
    have : (Matrix.of fun j n => φ j (coordZ θ1 n)) = 1 := by
      ext j n; simp [hφ1, Matrix.one_apply]
    rw [this]; simp
  refine ⟨p, ?_, ?_⟩
  · intro h0; rw [h0] at hp1; simp at hp1
  · intro θ hθ
    rw [hp] at hθ
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ n, c n • coordZ θ n = 0 := by
      have := congrArg coordL hc
      simpa [map_sum, coordZ] using this
    have : Matrix.mulVec (Matrix.of fun j n => φ j (coordZ θ n)) c = 0 := by
      funext j
      have := congrArg (φ j) hc'
      simpa [Matrix.mulVec, dotProduct, map_sum, mul_comm] using this
    exact congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hθ this)

end GenIndep
end GenId

namespace GenId
open Module

/-! ## Part 11: identifiability of the points (vectors) -/

/-- Intersection of two generic properties is generic. -/
theorem IsGeneric.and {K : Type*} [Field K] {ι : Type*} {S T : (ι → K) → Prop}
    (hS : IsGeneric S) (hT : IsGeneric T) : IsGeneric (fun θ => S θ ∧ T θ) := by
  obtain ⟨p, hp, hpS⟩ := hS
  obtain ⟨q, hq, hqT⟩ := hT
  refine ⟨p * q, mul_ne_zero hp hq, fun θ hθ => ?_⟩
  rw [map_mul] at hθ
  exact ⟨hpS θ (left_ne_zero_of_mul hθ), hqT θ (right_ne_zero_of_mul hθ)⟩

/-- Generic linear independence of the `zₙ` over `ℂ`, from the full-rank point of `h+1` neurons. -/
theorem generic_indep_complex (d : ℕ) (hd : 2 ≤ d)
    (hnd : ∃ θ : Idx (Nof d + 1) d → ℂ, finrank ℂ (terracini θ) = (Nof d + 1) * (3 * d - 2)) :
    IsGeneric (fun θ : Idx (Nof d) d → ℂ =>
      LinearIndependent ℂ (fun n => zvec (vecW θ n) (vecV θ n) (vecU θ n))) := by
  obtain ⟨θ0, h0⟩ := hnd
  have hi := indep_of_full hd h0
  let θ1 : Idx (Nof d) d → ℂ := fun x => θ0 (Fin.castSucc x.1, x.2)
  have h1 : LinearIndependent ℂ (fun n : Fin (Nof d) => zvec (vecW θ1 n) (vecV θ1 n) (vecU θ1 n)) :=
    hi.comp Fin.castSucc (Fin.castSucc_injective _)
  obtain ⟨p, hp, hpS⟩ := generic_indep θ1 h1
  exact ⟨p, hp, hpS⟩

/-- **Generic identifiability of the points (vector level)**: from `MM_identifiable_proj`,
`secant_proper` and
the generic linear independence of the `zₙ` (proved). -/
theorem MM_identifiable (d : ℕ) (hd : 2 ≤ d)
    (hineq : 2 * ((Nof d + 1) * (3 * d - 2)) ≤ d * d * (d + 1))
    (hGauss : GaussInjective ℂ d)
    (hnd : ∃ θ : Idx (Nof d + 1) d → ℂ, finrank ℂ (terracini θ) = (Nof d + 1) * (3 * d - 2)) :
    IsGeneric (fun θ : Idx (Nof d) d → ℂ =>
      ∀ θ' : Idx (Nof d) d → ℂ, sumz θ' = sumz θ →
        ∃ σ : Equiv.Perm (Fin (Nof d)), ∀ n,
          zvec (vecW θ' (σ n)) (vecV θ' (σ n)) (vecU θ' (σ n)) =
            zvec (vecW θ n) (vecV θ n) (vecU θ n)) := by
  have hG := (MM_identifiable_proj d hd hineq hGauss hnd).and
    ((secant_proper d hd hnd).and (generic_indep_complex d hd hnd))
  obtain ⟨q, hq, hqS⟩ := hG
  refine ⟨q, hq, fun θ hθ θ' hsum => ?_⟩
  obtain ⟨hproj, hsec, hind⟩ := hqS θ hθ
  have hnz : ∀ n, zvec (vecW θ' n) (vecV θ' n) (vecU θ' n) ≠ 0 := by
    intro n hn
    exact hsec θ' ⟨n, hn⟩ hsum
  obtain ⟨σ, hσ⟩ := hproj θ' hsum hnz
  choose c hc hcz using hσ
  refine ⟨σ, fun n => ?_⟩
  -- Σ (c n - 1) zₙ = 0
  have hs : ∑ n, (c n - 1) • zvec (vecW θ n) (vecV θ n) (vecU θ n) = 0 := by
    have e1 : sumz θ' = ∑ n, zvec (vecW θ' (σ n)) (vecV θ' (σ n)) (vecU θ' (σ n)) := by
      unfold sumz
      exact (Equiv.sum_comp σ (fun m => zvec (vecW θ' m) (vecV θ' m) (vecU θ' m))).symm
    have e2 : sumz θ' = ∑ n, c n • zvec (vecW θ n) (vecV θ n) (vecU θ n) := by
      rw [e1]; exact Finset.sum_congr rfl fun n _ => hcz n
    have e3 : sumz θ = ∑ n, zvec (vecW θ n) (vecV θ n) (vecU θ n) := rfl
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
    rw [← e2, ← e3, hsum, sub_self]
  have := Fintype.linearIndependent_iff.mp hind _ hs n
  have hcn : c n = 1 := sub_eq_zero.mp this
  rw [hcz n, hcn, one_smul]

end GenId

/-! ## Part 12: descent from equal `z`-points to the symmetry relation -/
namespace GenId
open Module

section Descent
variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- Equal `zvec` ⇒ equal neuron functions. -/
lemma fun_eq_of_zvec {w v u w' v' u' : Fin d → K} (h : zvec w' v' u' = zvec w v u) :
    ∀ x, (dualOf w x * dualOf v x) • u = (dualOf w' x * dualOf v' x) • u' := by
  intro x
  funext k
  have hk := congr_fun h k
  have e : ∀ (a b c : Fin d → K), ∑ i, ∑ j, x i * x j * (zvec a b c k) i j
      = c k * (2 * ((∑ i, a i * x i) * (∑ i, b i * x i))) := by
    intro a b c
    rw [← quad_symMul a b x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zvec, Matrix.smul_apply, smul_eq_mul]
    ring
  have e1 := e w v u
  have e2 := e w' v' u'
  rw [hk] at e2
  rw [e1] at e2
  simp only [Pi.smul_apply, smul_eq_mul, dualOf_apply]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  linear_combination e2

/-- Neuron-level descent. -/
lemma neuron_descent {w v u w' v' u' : Fin d → K} (hw : w ≠ 0) (hv : v ≠ 0) (hu : u ≠ 0)
    (h : zvec w' v' u' = zvec w v u) :
    ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧ u' = (α * β)⁻¹ • u ∧
      ((w' = α • w ∧ v' = β • v) ∨ (w' = α • v ∧ v' = β • w)) := by
  obtain ⟨α, β, hα, hβ, hu', hc⟩ := fibre (dualOf_ne_zero hw) (dualOf_ne_zero hv) hu (fun x =>
      fun_eq_of_zvec h x)
  refine ⟨α, β, hα, hβ, hu', ?_⟩
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [← dualOf_smul] at h1 h2
    exact ⟨dualOf_injective h1, dualOf_injective h2⟩
  · right
    rw [← dualOf_smul] at h1 h2
    exact ⟨dualOf_injective h1, dualOf_injective h2⟩

/-- **Descent.** If all neurons of `θ` are nonzero and the `z`-points of `θ'` are those of `θ` up
to a permutation,
then the layers are related by the symmetry relation `Equivalent`. -/
theorem equivalent_of_zvec {N : ℕ} {θ θ' : Idx N d → K}
    (hw : ∀ n, vecW θ n ≠ 0) (hv : ∀ n, vecV θ n ≠ 0) (hu : ∀ n, vecU θ n ≠ 0)
    (σ : Equiv.Perm (Fin N))
    (h : ∀ n, zvec (vecW θ' (σ n)) (vecV θ' (σ n)) (vecU θ' (σ n)) =
      zvec (vecW θ n) (vecV θ n) (vecU θ n)) :
    Equivalent (toLayer θ) (toLayer θ') := by
  classical
  have key : ∀ n, ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧ vecU θ' n = (α * β)⁻¹ • vecU θ (σ.symm n) ∧
      ((vecW θ' n = α • vecW θ (σ.symm n) ∧ vecV θ' n = β • vecV θ (σ.symm n)) ∨
       (vecW θ' n = α • vecV θ (σ.symm n) ∧ vecV θ' n = β • vecW θ (σ.symm n))) := by
    intro n
    have := h (σ.symm n)
    rw [Equiv.apply_symm_apply] at this
    exact neuron_descent (hw _) (hv _) (hu _) this
  choose α β hα hβ hU hcase using key
  let s : Finset (Fin N) := Finset.univ.filter fun n =>
    ¬ (vecW θ' n = α n • vecW θ (σ.symm n) ∧ vecV θ' n = β n • vecV θ (σ.symm n))
  refine ⟨σ.symm, fun n => if n ∈ s then β n else α n, fun n => if n ∈ s then α n else β n, s,
    ?_, ?_, ?_⟩
  · intro n; dsimp only; split_ifs <;> first | exact hβ n | exact hα n
  · intro n; dsimp only; split_ifs <;> first | exact hα n | exact hβ n
  · have hs : ∀ n, n ∈ s ↔ ¬ (vecW θ' n = α n • vecW θ (σ.symm n) ∧ vecV θ' n =
      β n • vecV θ (σ.symm n)) := by
      intro n; simp [s]
    have hs2 : ∀ n, n ∈ s → (vecW θ' n = α n • vecV θ (σ.symm n) ∧ vecV θ' n =
        β n • vecW θ (σ.symm n)) := by
      intro n hn
      rcases hcase n with h1 | h1
      · exact absurd h1 ((hs n).mp hn)
      · exact h1
    have hs1 : ∀ n, n ∉ s → (vecW θ' n = α n • vecW θ (σ.symm n) ∧ vecV θ' n =
        β n • vecV θ (σ.symm n)) := by
      intro n hn
      by_contra hc
      exact hn ((hs n).mpr hc)
    unfold toLayer BilinearLayer.swapAt BilinearLayer.rescale BilinearLayer.permute
    simp only [Function.comp]
    congr 1
    · funext n
      by_cases hn : n ∈ s
      · simp only [hn, ite_true]; rw [(hs2 n hn).1, dualOf_smul]
      · simp only [hn, ite_false]; rw [(hs1 n hn).1, dualOf_smul]
    · funext n
      by_cases hn : n ∈ s
      · simp only [hn, ite_true]; rw [(hs2 n hn).2, dualOf_smul]
      · simp only [hn, ite_false]; rw [(hs1 n hn).2, dualOf_smul]
    · funext n
      by_cases hn : n ∈ s
      · simp only [hn, ite_true, mul_comm (β n)]; exact hU n
      · simp only [hn, ite_false]; exact hU n

end Descent

section Main

/-- Nonvanishing of the neurons is a generic condition (the polynomial `∏ₙ X(n,0,0) X(n,1,0)
X(n,2,0)`). -/
noncomputable def nzPoly (N d : ℕ) [NeZero d] (K : Type*) [Field K] : MvPolynomial (Idx N d) K :=
  ∏ n : Fin N, (MvPolynomial.X (n, 0, ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) *
    MvPolynomial.X (n, 1, ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) *
    MvPolynomial.X (n, 2, ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩))

end Main

end GenId

/-! ## Part 13: transfer of genericity from ℂ to ℝ -/
namespace GenId
open Module

section Transfer
variable {ι : Type*}

/-- Real parts of the coefficients of a complex polynomial. -/
noncomputable def polyRe (q : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ m ∈ q.support, MvPolynomial.monomial m (q.coeff m).re
/-- Imaginary parts of the coefficients of a complex polynomial. -/
noncomputable def polyIm (q : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ m ∈ q.support, MvPolynomial.monomial m (q.coeff m).im

lemma coeff_polyRe (q : MvPolynomial ι ℂ) (m : ι →₀ ℕ) : (polyRe q).coeff m = (q.coeff m).re := by
  classical
  unfold polyRe
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; simp [MvPolynomial.notMem_support_iff.mp h]

lemma coeff_polyIm (q : MvPolynomial ι ℂ) (m : ι →₀ ℕ) : (polyIm q).coeff m = (q.coeff m).im := by
  classical
  unfold polyIm
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; simp [MvPolynomial.notMem_support_iff.mp h]

lemma eval_split (q : MvPolynomial ι ℂ) (θ : ι → ℝ) :
    MvPolynomial.eval (fun i => (θ i : ℂ)) q =
      (MvPolynomial.eval θ (polyRe q) : ℂ) + Complex.I * (MvPolynomial.eval θ (polyIm q) : ℂ) := by
  conv_lhs => rw [q.as_sum]
  simp only [polyRe, polyIm, map_sum, MvPolynomial.eval_monomial, Complex.ofReal_sum,
      Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finsupp.prod, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring

/-- A nonzero complex polynomial yields a nonzero real polynomial whose nonvanishing at a real
point implies nonvanishing of the complex one there. -/
theorem real_poly (q : MvPolynomial ι ℂ) (hq : q ≠ 0) :
    ∃ p : MvPolynomial ι ℝ, p ≠ 0 ∧ ∀ θ : ι → ℝ, MvPolynomial.eval θ p ≠ 0 →
      MvPolynomial.eval (fun i => (θ i : ℂ)) q ≠ 0 := by
  classical
  refine ⟨polyRe q ^ 2 + polyIm q ^ 2, ?_, ?_⟩
  · intro h0
    apply hq
    have hre : polyRe q = 0 := by
      apply MvPolynomial.funext; intro θ
      have := congrArg (MvPolynomial.eval θ) h0
      simp only [map_add, map_pow, map_zero] at this
      have h1 := sq_nonneg (MvPolynomial.eval θ (polyRe q))
      have h2 := sq_nonneg (MvPolynomial.eval θ (polyIm q))
      simp only [map_zero]
      nlinarith
    have him : polyIm q = 0 := by
      apply MvPolynomial.funext; intro θ
      have := congrArg (MvPolynomial.eval θ) h0
      simp only [map_add, map_pow, map_zero] at this
      have h1 := sq_nonneg (MvPolynomial.eval θ (polyRe q))
      have h2 := sq_nonneg (MvPolynomial.eval θ (polyIm q))
      simp only [map_zero]
      nlinarith
    ext m
    have a := coeff_polyRe q m
    have b := coeff_polyIm q m
    rw [hre] at a; rw [him] at b
    apply Complex.ext
    · simpa using a.symm
    · simpa using b.symm
  · intro θ hθ hz
    rw [eval_split] at hz
    apply hθ
    have h1 : (MvPolynomial.eval θ (polyRe q) : ℂ) = 0 ∧ (MvPolynomial.eval θ (polyIm q) : ℂ) =
        0 := by
      have a := congrArg Complex.re hz
      have b := congrArg Complex.im hz
      simp at a b
      exact ⟨by simp [a], by simp [b]⟩
    have h2 : MvPolynomial.eval θ (polyRe q) = 0 := by exact_mod_cast h1.1
    have h3 : MvPolynomial.eval θ (polyIm q) = 0 := by exact_mod_cast h1.2
    simp [h2, h3]

end Transfer
end GenId

/-! ## Part 14: the main theorems -/
namespace GenId
open Module

section MainThm

lemma nz_of_eval {K : Type*} [Field K] {d N : ℕ} [NeZero d] {θ : Idx N d → K}
    (h : MvPolynomial.eval θ (nzPoly N d K) ≠ 0) :
    (∀ n, vecW θ n ≠ 0) ∧ (∀ n, vecV θ n ≠ 0) ∧ (∀ n, vecU θ n ≠ 0) := by
  simp only [nzPoly, map_prod, map_mul, MvPolynomial.eval_X, ne_eq, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists, mul_eq_zero, not_or] at h
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · exact (h n).1.1 (by simpa [vecW] using congr_fun hn ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)
  · exact (h n).1.2 (by simpa [vecV] using congr_fun hn ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)
  · exact (h n).2 (by simpa [vecU] using congr_fun hn ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)

lemma nzPoly_ne_zero {K : Type*} [Field K] {d N : ℕ} [NeZero d] : nzPoly N d K ≠ 0 := by
  unfold nzPoly
  rw [Finset.prod_ne_zero_iff]
  intro n _
  exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
      (MvPolynomial.X_ne_zero _)

/-- **Main theorem over `ℂ`** (modulo the three `sorry`s of Part 4):
for `d ≥ 33` and `N = round(8d/3)`, generic parameters `θ` have the property that any `θ'`
computing the same
function is obtained from `θ` by permutation, rescaling and `w ↔ v` swaps. -/
theorem main_complex (d : ℕ) (hd : 33 ≤ d) :
    IsGeneric (fun θ : Idx (Nof d) d → ℂ => ∀ θ' : Idx (Nof d) d → ℂ,
      Φ θ' = Φ θ → Equivalent (toLayer θ) (toLayer θ')) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q, hq, hS⟩ := MM_identifiable d (by omega) (ineq_MM d (by omega)) (gaussInjective (by
      omega))
    (BC_nondefective d hd)
  refine ⟨q * nzPoly (Nof d) d ℂ, mul_ne_zero hq nzPoly_ne_zero, ?_⟩
  intro θ hθ θ' hΦ
  rw [map_mul] at hθ
  obtain ⟨hw, hv, hu⟩ := nz_of_eval (right_ne_zero_of_mul hθ)
  obtain ⟨σ, hσ⟩ := hS θ (left_ne_zero_of_mul hθ) θ' (sumz_eq_of_Φ_eq hΦ)
  exact equivalent_of_zvec hw hv hu σ hσ

lemma zvec_ofReal {d : ℕ} (w v u : Fin d → ℝ) (k : Fin d) (i j : Fin d) :
    zvec (fun i => (w i : ℂ)) (fun i => (v i : ℂ)) (fun i => (u i : ℂ)) k i j =
        ((zvec w v u k i j : ℝ) : ℂ) := by
  simp [zvec, symMul, Matrix.vecMulVec_apply]

lemma sumz_ofReal {d N : ℕ} (θ : Idx N d → ℝ) (k i j : Fin d) :
    sumz (fun x => (θ x : ℂ)) k i j = ((sumz θ k i j : ℝ) : ℂ) := by
  simp only [sumz, Matrix.sum_apply, Finset.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact zvec_ofReal (vecW θ n) (vecV θ n) (vecU θ n) k i j

/-- **Main theorem over `ℝ`.** Same statement for real parameters, genericity given by a nonzero
*real* polynomial. -/
theorem main_real (d : ℕ) (hd : 33 ≤ d) :
    IsGeneric (fun θ : Idx (Nof d) d → ℝ => ∀ θ' : Idx (Nof d) d → ℝ,
      Φ θ' = Φ θ → Equivalent (toLayer θ) (toLayer θ')) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q, hq, hS⟩ := MM_identifiable d (by omega) (ineq_MM d (by omega)) (gaussInjective (by
      omega))
    (BC_nondefective d hd)
  obtain ⟨p, hp, hpq⟩ := real_poly (q * nzPoly (Nof d) d ℂ) (mul_ne_zero hq nzPoly_ne_zero)
  refine ⟨p, hp, ?_⟩
  intro θ hθ θ' hΦ
  have hc := hpq θ hθ
  rw [map_mul] at hc
  obtain ⟨hw, hv, hu⟩ := nz_of_eval (right_ne_zero_of_mul hc)
  have hsum : sumz (fun x => (θ' x : ℂ)) = sumz (fun x => (θ x : ℂ)) := by
    have := sumz_eq_of_Φ_eq hΦ
    funext k; ext i j
    rw [sumz_ofReal, sumz_ofReal, this]
  obtain ⟨σ, hσ⟩ := hS _ (left_ne_zero_of_mul hc) _ hsum
  have hσ' : ∀ n, zvec (vecW θ' (σ n)) (vecV θ' (σ n)) (vecU θ' (σ n)) =
      zvec (vecW θ n) (vecV θ n) (vecU θ n) := by
    intro n
    funext k; ext i j
    have := congr_fun (congr_fun (congr_fun (hσ n) k) i) j
    have e1 := zvec_ofReal (vecW θ' (σ n)) (vecV θ' (σ n)) (vecU θ' (σ n)) k i j
    have e2 := zvec_ofReal (vecW θ n) (vecV θ n) (vecU θ n) k i j
    exact_mod_cast (e1.symm.trans (this.trans e2))
  have hw' : ∀ n, vecW θ n ≠ 0 := by
    intro n h0; apply hw n; funext i; simp [vecW, show θ (n, 0, i) =
        0 from by simpa [vecW] using congr_fun h0 i]
  have hv' : ∀ n, vecV θ n ≠ 0 := by
    intro n h0; apply hv n; funext i; simp [vecV, show θ (n, 1, i) =
        0 from by simpa [vecV] using congr_fun h0 i]
  have hu' : ∀ n, vecU θ n ≠ 0 := by
    intro n h0; apply hu n; funext i; simp [vecU, show θ (n, 2, i) =
        0 from by simpa [vecU] using congr_fun h0 i]
  exact equivalent_of_zvec hw' hv' hu' σ hσ'

end MainThm
end GenId
