# Generic neuron identifiability of bilinear layers

*Draft, not yet reviewed by an expert.*

## Statement

A bilinear layer with `N` neurons on `ℂ^d` is

  F(x) = Σ_{n=1}^{N} (w_n·x)(v_n·x) u_n,  w_n, v_n, u_n ∈ ℂ^d.

F is unchanged by permuting the neurons, by rescaling a neuron (w, v, u) ↦ (αw, βv, u/(αβ)) with α, β ≠ 0, and by swapping w ↔ v within a neuron. Call two parameter sets *equivalent* if they differ by these operations.

**Theorem.** Let d ≥ 33 and N = round(8d/3). For generic parameters θ (outside the zero set of a nonzero polynomial), every θ′ with F_{θ′} = F_θ is equivalent to θ. The same holds for real parameters, with real rescalings.

More generally, the proof works for every N with N + 1 ≤ D/(3d−2) − (3d−2), where D = d²(d+1)/2. For d = 15, …, 32 it goes through with step 2.2 replaced by exact computer rank certificates (not included here). It says nothing about d ≤ 14.

## Notation

- A = B = ℂ^d, L = Sym²A ⊗ B, D = dim L = d²(d+1)/2.
- Since F is quadratic, F_θ is determined by the tensor T_θ = Σ_n z_n ∈ L, where z_n = sym(w_n v_n) ⊗ u_n.
- Z̃ ⊂ L is the closure of the set of all sym(wv) ⊗ u. It is an affine cone of dimension 3d−2: rank-≤2 symmetric matrices form a variety of dimension 2d−1, u adds d, and one overall scalar is shared. Z = P(Z̃) ⊂ P(L) = P^{D−1} has dimension n = 3d−3.
- σ_h(Z̃) is the closure of the set of sums of h points of Z̃. *h-nondefective* means dim σ_h(Z̃) = h(3d−2). *h-identifiable* means a generic point of σ_h has a unique decomposition into h points of Z.

## 1. Cited theorems

- **[BC]** Blomenhofer–Casarotti, arXiv:2312.12335, Thm 1.1 (over ℂ). Let G be a group, L an irreducible G-module and V ⊂ L an irreducible G-stable affine cone of dimension N_V. Then V is m-nondefective for all m ≤ dim L / N_V − N_V.
- **[MM]** Massarenti–Mella, arXiv:2210.13524, Thm 1.5 (algebraically closed, characteristic 0). Let X ⊂ P^r be irreducible and non-degenerate of dimension n, with h ≥ 1. If (h+1)n + h ≤ r, X has non-degenerate Gauss map, and X is not (h+1)-defective, then X is h-identifiable. No smoothness is assumed.

## 2. Steps

**2.1 Z̃ satisfies the hypotheses of [BC] and [MM].** Z̃ is the closure of the image of an irreducible variety, so it is irreducible. It is stable under G = GL(A) × GL(B), and L = Sym²A ⊗ B is an irreducible G-module. Z̃ spans L, because the sym(wv) span Sym²A and the u span B, so Z is non-degenerate.

**2.2 Non-defectivity ([BC]).** Take m = N + 1 and N_V = 3d−2. The condition N + 1 ≤ D/(3d−2) − (3d−2) holds for d = 33 (89 ≤ 93.9) and fails for d = 32 (86 > 85.7). It keeps holding for all larger d, since the right side grows like d²/6 and the left like 8d/3. So Z̃ is (N+1)-nondefective for every d ≥ 33.

**2.3 Dimension condition of [MM].** With h = N, n = 3d−3 and r = D−1, the condition (h+1)n + h ≤ r is equivalent to (N+1)(3d−2) ≤ D. This follows from 2.2.

**2.4 The Gauss map of Z is injective (for d ≥ 2).** Let z = M ⊗ u with M = sym(wv) of rank 2. The tangent space to Z̃ at z is

  T_z = T_M ⊗ u + M ⊗ B,  T_M = sym(w·A) + sym(v·A),

where T_M, of dimension 2d−1 and containing M, is the tangent space to the rank-≤2 symmetric matrices. View elements of L as linear maps B* → Sym²A. An element X ⊗ u + M ⊗ y has rank ≤ 1 exactly when y ∥ u or X ∈ ⟨M⟩. So the rank-≤1 elements of T_z form the union of the two linear spaces L₁ = T_M ⊗ u and L₂ = M ⊗ B. Neither contains the other (their dimensions are 2d−1 and d, both ≥ 2), so they are its two irreducible components. All elements of L₁ have B-factor [u], and all elements of L₂ have Sym²-factor [M]. So the subspace T_z determines [u] and [M], hence [z]. In particular the Gauss map is generically finite, i.e. non-degenerate.

**2.5 Applying [MM].** By 2.1–2.4, Z is N-identifiable. The map θ ↦ T_θ is dominant onto σ_N(Z̃), so for generic θ the tensor T_θ has a unique decomposition into N points of Z, up to order and scalars.

- *No decomposition with fewer terms.* By 2.2, dim σ_{N−1}(Z̃) < dim σ_N(Z̃), so a generic T_θ is not a sum of N−1 points of Z̃. Hence in any θ′ with T_{θ′} = T_θ, every z′_n is nonzero.
- *The scalars are 1.* Non-defectivity means the tangent spaces at generic points z_n are linearly independent (Terracini's lemma), and z_n lies in its own tangent space, so the z_n are linearly independent. If z′_{σ(n)} = c_n z_n and Σ z′ = Σ z, then every c_n = 1.

**2.6 From points to neurons.** Suppose sym(w′v′) ⊗ u′ = sym(wv) ⊗ u with w ∦ v and u ≠ 0. Then sym(w′v′) = c·sym(wv) and u′ = u/c for some c ≠ 0. As quadratic forms, (w′·x)(v′·x) = c (w·x)(v·x), and unique factorisation in ℂ[x] gives {w′, v′} = {αw, βv} with αβ = c. This is exactly the rescaling and swap symmetries. Generic θ has w_n ∦ v_n and u_n ≠ 0.

**2.7 Real parameters.** If q is a nonzero complex polynomial, the real points where q ≠ 0 contain the complement of the zero set of a nonzero real polynomial (one of Re q, Im q). A real θ in that set has a unique decomposition among all complex decompositions, so in particular among real ones. When w, v, u are real, the scalars α, β in 2.6 are real.

## 3. Status

| step | status |
|---|---|
| [BC], [MM] | cited; statements checked against the papers |
| 2.1–2.7 | hand proofs. 2.4, the second bullet of 2.5, 2.6, 2.7 and the arithmetic of 2.3 are also proved in Lean |
| d = 15..32 | same argument, with [BC] replaced by exact computer certificates of (N+1)-nondefectivity (Jacobian ranks mod p); code available on request |
| d ≤ 14 | not covered: the inequality of 2.3 fails |

## 4. Lean formalisation (`lean/GenericIdentifiability.lean`)

The main theorems `main_complex` and `main_real` state the theorem above for d ≥ 33, with "generic" meaning outside the zero set of a nonzero polynomial. They depend on exactly three `sorry`s:

- `BC_nondefective`: [BC] for our Z̃, stated in Terracini form, as the existence of a point where N+1 tangent spaces span a space of dimension (N+1)(3d−2).
- `MM_identifiable_proj`: [MM] for our Z, concluding that the points [z_n] are unique up to order.
- `secant_proper`: σ_{N−1}(Z̃) is a proper subvariety of σ_N(Z̃), the first bullet of 2.5. This is a standard dimension fact that Mathlib cannot yet express.

Everything else is proved: the symmetries preserve F, equal functions give equal tensors, Gauss-map injectivity (2.4), independence of the z_n (2.5), the neuron fibre (2.6), the arithmetic of 2.3, and the passage from ℂ to ℝ (2.7). Each `sorry` has a docstring giving its specialisation and faithfulness caveats.

## 5. Related work

- **Block-term decompositions.** Domanov–De Lathauwer (arXiv:1808.02423, and later work in SIMAX) treat rank-(L,L,1) terms. Their bounds need some dimension to be at least the number of terms, i.e. N ≤ d, whereas our regime is overcomplete.
- **Polynomial networks.** Identifiability of deep polynomial networks (arXiv:2506.17093, NeurIPS 2025), and Massarenti–Mella on neurovarieties (arXiv:2511.19703), whose width conditions exclude our regime. We found no result specifically for bilinear or GLU layers.
- **Secant non-defectivity by induction.** Abo–Ottaviani–Peterson (math/0607191), Abo–Brambilla–Galuppi–Oneto (2406.20057), Ballico (2306.05932). These give methods and templates, but none covers (rank-≤2 symmetric) ⊗ vector.
- **Identifiability criteria.** Chiantini–Ottaviani–Vannieuwenhoven (1403.4157) and Ballico–Bernardi–Chiantini (1706.02746). For real versus complex identifiability, see Angelini–Bocci–Chiantini (1608.07197).

We found no existing statement of generic identifiability for this layer, but the search was not exhaustive.
