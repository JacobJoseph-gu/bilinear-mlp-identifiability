# Generic neuron identifiability of bilinear MLP layers

> **Status:** the proof combines two published theorems (Blomenhofer–Casarotti and Massarenti–Mella), taken as given, with new connecting steps. The connecting steps are proved in Lean; the only `sorry`s are the two published theorems and one standard dimension fact. The argument has not yet been reviewed by an expert.

**Setting.** A bilinear layer `F(x) = Σₙ (wₙ·x)(vₙ·x) uₙ`, `wₙ,vₙ,uₙ ∈ ℂ^d` (or ℝ^d), `N` neurons. Known symmetries: permuting neurons, rescaling `(αw, βv, u/(αβ))`, swapping `w↔v`.

**Claim.** For `d ≥ 33` and `N = round(8d/3)` (this includes LLM scale, e.g. d = 4096, N = 11008), generic weights determine the neurons up to these symmetries (global identifiability, over ℂ and for real generic weights). More generally the argument works whenever `N+1 ≤ d²(d+1)/(2(3d−2)) − (3d−2)`. For `d = 15..32` the same argument works with Blomenhofer–Casarotti replaced by exact computer rank certificates (code available on request, not included); `d ≤ 14` is not covered.

**Proof in one line.** The neuron tensors `sym(w⊗v)⊗u` form a GL(d)×GL(d)-invariant cone `Z`; Blomenhofer–Casarotti give non-defectivity of its secant varieties, Massarenti–Mella turn non-defectivity plus an injective Gauss map into unique decomposition, and short hand lemmas (Gauss map of `Z`, factorising rank-2 quadrics, ℂ→ℝ) finish. See [PROOF.md](PROOF.md).

| Piece | Status |
|---|---|
| Massarenti–Mella Thm 1.5 | cited; Lean `sorry` (`MM_identifiable_proj`) |
| Blomenhofer–Casarotti Thm 1.1 | cited; Lean `sorry` (`BC_nondefective`) |
| `σ_{N−1}` proper subvariety | standard (dimension count); Lean `sorry` (`secant_proper`) |
| Gauss map injective; neuron fibre = symmetries; ℂ→ℝ; assembly | hand proof and Lean (proved) |

## Lean
`cd lean && lake build` (toolchain in `lean-toolchain`, Mathlib pinned in `lakefile.toml`). `GenericIdentifiability.lean` should report exactly 3 `sorry` warnings. The file is self-contained: it also proves that the symmetries preserve the layer.

## References
* A. Blomenhofer, A. Casarotti, arXiv:2312.12335, Thm 1.1.
* A. Massarenti, M. Mella, arXiv:2210.13524, Thm 1.5.
See PROOF.md for the full argument and related work.

## Author
**Jacob J. Richardson.** The results, proofs and Lean code in this repository were produced with Claude (Anthropic) and have not yet been independently verified.

License: Apache-2.0.
