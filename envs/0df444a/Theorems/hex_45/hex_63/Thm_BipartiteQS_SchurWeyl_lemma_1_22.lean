-- Prove2me | Theorems.hex_45.hex_63.Thm_BipartiteQS_SchurWeyl_lemma_1_22
-- name    : BipartiteQS.SchurWeyl.lemma_1_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:03:52.446151+00:00
-- url     : https://prove2.me/theorems/45633756-daa1-5100-865d-66ce28920079
-- title:
--   Lemma 1.22 — $e_T|v_T\rangle$ is the unique highest-weight vector of $U_T=V(e_T)(\mathbb C^d)^{\otimes k}$
-- statement:
--   Let $T$ be a standard Young tableau of frame $\lambda\vdash(k,d)$ and $|v_T\rangle$ the basis vector with $i$'s at the positions in row $i$ of $T$. Then $x=e_T|v_T\rangle$ is the unique vector of highest weight in the representation $U_T=V(e_T)(\mathbb C^d)^{\otimes k}$ of $U(d)$ associated to $T$. That is:
--
--   - $x\neq0$, and $x$ is a weight vector of weight $\lambda$;
--   - every nonzero weight vector in $U_T$ has a weight that is lexicographically at most $\lambda$;
--   - every weight vector in $U_T$ of weight $\lambda$ is a scalar multiple of $x$.
--
--   Differences from the source:
--   - reading: “the unique vector of highest weight in the representation associated to T” → x ≠ 0 of weight λ; every nonzero weight vector of V(e_T)H has weight ≤ λ lexicographically; weight-λ vectors of V(e_T)H are multiples of x; reason: the representation associated to T is U_T = V(e_T)H (p. 10); weights are with respect to the diagonal torus (p. 19) and ordered lexicographically (p. 19)
--   - encoding: weights f ∈ ℤ^d, frame λ ⊢ (k, d) → IsWeightVector over diagonal unitaries with zpow characters; λ as a nonincreasing d-tuple; reason: same instances
--   - reading: standard tableau T of frame λ (λ ⊢ k, no row bound printed in the lemma) → T of a frame λ ⊢ (k, d); reason: |v_T⟩ carries the letter i in row i, so it is a basis vector of (ℂ^d)^{⊗k} only when λ has at most d rows; for more rows the lemma's object does not exist (and V(e_T)H = 0 by Corollary 1.23)
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 1.22, p. 24

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Lemma 1.22** (Christandl, arXiv:quant-ph/0604183v1, p. 24). Let `T` be a standard Young
tableau of frame `λ ⊢ (k, d)` and `|v_T⟩` the basis vector with `i`'s at the positions in row `i` of
`T`. Then `e_T |v_T⟩` is the unique vector of highest weight in the representation
`U_T = V(e_T) (ℂ^d)^{⊗k}` associated to `T`: it is nonzero and of weight `λ`, every nonzero weight
vector of `U_T` has weight lexicographically at most `λ`, and every weight vector of `U_T` of weight
`λ` is a multiple of `e_T |v_T⟩`. -/
theorem lemma_1_22 (d k : ℕ) (fr : Frame k d) (T : StdTableau fr) :
    let P := permAlg d k (youngSym T.1)
    let x := P *ᵥ basisVec (vT T.1)
    x ≠ 0 ∧ IsWeightVector x fr.toInt ∧
      (∀ y : Word d k → ℂ, y ∈ LinearMap.range (Matrix.toLin' P) → y ≠ 0 →
        ∀ f : Fin d → ℤ, IsWeightVector y f → f = fr.toInt ∨ LexLT f fr.toInt) ∧
      (∀ y : Word d k → ℂ, y ∈ LinearMap.range (Matrix.toLin' P) →
        IsWeightVector y fr.toInt → ∃ c : ℂ, y = c • x) := by sorry

end BipartiteQS.SchurWeyl
