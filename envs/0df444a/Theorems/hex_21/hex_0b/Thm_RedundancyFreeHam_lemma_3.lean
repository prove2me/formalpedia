-- Prove2me | Theorems.hex_21.hex_0b.Thm_RedundancyFreeHam_lemma_3
-- name    : RedundancyFreeHam.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:39.126148+00:00
-- url     : https://prove2.me/theorems/210bb085-789c-5043-8549-54a03a554048
-- title:
--   Lemma 3 (Decay of correlations): $|\langle(O_{i,L}-\langle O_{i,L}\rangle)O_C\rangle|\le C_0(C_1\kappa)^\ell\|O_C\|$
-- statement:
--   There are constants $C_0,C_1,\kappa_0>0$ with $C_1\kappa_0<1$ with the following property. Let $H=\sum_jJ_jO_j$ be the canonical realization (2) of a graph of maximum degree $d\ge1$, with $|J_j|\le1$, and let $\beta\ge0$ with $\kappa=\beta^2d\le\kappa_0$. Let $A$ be the support of a term $O_i$, let $C$ be a set of sites disjoint from $A$ separated from it by a buffer of width $\ell$, and let $O_C$ be any operator supported on the left and right copies of $C$. Then, in the normalized thermofield double,
--
--   $$\bigl|\langle(O_{i,L}-\langle O_{i,L}\rangle)O_C\rangle\bigr|\le C_0(C_1\kappa)^\ell\|O_C\|\qquad(56).$$
--
--   The constants are independent of the system size, the buffer width and the support of $O_C$; correlations therefore decay at rate $\kappa=\beta^2d$ rather than $\beta d$.
--
--   Differences from the source:
--   - encoding: inverse temperature β → β ≥ 0 stated as a hypothesis; reason: the inverse temperature of the paper is nonnegative
-- source:
--   arXiv:2610.03697v1, Lemma 3, p. 17 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Lemma 3, Eq. (56), p. 17)

import Mathlib
import Definitions.hex_7a.hex_9f.Def_RedundancyFreeHam_Correlation

open Matrix

namespace RedundancyFreeHam

/-- **Lemma 3** (Decay of correlations; arXiv:2610.03697v1, p. 17). There are constants
`C_0, C_1, κ_0 > 0` with `C_1 κ_0 < 1` such that for every redundancy-free Hamiltonian
`H = Σ_j J_j O_j` in the canonical realization of a graph `G` with `|J_j| ≤ 1` and degree
`d ≥ 1`, every `β ≥ 0` with `κ = β²d ≤ κ_0`, every term `O_i` with support `A`, every set of
sites `C` disjoint from `A` at buffer width `ℓ`, and every operator `O_C` on the left and right
copies of `C`, the normalized thermofield double satisfies
`|⟨(O_{i,L} − ⟨O_{i,L}⟩) O_C⟩| ≤ C_0 (C_1 κ)^ℓ ‖O_C‖`. -/
theorem lemma_3 : ∃ C₀ C₁ κ₀ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < κ₀ ∧ C₁ * κ₀ < 1 ∧
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (J : Fin m → ℝ),
      (∀ j, |J j| ≤ 1) → 1 ≤ G.maxDegree →
      ∀ β : ℝ, 0 ≤ β → β ^ 2 * G.maxDegree ≤ κ₀ →
      ∀ (i : Fin m) (C : Finset (Fin m)) (ℓ : ℕ),
        Disjoint (canonSupport G i) C → BufferWidth G (canonSupport G i) C ℓ →
        ∀ OC : Matrix (QBasis (Fin m ⊕ Fin m)) (QBasis (Fin m ⊕ Fin m)) ℂ,
          IsSupportedOn (bothCopies C) OC →
          ‖vecExpect (canonTFD G J β)
              ((pauliString (leftString (canonicalString G i)) -
                vecExpect (canonTFD G J β) (pauliString (leftString (canonicalString G i))) • 1) *
                OC)‖ ≤
            C₀ * (C₁ * (β ^ 2 * G.maxDegree)) ^ ℓ * opNorm OC := by sorry

end RedundancyFreeHam
