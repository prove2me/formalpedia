-- Prove2me | Theorems.hex_48.hex_bf.Thm_ChoresWMMS_theorem_2
-- name    : ChoresWMMS.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:31.53452+00:00
-- url     : https://prove2.me/theorems/48bf8ac5-b072-530b-b61e-06f527625b91
-- title:
--   Theorem 2 — from α-WMMS existence to a polynomial-time (2α+ϵ)-WMMS allocation
-- statement:
--   For every constant $\epsilon>0$ there is a polynomial-time algorithm that, given a rational instance (at least one agent, positive weights, nonnegative costs) and a rational $\alpha\ge1$ such that the instance has an $\alpha$-WMMS allocation, outputs a $(2\alpha+\epsilon)$-WMMS allocation.
--
--   Differences from the source:
--   - generalization: weights normalized (∑ w_i = 1, 0 < w_i < 1) and sorted w_1 ≥ ⋯ ≥ w_n → any positive rational weights in any order (I.toInstance.Valid); reason: WMMS and its approximation guarantees are invariant under scaling all weights and relabelling agents; the paper's instances are the special case
--   - encoding: 'can be computed in polynomial time' for 'any instance' (no computation model fixed) → a total function F : List Bool → List Bool with CookPvsNP.PolyTimeComputable F (one-tape Turing machine, time |x|^k + k), applied to the canonical self-delimiting binary code of a rational instance with at least one agent, whose output is the code of an allocation with the stated guarantee; the polynomial may depend on ϵ; reason: explicit machine model and input/output coding (plan decision: rational data, binary encoding, ϵ a fixed constant)
--   - encoding: 'given any instance' and α → rational weights, costs and α ≥ 1, passed as the instance code followed by the code of α; reason: finite inputs for a Turing machine (plan decision)
-- source:
--   arXiv:2510.06581v2, Theorem 2, p. 8 (proof Appendix A.2, pp. 29-30)

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

/-- Theorem 2 (arXiv:2510.06581v2, p. 8): for every constant `ϵ > 0` there is a polynomial-time
algorithm that, given a rational instance and a rational `α ≥ 1` such that an `α`-WMMS
allocation exists, outputs a `(2α + ϵ)`-WMMS allocation. -/
theorem theorem_2 (ϵ : ℝ) (hϵ : 0 < ϵ) :
    ∃ F : List Bool → List Bool, CookPvsNP.PolyTimeComputable F ∧
      ∀ (I : RatInstance) (α : ℚ), I.toInstance.Valid → 1 ≤ α →
        (∃ A : Fin I.m → Fin (I.nPred + 1), IsApproxWMMS I.toInstance (α : ℝ) A) →
        ∃ A : Fin I.m → Fin (I.nPred + 1), F (I.code ++ encRat α) = allocationCode A ∧
          IsApproxWMMS I.toInstance (2 * (α : ℝ) + ϵ) A := by sorry

end ChoresWMMS
