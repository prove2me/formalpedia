-- Prove2me | Theorems.hex_0d.hex_55.Thm_DistPrefMarket_theorem_3
-- name    : DistPrefMarket.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:27.193421+00:00
-- url     : https://prove2.me/theorems/0d552d6e-fc51-5b5e-bb9c-0f96b7ef1067
-- title:
--   Theorem 3 — maximizer and coherence iff universal path independence
-- statement:
--   Under the upper-bound property, maximizer and coherence hold if and only if the distributional choice rule is path independent for every strict priority ranking.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Theorem 3, p. 18, PDF 18

import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace DistPrefMarket

/-- Theorem 3 (arXiv:2602.08035v3, p. 18): under upper bound, maximizer plus coherence is
equivalent to path independence for every priority ranking. -/
theorem theorem_3 {Student : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] (M : SchoolModel Student) (hub : HasUpperBound M) :
    (HasMaximizer M ∧ HasCoherence M) ↔
      ∀ π : LinearOrder Student, PathIndependent (distributionalChoice M π) := by sorry

end DistPrefMarket
