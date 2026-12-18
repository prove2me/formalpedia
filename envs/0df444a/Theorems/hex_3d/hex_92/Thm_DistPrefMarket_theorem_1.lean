-- Prove2me | Theorems.hex_3d.hex_92.Thm_DistPrefMarket_theorem_1
-- name    : DistPrefMarket.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:17.874709+00:00
-- url     : https://prove2.me/theorems/3d921f7b-e311-57a6-a164-af6e0d799eaf
-- title:
--   Theorem 1 — universal uniqueness characterization of distributional choice
-- statement:
--   Under the upper-bound property, maximizer holds if and only if, for every strict priority ranking, the induced distributional choice rule is the unique valid choice rule that is non-wasteful, distributionally maximal, and free of justified envy.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Theorem 1, p. 17, PDF 17

import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace DistPrefMarket

/-- Theorem 1 (arXiv:2602.08035v3, p. 17): under upper bound, maximizer is equivalent to
universal uniqueness of the distributional choice rule under the three choice axioms. -/
theorem theorem_1 {Student : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] (M : SchoolModel Student) (hub : HasUpperBound M) :
    HasMaximizer M ↔
      ∀ π : LinearOrder Student,
        IsUniqueAxiomaticChoice M π (distributionalChoice M π) := by sorry

end DistPrefMarket
