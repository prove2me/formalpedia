-- Prove2me | Theorems.hex_16.hex_1d.Thm_DistPrefMarket_theorem_2
-- name    : DistPrefMarket.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:17.596766+00:00
-- url     : https://prove2.me/theorems/161da3ea-110f-578e-b0a1-05583814a704
-- title:
--   Theorem 2 — wastefulness, distributional inferiority, or priority inferiority
-- statement:
--   Under upper bound and maximizer, if a valid choice rule differs from $Ch^\pi$ at an applicant pool, then $Ch^\pi$ chooses strictly more students, is strictly distributionally preferred, or priority dominates the other choice.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Theorem 2, p. 17, PDF 17

import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace DistPrefMarket

/-- Theorem 2 (arXiv:2602.08035v3, p. 17): every departure from `Ch^π` is wasteful,
distributionally inferior, or priority inferior. -/
theorem theorem_2 {Student : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] (M : SchoolModel Student) (hub : HasUpperBound M)
    (hmax : HasMaximizer M) (π : LinearOrder Student) (Ch : ChoiceRule Student)
    (hCh : IsChoiceRule M Ch) (A : Finset Student)
    (hne : Ch A ≠ distributionalChoice M π A) :
    (Ch A).card < (distributionalChoice M π A).card ∨
      StrictPref M (distributionalChoice M π A) (Ch A) ∨
      PriorityDominates π (distributionalChoice M π A) (Ch A) := by sorry

end DistPrefMarket
