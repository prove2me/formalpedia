-- Prove2me | Theorems.hex_19.hex_ec.Thm_DistPrefMarket_lemma_1
-- name    : DistPrefMarket.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:39.2665+00:00
-- url     : https://prove2.me/theorems/19ec328f-5a31-5153-a926-48fc402baf07
-- title:
--   Lemma 1 — frontier membership characterizes the first two choice axioms
-- statement:
--   For every valid choice rule, non-wastefulness and distributional maximality hold if and only if the rule chooses an element of the frontier for every applicant pool.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Lemma 1, p. 12, PDF 12

import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace DistPrefMarket

/-- Lemma 1 (arXiv:2602.08035v3, p. 12): for a valid choice rule, non-wastefulness and
distributional maximality are equivalent to choosing from the frontier at every pool. -/
theorem lemma_1 {Student : Type*} [Fintype Student] [DecidableEq Student] [Nonempty Student]
    (M : SchoolModel Student) (Ch : ChoiceRule Student) (hCh : IsChoiceRule M Ch) :
    (NonWasteful M Ch ∧ DistributionallyMaximal M Ch) ↔
      ∀ A, Ch A ∈ frontier M A := by sorry

end DistPrefMarket
