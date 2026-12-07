-- Prove2me | Theorems.hex_02.hex_a1.Thm_P06B_IndependentAdaptiveExactCost
-- name    : P06B_IndependentAdaptiveExactCost
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T17:15:59.561477+00:00
-- url     : https://prove2.me/theorems/02a1fd1d-1c31-5abd-86cd-9d77cecfc0bd
-- title:
--   Independent gadgets have exact adaptive raw-restriction cost 2t
-- statement:
--   For t independent copies of the displayed seven-variable, two-clause gadget, raw restriction to width at most two is achieved for every assignment by selecting exactly 2t variables: in each block read the common variable first, then one private variable on the unsatisfied side. Conversely, any successful selection for any actual assignment has size at least 2t. This theorem covers the independent gadget family, including t = 0; it does not assert the connected SAT/UNSAT construction or a lower bound for general CNFs.
-- source:
--   Independent gadget core of the P06-B raw-restriction research note.

import Definitions.hex_b5.hex_ac.Def_P06B_IndependentAdaptive

theorem P06B_IndependentAdaptiveExactCost (t : ℕ) : (∀ ρ : Fin t → P06BFixed.Assignment, P06BAdaptiveRelease.familyGood (P06BAdaptiveRelease.familyStrategy ρ) ρ ∧ P06BFixed.familySize (P06BAdaptiveRelease.familyStrategy ρ) = 2 * t) ∧ (∀ (q : Fin t → P06BFixed.Selected) (ρ : Fin t → P06BFixed.Assignment), P06BAdaptiveRelease.familyGood q ρ → 2 * t ≤ P06BFixed.familySize q) := by sorry
