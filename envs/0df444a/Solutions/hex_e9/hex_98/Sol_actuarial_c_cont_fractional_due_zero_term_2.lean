-- Prove2me | solution 2 for actuarial_c_cont_fractional_due_zero_term
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:06.984173+00:00
-- url     : https://prove2.me/submissions/cb741f5f-83c1-4944-a558-54bd57a4dd6d

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c8.hex_db.Def_actuarial_c_cont_fractionalTime
import Definitions.hex_5c.hex_42.Def_actuarial_c_cont_fractionalDuePV

open ActuarialAssurances.Continuous

open MeasureTheory
theorem solution (m : ℕ) (delta t : ℝ) :
    fractionalDuePV m 0 delta t = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
