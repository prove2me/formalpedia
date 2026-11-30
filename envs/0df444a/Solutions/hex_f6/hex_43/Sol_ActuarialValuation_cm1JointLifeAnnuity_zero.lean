-- Prove2me | solution 1 for ActuarialValuation.cm1JointLifeAnnuity_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-10T07:21:24.144997+00:00
-- url     : https://prove2.me/submissions/215c043d-ae4a-4764-be61-dcc3bbddcef6

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_d8.hex_bb.Def_actuarial_cm1JointLifeAnnuity
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open ActuarialValuation

theorem solution (discount both : ℕ → ℝ) : cm1JointLifeAnnuity discount both 0 = 0 := by
  simp [cm1JointLifeAnnuity]
