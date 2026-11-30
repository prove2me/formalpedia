-- Prove2me | solution 1 for ActuarialValuation.cm1AccumulatedSalaryBase_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-10T07:40:13.338738+00:00
-- url     : https://prove2.me/submissions/503df69d-f7ec-497e-afa8-31beffa946d8

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c4.hex_98.Def_actuarial_cm1AccumulatedSalaryBase

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open ActuarialValuation

theorem solution (salary growth : ℕ → ℝ) : cm1AccumulatedSalaryBase salary growth 0 = 0 := by
  simp [cm1AccumulatedSalaryBase]
