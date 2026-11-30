-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleWeight_constant_mode
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:25:19.579854+00:00
-- url     : https://prove2.me/submissions/bacb4b61-79d8-48bd-8e0c-dbca39374c16

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

namespace MarkovScattering.Spacetime
noncomputable section
open scoped BigOperators
theorem cycleWeight_row_sum (n : ℕ) [NeZero n] (η : ℝ) (x : ZMod n) :
    ∑ y : ZMod n, cycleWeight n η x y = cycleEnergy η := by
  classical
  simp [cycleWeight, cycleEnergy, Finset.sum_add_distrib]
/-- The constant function is an eigenvector of the unnormalized circulant operator. -/
theorem _root_.solution (n : ℕ) [NeZero n] (η a : ℝ) (x : ZMod n) :
    ∑ y : ZMod n, cycleWeight n η x y * a = cycleEnergy η * a := by
  rw [← Finset.sum_mul, cycleWeight_row_sum]
end
end MarkovScattering.Spacetime
