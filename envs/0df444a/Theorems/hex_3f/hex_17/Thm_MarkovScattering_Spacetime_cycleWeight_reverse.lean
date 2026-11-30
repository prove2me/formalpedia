-- Prove2me | Theorems.hex_3f.hex_17.Thm_MarkovScattering_Spacetime_cycleWeight_reverse
-- name    : MarkovScattering.Spacetime.cycleWeight_reverse
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:25:02.709505+00:00
-- url     : https://prove2.me/theorems/3f17876c-3ab3-567f-a090-3b8394d31e29
-- title:
--   Reversal of the biased cycle weights
-- statement:
--   For every natural modulus n and real tilt η, the unnormalized weight from x to y at tilt −η equals the weight from y to x at tilt η for all x and y in ℤ/nℤ.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L38-L46

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

theorem MarkovScattering.Spacetime.cycleWeight_reverse :
  ∀ (n : ℕ) (η : ℝ) (x y : ZMod n),
    Eq.{1} (MarkovScattering.Spacetime.cycleWeight n (Neg.neg.{0} η) x y) (MarkovScattering.Spacetime.cycleWeight n η y x) := by sorry
