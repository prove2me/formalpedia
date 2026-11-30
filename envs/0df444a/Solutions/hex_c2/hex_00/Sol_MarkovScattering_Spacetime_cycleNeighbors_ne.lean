-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleNeighbors_ne
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:25:31.644454+00:00
-- url     : https://prove2.me/submissions/72112eeb-b956-4a83-80cd-297d26ff2cb3

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

namespace MarkovScattering.Spacetime
noncomputable section
open scoped BigOperators
theorem _root_.solution (n : ℕ) (hn : 3 ≤ n) (x : ZMod n) :
    x + 1 ≠ x - 1 := by
  intro h
  have htwo : (2 : ZMod n) = 0 := by
    have h' := (eq_sub_iff_add_eq.mp h)
    have h'' : x + 2 = x + 0 := by
      have h11 : (1 : ZMod n) + 1 = 2 := by norm_num
      simpa only [add_assoc, h11, add_zero] using h'
    exact add_left_cancel h''
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast htwo)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega
end
end MarkovScattering.Spacetime
