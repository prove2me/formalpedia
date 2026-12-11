-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm10_simultaneous_healing_forces_antisymmetric_bloch
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:57:30.019202+00:00
-- url     : https://prove2.me/submissions/8b03a339-0bc2-4139-bc3f-b1ba05d50d7c

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX
import Theorems.hex_16.hex_7e.Thm_NonTracialPetzIsingCollapse_thm09_h01_difference_linear_in_rho2

open NonTracialPetzIsingCollapse

theorem solution (b c u s r1 r2 : Int)
    (hne : r1 ≠ r2) (h1 : h01Num b c u s r1 = 0) (h2 : h01Num b c u s r2 = 0) :
    b * u = s ∧ c * u = -s ∧ (b + c) * u = 0 := by
  have hdiff : (b * u - s) * (r1 - r2) = 0 := by
    have := thm09_h01_difference_linear_in_rho2 b c u s r1 r2
    omega
  have hbu : b * u = s := by
    rcases Int.mul_eq_zero.mp hdiff with h0 | h0
    · omega
    · omega
  unfold h01Num at h1
  have hcu : c * u = -s := by
    rw [show b * u - s = 0 by omega, Int.zero_mul, Int.zero_add] at h1
    omega
  exact ⟨hbu, hcu, by grind⟩
