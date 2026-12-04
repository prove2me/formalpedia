-- Prove2me | solution 1 for PiPower.pi_binary_digit_density
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:04:35.937188+00:00
-- url     : https://prove2.me/submissions/2a7fc299-9a09-4770-bd29-d08b5b7473d9

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_29.hex_b3.Thm_PiPower_fractionalDigit_bounds
import Theorems.hex_66.hex_cc.Thm_PiPower_pi_other_digit_density

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (d : Fin 2) :
    Tendsto (fun n : ℕ =>
      (((Finset.range n).filter fun k => fractionalDigit Real.pi 2 k = d.val).card : ℝ) /
        Real.log n) atTop atTop := by
  have digit (k : ℕ) : fractionalDigit Real.pi 2 k ≠ 1 - (d.val : ℤ) ↔
      fractionalDigit Real.pi 2 k = d.val := by
    have := fractionalDigit_bounds Real.pi (b := 2) (by decide) k
    have := d.isLt
    omega
  simpa only [otherDigitCount, digit] using pi_other_digit_density 2 (by decide) (1 - (d.val : ℤ))
