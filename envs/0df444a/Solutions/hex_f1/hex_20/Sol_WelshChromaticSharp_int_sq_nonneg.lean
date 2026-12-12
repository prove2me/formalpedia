-- Prove2me | solution 1 for WelshChromaticSharp.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:05:23.65409+00:00
-- url     : https://prove2.me/submissions/8402cca1-688c-4967-b082-1446dfbd2307

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
      have hneg : 0 ≤ -a := by omega
      have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
      rw [heq]; exact Int.mul_nonneg hneg hneg
