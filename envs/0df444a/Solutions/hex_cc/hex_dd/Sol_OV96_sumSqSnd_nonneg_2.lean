-- Prove2me | solution 2 for OV96.sumSqSnd_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:15:56.658087+00:00
-- url     : https://prove2.me/submissions/de911f80-18c6-4f87-b6f5-e4c7838a4495

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Theorems.hex_16.hex_e9.Thm_OV96_int_sq_nonneg

open OV96

theorem solution (xs : List (Int × Int)) : 0 ≤ sumSqSnd xs := by
  induction xs with
  | nil => simp only [sumSqSnd]; omega
  | cons p tl ih =>
    rcases p with ⟨_, v⟩
    simp only [sumSqSnd]
    have := int_sq_nonneg v
    omega
