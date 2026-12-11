-- Prove2me | solution 1 for SunflowerBehrendV2.IntVec.sqNorm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:52:02.39954+00:00
-- url     : https://prove2.me/submissions/316d55fd-3040-4dad-ac6c-62f90f14b01c

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
import Theorems.hex_2c.hex_6a.Thm_SunflowerBehrendV2_IntVec_int_sq_nonneg

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {m : Nat} (x : IntVec m) : 0 ≤ sqNorm x := by
  induction x with
  | nil => exact Int.le_refl 0
  | cons a rest ih =>
      simp only [sqNorm, dot] at ih ⊢
      have ha := int_sq_nonneg a
      omega
