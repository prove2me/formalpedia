-- Prove2me | solution 2 for RechtReComplete45.c4_strictly_gt_quarter_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:28:09.271018+00:00
-- url     : https://prove2.me/submissions/f4c07396-18eb-438e-80a6-4dacf75b70ab

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
import Theorems.hex_e6.hex_6a.Thm_RechtReComplete45_c4_gt_quarter_shifted

open RechtReComplete45

theorem solution (n : Int) (hn : n ≥ 4) : c4Den n < 4 * c4Num n := by
  have hy : n - 4 ≥ 0 := by omega
  have hrew : n = 4 + (n - 4) := by omega
  rw [hrew]
  have hid := c4_gt_quarter_shifted (n - 4)
  have h4 : 6408 + (n - 4) * 432 ≥ 0 := by
    have : (n - 4) * 432 ≥ 0 := Int.mul_nonneg hy (by decide)
    omega
  have h3 : 37904 + (n - 4) * (6408 + (n - 4) * 432) ≥ 0 := by
    have : (n - 4) * (6408 + (n - 4) * 432) ≥ 0 := Int.mul_nonneg hy h4
    omega
  have h2 : 111732 + (n - 4) * (37904 + (n - 4) * (6408 + (n - 4) * 432)) ≥ 0 := by
    have : (n - 4) * (37904 + (n - 4) * (6408 + (n - 4) * 432)) ≥ 0 := Int.mul_nonneg hy h3
    omega
  have h1 : 164112 + (n - 4) * (111732 + (n - 4) * (37904 + (n - 4) * (6408 + (n - 4) * 432))) ≥ 0 := by
    have : (n - 4) * (111732 + (n - 4) * (37904 + (n - 4) * (6408 + (n - 4) * 432))) ≥ 0 := Int.mul_nonneg hy h2
    omega
  have h0 : (n - 4) * (164112 + (n - 4) * (111732 + (n - 4) * (37904 + (n - 4) * (6408 + (n - 4) * 432)))) ≥ 0 :=
    Int.mul_nonneg hy h1
  omega
