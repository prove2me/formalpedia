-- Prove2me | solution 2 for RechtReComplete45.c4_strictly_lt_one_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T21:13:22.967511+00:00
-- url     : https://prove2.me/submissions/2f5e7133-29b7-4c31-aa38-c592a3744ee1

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
import Theorems.hex_ea.hex_15.Thm_RechtReComplete45_c4_gap_shifted_identity

open RechtReComplete45

theorem solution (n : Int) (hn : n ≥ 4) : c4Num n < c4Den n := by
  have hy : n - 4 ≥ 0 := by omega
  have hrew : n = 4 + (n - 4) := by omega
  rw [hrew]
  have hid := c4_gap_shifted_identity (n - 4)
  have h5 : 1188 + (n - 4) * 81 ≥ 0 := by
    have : (n - 4) * 81 ≥ 0 := Int.mul_nonneg hy (by decide)
    omega
  have h4 : 6984 + (n - 4) * (1188 + (n - 4) * 81) ≥ 0 := by
    have : (n - 4) * (1188 + (n - 4) * 81) ≥ 0 := Int.mul_nonneg hy h5
    omega
  have h3 : 20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81)) ≥ 0 := by
    have : (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81)) ≥ 0 := Int.mul_nonneg hy h4
    omega
  have h2 : 31116 + (n - 4) * (20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81))) ≥ 0 := by
    have : (n - 4) * (20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81))) ≥ 0 := Int.mul_nonneg hy h3
    omega
  have h1 : 20208 + (n - 4) * (31116 + (n - 4) * (20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81)))) ≥ 0 := by
    have : (n - 4) * (31116 + (n - 4) * (20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81)))) ≥ 0 := Int.mul_nonneg hy h2
    omega
  have h0 : (n - 4) * (20208 + (n - 4) * (31116 + (n - 4) * (20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81))))) ≥ 0 :=
    Int.mul_nonneg hy h1
  omega
