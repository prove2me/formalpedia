-- Prove2me | solution 1 for Width3Beyond3Tenths.thm39_s5_exact_64x64_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:30:58.193815+00:00
-- url     : https://prove2.me/submissions/d7fe9924-698e-4f1e-920f-a8833871bcfe

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_f6.hex_31.Thm_Width3Beyond3Tenths_qtree_exact_partition

open Width3Beyond3Tenths

theorem solution (x y : Nat) (hx : x < 64) (hy : y < 64) :
    countCovering x y (qtreeLeaves s5Tree) = 1 :=
  qtree_exact_partition s5Tree 0 64 0 64 x y (by decide) (Nat.zero_le x) hx (Nat.zero_le y) hy
