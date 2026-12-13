-- Prove2me | solution 1 for Helfgott.mertensBlk9_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:21:07.43568+00:00
-- url     : https://prove2.me/submissions/ec2c2ce4-fec0-481f-9c7f-b0176484be84

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_ef.hex_eb.Def_ZRS62_N
import Definitions.hex_0f.hex_77.Def_ZRS64_N
import Definitions.hex_ee.hex_d4.Def_ZRS66_N
import Definitions.hex_a4.hex_70.Def_ZRS68_N

theorem solution : MoebiusCert.SegGood 805568512 100663296 (333) (9172) := by
  have h0 := MoebiusCert.Agg.large_32
  have h1 := MoebiusCert.SegGood.trans_eq (T := 50331648) h0 (MoebiusCert.Agg.large_33) (by norm_num) (by norm_num)
  have h2 := MoebiusCert.SegGood.trans_eq (T := 75497472) h1 (MoebiusCert.Agg.large_34) (by norm_num) (by norm_num)
  have h3 := MoebiusCert.SegGood.trans_eq (T := 100663296) h2 (MoebiusCert.Agg.large_35) (by norm_num) (by norm_num)
  exact h3
