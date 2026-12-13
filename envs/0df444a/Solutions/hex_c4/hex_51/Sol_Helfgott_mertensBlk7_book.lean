-- Prove2me | solution 1 for Helfgott.mertensBlk7_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:21:03.154343+00:00
-- url     : https://prove2.me/submissions/9dc22807-84ed-4ea1-810a-ec3ca67dad01

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_eb.hex_e6.Def_RS46
import Definitions.hex_b1.hex_d1.Def_RS48
import Definitions.hex_8f.hex_3f.Def_ZRS50_N
import Definitions.hex_81.hex_7d.Def_ZRS52_N

theorem solution : MoebiusCert.SegGood 604241920 100663296 (-3723) (-7034) := by
  have h0 := MoebiusCert.Agg.large_24
  have h1 := MoebiusCert.SegGood.trans_eq (T := 50331648) h0 (MoebiusCert.Agg.large_25) (by norm_num) (by norm_num)
  have h2 := MoebiusCert.SegGood.trans_eq (T := 75497472) h1 (MoebiusCert.Agg.large_26) (by norm_num) (by norm_num)
  have h3 := MoebiusCert.SegGood.trans_eq (T := 100663296) h2 (MoebiusCert.Agg.large_27) (by norm_num) (by norm_num)
  exact h3
