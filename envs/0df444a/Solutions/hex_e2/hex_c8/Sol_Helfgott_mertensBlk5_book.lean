-- Prove2me | solution 1 for Helfgott.mertensBlk5_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:21:03.53418+00:00
-- url     : https://prove2.me/submissions/5d127da2-a661-4f9a-a5fc-41d27c7e4099

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_e1.hex_1f.Def_ZRS31_N
import Definitions.hex_81.hex_ce.Def_ZRS33_N
import Definitions.hex_0f.hex_40.Def_ZRS35_N
import Definitions.hex_82.hex_fd.Def_ZRS37_N

theorem solution : MoebiusCert.SegGood 402915328 100663296 (-822) (-478) := by
  have h0 := MoebiusCert.Agg.large_16
  have h1 := MoebiusCert.SegGood.trans_eq (T := 50331648) h0 (MoebiusCert.Agg.large_17) (by norm_num) (by norm_num)
  have h2 := MoebiusCert.SegGood.trans_eq (T := 75497472) h1 (MoebiusCert.Agg.large_18) (by norm_num) (by norm_num)
  have h3 := MoebiusCert.SegGood.trans_eq (T := 100663296) h2 (MoebiusCert.Agg.large_19) (by norm_num) (by norm_num)
  exact h3
