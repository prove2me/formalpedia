-- Prove2me | solution 1 for Helfgott.mertensBlk2_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:54.350082+00:00
-- url     : https://prove2.me/submissions/e60eb563-365e-4581-8669-997ff2d5ebbd

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_f6.hex_2e.Def_RS08
import Definitions.hex_f8.hex_b4.Def_RS10
import Definitions.hex_97.hex_62.Def_RS12
import Definitions.hex_3e.hex_23.Def_RS14

theorem solution : MoebiusCert.SegGood 100925440 100663296 (2048) (-188) := by
  have h0 := MoebiusCert.Agg.large_04
  have h1 := MoebiusCert.SegGood.trans_eq (T := 50331648) h0 (MoebiusCert.Agg.large_05) (by norm_num) (by norm_num)
  have h2 := MoebiusCert.SegGood.trans_eq (T := 75497472) h1 (MoebiusCert.Agg.large_06) (by norm_num) (by norm_num)
  have h3 := MoebiusCert.SegGood.trans_eq (T := 100663296) h2 (MoebiusCert.Agg.large_07) (by norm_num) (by norm_num)
  exact h3
