-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.linear2d_cls_hard
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:38:24.286604+00:00
-- url     : https://prove2.me/submissions/6cdbfe20-86c9-409c-8a19-68be35a08910

import Theorems.hex_19.hex_12.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_kkt2d_cls_hard
import Theorems.hex_84.hex_d2.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_kkt2d_to_linear2d
import Theorems.hex_62.hex_d4.Thm_NetworkEquilibriumCLS_LinearNash_clsHard_trans

open NetworkEquilibriumCLS.LinearNash

theorem solution : CLSHard FGHS25.linear2dSearch :=
  clsHard_trans FGHS22.kkt2d_cls_hard FGHS25.kkt2d_to_linear2d
