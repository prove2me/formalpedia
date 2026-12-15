-- Prove2me | solution 1 for ElliottHalberstam.level05001_iff_weight
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:29:03.154971+00:00
-- url     : https://prove2.me/submissions/fe625b36-6616-49c2-9ab9-707ed9ed9aeb

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005
import Theorems.hex_df.hex_86.Thm_ElliottHalberstam_ehLevel_iff_exceptionalWeight

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution :
    EHLevel (5001 / 10000) ↔ ExceptionalWeightBound referenceLevel (5001 / 10000) :=
  ehLevel_iff_exceptionalWeight (by norm_num [referenceLevel]) (by norm_num)
