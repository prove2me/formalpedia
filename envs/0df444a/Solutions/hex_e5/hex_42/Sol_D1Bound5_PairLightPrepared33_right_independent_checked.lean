-- Prove2me | solution 1 for D1Bound5.PairLightPrepared33.right_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:47:51.641323+00:00
-- url     : https://prove2.me/submissions/2ba393f5-031e-40fe-9ca0-a34a287ced20

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d8.hex_85.Def_D1Bound5_SmallPairLightAdaptiveData33_Definitions
import Definitions.hex_3f.hex_c7.Def_D1Bound5_SmallPairLightData33_Definitions_001
import Definitions.hex_82.hex_15.Def_D1Bound5_SmallPairLightData33_Definitions_005
import Definitions.hex_2a.hex_fa.Def_D1Bound5_SmallPairLightData33_Definitions_006
import Theorems.hex_a9.hex_a5.Thm_D1Bound5_PairLightAdaptivePrepared33_right_prefix_000_checked
import Theorems.hex_09.hex_8d.Thm_D1Bound5_PairLightAdaptivePrepared33_right_prefix_001_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared33
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 1 2 sieve rightCached rightRows = true := by
  have h002 : pairLightSelectedFloorIndependentBool 1 2 sieve
      PairLightAdaptivePrepared33.rightCached002 PairLightAdaptivePrepared33.rightRows002 = true := by
    rfl
  have h001 : pairLightSelectedFloorIndependentBool 1 2 sieve
      PairLightAdaptivePrepared33.rightCached001 PairLightAdaptivePrepared33.rightRows001 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 2 sieve 220
      PairLightAdaptivePrepared33.rightCached001 PairLightAdaptivePrepared33.rightRows001
      PairLightAdaptivePrepared33.right_prefix_001_checked h002
  have h000 : pairLightSelectedFloorIndependentBool 1 2 sieve
      PairLightAdaptivePrepared33.rightCached000 PairLightAdaptivePrepared33.rightRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 2 sieve 138
      PairLightAdaptivePrepared33.rightCached000 PairLightAdaptivePrepared33.rightRows000
      PairLightAdaptivePrepared33.right_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared33
end
