-- Prove2me | solution 1 for D1Bound5.PairLightPrepared48.right_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:56:16.790625+00:00
-- url     : https://prove2.me/submissions/1789b51b-88e6-4ce7-beb4-b7d41efcb369

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_56.hex_d9.Def_D1Bound5_SmallPairLightAdaptiveData48_Definitions
import Definitions.hex_2f.hex_09.Def_D1Bound5_SmallPairLightData48Left_Definitions_001
import Definitions.hex_8e.hex_f6.Def_D1Bound5_SmallPairLightData48Right_Definitions_002
import Definitions.hex_8e.hex_24.Def_D1Bound5_SmallPairLightData48Right_Definitions_003
import Theorems.hex_9c.hex_ec.Thm_D1Bound5_PairLightAdaptivePrepared48_right_prefix_000_checked
import Theorems.hex_21.hex_73.Thm_D1Bound5_PairLightAdaptivePrepared48_right_prefix_001_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared48
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 1 8 sieve rightCached rightRows = true := by
  have h002 : pairLightSelectedFloorIndependentBool 1 8 sieve
      PairLightAdaptivePrepared48.rightCached002 PairLightAdaptivePrepared48.rightRows002 = true := by
    rfl
  have h001 : pairLightSelectedFloorIndependentBool 1 8 sieve
      PairLightAdaptivePrepared48.rightCached001 PairLightAdaptivePrepared48.rightRows001 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 8 sieve 220
      PairLightAdaptivePrepared48.rightCached001 PairLightAdaptivePrepared48.rightRows001
      PairLightAdaptivePrepared48.right_prefix_001_checked h002
  have h000 : pairLightSelectedFloorIndependentBool 1 8 sieve
      PairLightAdaptivePrepared48.rightCached000 PairLightAdaptivePrepared48.rightRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 8 sieve 138
      PairLightAdaptivePrepared48.rightCached000 PairLightAdaptivePrepared48.rightRows000
      PairLightAdaptivePrepared48.right_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared48
end
