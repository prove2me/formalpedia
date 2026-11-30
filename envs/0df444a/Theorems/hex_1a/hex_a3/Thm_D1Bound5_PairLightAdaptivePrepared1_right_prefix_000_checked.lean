-- Prove2me | Theorems.hex_1a.hex_a3.Thm_D1Bound5_PairLightAdaptivePrepared1_right_prefix_000_checked
-- name    : D1Bound5.PairLightAdaptivePrepared1.right_prefix_000_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:38:44.748632+00:00
-- url     : https://prove2.me/theorems/1aa39fcb-b5d0-476b-9513-07e8358dbb55
-- title:
--   Selected-floor prefix certificate for prepared pair 1, right list
-- statement:
--   For prepared pair 1, right list, the selected-floor certificate succeeds for at most `138` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared1.sieve`. Heads 0 through 137; every head retains its entire tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight1_000.lean, lines 14-50, SHA-256 e07471ae2dea817bd73d0685703e39ccc211fc351f792ec9c674cccc9a5cf889. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_7d.hex_d3.Def_D1Bound5_SmallPairLightAdaptiveData1_Definitions
import Definitions.hex_93.hex_ac.Def_D1Bound5_SmallPairLightData1Left_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared1
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared1.right_prefix_000_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared1.sieve 138
      rightCached000 rightRows000 = true := by sorry

end D1Bound5.PairLightAdaptivePrepared1
end
