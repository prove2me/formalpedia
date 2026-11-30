-- Prove2me | Theorems.hex_19.hex_77.Thm_D1Bound5_PairLightAdaptivePrepared36_right_prefix_002_checked
-- name    : D1Bound5.PairLightAdaptivePrepared36.right_prefix_002_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:49:30.370205+00:00
-- url     : https://prove2.me/theorems/1977d71c-903e-40f7-a01c-caa6c8fd258f
-- title:
--   Selected-floor prefix certificate for prepared pair 36, right list
-- statement:
--   For prepared pair 36, right list, the selected-floor certificate succeeds for at most `120` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 2, and the sieve is `PairLightPrepared36.sieve`.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight36_002.lean, lines 18-77, SHA-256 d5a03921a8192e6eee5b7440a8dc9e0f588942db3cc686e408e85e697431da64. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_25.hex_7e.Def_D1Bound5_SmallPairLightAdaptiveData36_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightAdaptivePrepared36.right_prefix_002_checked :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 120
      rightCached002 rightRows002 = true := by sorry

end D1Bound5.PairLightAdaptivePrepared36
end
