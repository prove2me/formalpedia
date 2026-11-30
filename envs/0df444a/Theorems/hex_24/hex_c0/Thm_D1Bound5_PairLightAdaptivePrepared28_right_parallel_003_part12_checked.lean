-- Prove2me | Theorems.hex_24.hex_c0.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_003_part12_checked
-- name    : D1Bound5.PairLightAdaptivePrepared28.right_parallel_003_part12_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:09:43.784672+00:00
-- url     : https://prove2.me/theorems/24c0663e-95a0-4f2f-bdb6-894046111ecb
-- title:
--   Selected-floor prefix certificate for prepared pair 28, right list, part 12
-- statement:
--   For prepared pair 28, right list, part 12, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared28.sieve`. Original heads 479 through 490, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight28_003Part12.lean, lines 10-14, SHA-256 78e9431b885da8ac3c41717358edf2313b9da88f22ef0b243b21393f5c401630. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ca.hex_5c.Def_D1Bound5_SmallPairLightData28RightCached_Definitions
import Definitions.hex_b6.hex_d1.Def_D1Bound5_SmallPairLightData28RightRows_Definitions
import Definitions.hex_24.hex_69.Def_D1Bound5_SmallPairLightData28Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared28.right_parallel_003_part12_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 12
      (PairLightPrepared28.rightCached.drop 479) (PairLightPrepared28.rightRows.drop 479) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared28
end
