-- Prove2me | Theorems.hex_20.hex_1b.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_003_part02_checked
-- name    : D1Bound5.PairLightAdaptivePrepared36.right_parallel_003_part02_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:28:49.994079+00:00
-- url     : https://prove2.me/theorems/201b495c-83ea-4699-a574-2b0b300a1a0f
-- title:
--   Selected-floor prefix certificate for prepared pair 36, right list, part 2
-- statement:
--   For prepared pair 36, right list, part 2, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 2, and the sieve is `PairLightPrepared36.sieve`. Original heads 311 through 322, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight36_003Part02.lean, lines 10-14, SHA-256 ea6a8505ee70d4bb1bcaea8145b848181eb45a8fff08bea859862ee2ef73e272. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c0.hex_16.Def_D1Bound5_SmallPairLightData36RightCached_Definitions
import Definitions.hex_13.hex_c7.Def_D1Bound5_SmallPairLightData36RightRows_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared36.right_parallel_003_part02_checked :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 12
      (PairLightPrepared36.rightCached.drop 311) (PairLightPrepared36.rightRows.drop 311) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared36
end
