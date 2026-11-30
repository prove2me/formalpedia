-- Prove2me | Theorems.hex_2f.hex_1a.Thm_D1Bound5_PairLightAdaptivePrepared11_right_coverage_checked
-- name    : D1Bound5.PairLightAdaptivePrepared11.right_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:24:07.210126+00:00
-- url     : https://prove2.me/theorems/2f1a5d70-8ab9-45cf-b06d-198a129cba8b
-- title:
--   Pair Light Adaptive Prepared11 — right coverage checked
-- statement:
--   Auxiliary result `PairLightAdaptivePrepared11.right_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAdaptiveValidation11.lean, lines 16-18, SHA-256 8a6f9acc4561a31457b2ac5842534035619e3e9f980e0d4088fdc08ffdb61997. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_9b.hex_c8.Def_D1Bound5_SmallPairLightData11Right_Definitions_001
import Definitions.hex_2e.hex_41.Def_D1Bound5_SmallPairLightData11Right_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared11
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.D1Bound5.PairLightAdaptivePrepared11.right_coverage_checked :
    decide (PairLightPrepared11.rightCached.map Prod.fst = PairLightPrepared11.rightVertices) = true := by sorry




end D1Bound5.PairLightAdaptivePrepared11
end
