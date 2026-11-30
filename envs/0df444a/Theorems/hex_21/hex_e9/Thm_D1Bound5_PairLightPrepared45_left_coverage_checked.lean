-- Prove2me | Theorems.hex_21.hex_e9.Thm_D1Bound5_PairLightPrepared45_left_coverage_checked
-- name    : D1Bound5.PairLightPrepared45.left_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:44:52.565213+00:00
-- url     : https://prove2.me/theorems/21e94c1b-818f-4655-90e8-33474a24ca96
-- title:
--   Pair Light Prepared45 — left coverage checked
-- statement:
--   Auxiliary result `PairLightPrepared45.left_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightLeft45.lean, lines 11-13, SHA-256 47e2e790515197caaccee85d3feeb74bcb1b526f3ce117c71ccdb0f659913262. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8d.hex_86.Def_D1Bound5_SmallPairLightData45_Definitions_001
import Definitions.hex_90.hex_99.Def_D1Bound5_SmallPairLightData45_Definitions_002

section
namespace D1Bound5.PairLightPrepared45
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightPrepared45.left_coverage_checked :
    decide (leftCached.map Prod.fst = leftVertices) = true := by sorry







end D1Bound5.PairLightPrepared45
end
