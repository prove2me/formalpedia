-- Prove2me | Theorems.hex_47.hex_d4.Thm_D1Bound5_PairLightPrepared15_left_coverage_checked
-- name    : D1Bound5.PairLightPrepared15.left_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:10:41.213478+00:00
-- url     : https://prove2.me/theorems/47d48120-b90a-45c4-ac59-c2910c9175be
-- title:
--   Pair Light Prepared15 — left coverage checked
-- statement:
--   Auxiliary result `PairLightPrepared15.left_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightLeft15.lean, lines 11-13, SHA-256 d59ad69848e75c1a007b2095a2c035f283692bf2ec34be0fc9e92fa37693cfdd. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cb.hex_65.Def_D1Bound5_SmallPairLightData15LeftCached_Definitions
import Definitions.hex_1a.hex_b6.Def_D1Bound5_SmallPairLightData15LeftVertices_Definitions

section
namespace D1Bound5.PairLightPrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightPrepared15.left_coverage_checked :
    decide (leftCached.map Prod.fst = leftVertices) = true := by sorry







end D1Bound5.PairLightPrepared15
end
