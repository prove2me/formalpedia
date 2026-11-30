-- Prove2me | Theorems.hex_41.hex_08.Thm_D1Bound5_PairLightPrepared39_right_coverage_checked
-- name    : D1Bound5.PairLightPrepared39.right_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:38:30.829058+00:00
-- url     : https://prove2.me/theorems/41084b9e-c5c5-49f3-9364-9a9909dfbbf2
-- title:
--   Pair Light Prepared39 — right coverage checked
-- statement:
--   Auxiliary result `PairLightPrepared39.right_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight39.lean, lines 11-13, SHA-256 3e984b4c3dd027164e52adbf0de13944d176294935d80e01a500d746340b3ba1. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0c.hex_c3.Def_D1Bound5_SmallPairLightData39RightCached_Definitions
import Definitions.hex_ba.hex_4f.Def_D1Bound5_SmallPairLightData39RightVertices_Definitions

section
namespace D1Bound5.PairLightPrepared39
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightPrepared39.right_coverage_checked :
    decide (rightCached.map Prod.fst = rightVertices) = true := by sorry







end D1Bound5.PairLightPrepared39
end
