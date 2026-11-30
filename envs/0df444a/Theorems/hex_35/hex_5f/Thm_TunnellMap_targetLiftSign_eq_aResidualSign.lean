-- Prove2me | Theorems.hex_35.hex_5f.Thm_TunnellMap_targetLiftSign_eq_aResidualSign
-- name    : TunnellMap.targetLiftSign_eq_aResidualSign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T16:02:08.920573+00:00
-- url     : https://prove2.me/theorems/355fb15e-bd02-5bb8-9945-83669a0ff9b7
-- title:
--   Tunnell Map: target Lift Sign eq a Residual Sign
-- statement:
--   The Tunnell Map construction uses the target Lift Sign eq a Residual Sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L303-L316
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L303-L316

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
variable {n : ℤ}

theorem TunnellMap.targetLiftSign_eq_aResidualSign {n : ℤ} (hnpos : 0 < n)
    (y : AResidual n) :
    targetLiftSign (residualTargetLift y) = aResidualSign hnpos y := by sorry
