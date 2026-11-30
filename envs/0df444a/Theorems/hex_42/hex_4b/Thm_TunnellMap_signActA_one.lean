-- Prove2me | Theorems.hex_42.hex_4b.Thm_TunnellMap_signActA_one
-- name    : TunnellMap.signActA_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:03:04.290937+00:00
-- url     : https://prove2.me/theorems/424b05b3-3b37-54ad-93ad-f791a0871cfb
-- title:
--   Tunnell Map: sign Act A one
-- statement:
--   The Tunnell Map construction uses the sign Act A one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L175-L177
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L175-L177

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
variable {n : ℤ}

theorem TunnellMap.signActA_one {n : ℤ} (hnpos : 0 < n) (y : AResidual n) :
    signActA hnpos 1 y = y := by sorry
