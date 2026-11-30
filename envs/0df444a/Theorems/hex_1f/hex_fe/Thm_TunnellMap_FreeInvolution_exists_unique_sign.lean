-- Prove2me | Theorems.hex_1f.hex_fe.Thm_TunnellMap_FreeInvolution_exists_unique_sign
-- name    : TunnellMap.FreeInvolution.exists_unique_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:06:54.492543+00:00
-- url     : https://prove2.me/theorems/1ffe9603-e8a8-524e-8a26-842bb97b2c1a
-- title:
--   Free Involution: exists unique sign
-- statement:
--   **Unique signed decomposition.**  Every point of a free involution is the
--   canonical representative of its orbit, multiplied by a unique sign.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L105-L116
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L105-L116

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
open TunnellMap.FreeInvolution
variable {X : Type*} (I : FreeInvolution X)
variable {K : Type*} [LinearOrder K]

theorem TunnellMap.FreeInvolution.exists_unique_sign (key : X → K) (hkey : Function.Injective key)
    (x : X) :
    ∃! σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      I.signAct σ (I.canonicalRepresentative key hkey (I.orbit x)) = x := by sorry
