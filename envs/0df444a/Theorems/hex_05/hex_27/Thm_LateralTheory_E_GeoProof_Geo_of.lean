-- Prove2me | Theorems.hex_05.hex_27.Thm_LateralTheory_E_GeoProof_Geo_of
-- name    : LateralTheory.E.GeoProof.Geo_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:04:26.614227+00:00
-- url     : https://prove2.me/theorems/0527982f-fc64-5172-bec1-1565af76081d
-- title:
--   Geo Proof: Geo of
-- statement:
--   The Geo Proof construction uses the Geo of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GeoProof.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GeoProof.lean#L23-L27

import Definitions.hex_c3.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_BridgeYfiPf
import Definitions.hex_7a.hex_1e.Def_Development_EtaleCohomology_EtaleSheaves_GeoProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.GeoProof
open LateralTheory.E.E4 LateralTheory.E.Bridge_yfiPf

theorem LateralTheory.E.GeoProof.Geo_of (hA : AffGeo) (hS : Shrink) : Geo := by sorry
