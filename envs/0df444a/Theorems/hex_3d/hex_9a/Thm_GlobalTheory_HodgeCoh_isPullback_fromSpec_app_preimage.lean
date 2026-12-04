-- Prove2me | Theorems.hex_3d.hex_9a.Thm_GlobalTheory_HodgeCoh_isPullback_fromSpec_app_preimage
-- name    : GlobalTheory.HodgeCoh.isPullback_fromSpec_app_preimage
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:37:59.356687+00:00
-- url     : https://prove2.me/theorems/3d9ae2e3-15ec-5288-b23f-caa6bec01688
-- title:
--   Hodge Coh: is Pullback from Spec app preimage
-- statement:
--   The Hodge Coh construction uses the is Pullback from Spec app preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsPullbackFromSpecAppPreimage.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsPullbackFromSpecAppPreimage.lean#L11-L16

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_17.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPullbackFromSpecAppPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh
set_option autoImplicit false
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR

theorem GlobalTheory.HodgeCoh.isPullback_fromSpec_app_preimage {X Y : Scheme.{0}} (π : X ⟶ Y) {W : Y.Opens}
    (hW : IsAffineOpen W) (hV : IsAffineOpen (π ⁻¹ᵁ W)) :
    IsPullback hV.fromSpec (Spec.map (π.app W)) π hW.fromSpec := by sorry
