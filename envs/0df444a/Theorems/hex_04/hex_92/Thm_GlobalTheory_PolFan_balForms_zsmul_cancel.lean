-- Prove2me | Theorems.hex_04.hex_92.Thm_GlobalTheory_PolFan_balForms_zsmul_cancel
-- name    : GlobalTheory.PolFan.balForms_zsmul_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:53:58.872848+00:00
-- url     : https://prove2.me/theorems/0492c797-c91a-5f64-bb73-011699a2222d
-- title:
--   Pol Fan: bal Forms zsmul cancel
-- statement:
--   The Pol Fan construction uses the bal Forms zsmul cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimitiveBalancedFormEqOfSameRay.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimitiveBalancedFormEqOfSameRay.lean#L7-L13

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_43.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveBalancedFormEqOfSameRay
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.balForms_zsmul_cancel {O : Type} [CommRing O] {bar : O → O} {X : Type} [AddCommGroup X] [Module O X]
    {g : ℤ} (hg : g ≠ 0) {a b : balForms bar X} (h : g • a = g • b) : a = b := by sorry
