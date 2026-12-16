-- Prove2me | Theorems.hex_28.hex_70.Thm_GlobalTheory_PolFan_rcone_bal
-- name    : GlobalTheory.PolFan.rcone_bal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:12:06.073727+00:00
-- url     : https://prove2.me/theorems/28708c76-a55e-5ce5-95b0-f680c5c2ac85
-- title:
--   Pol Fan: rcone bal
-- statement:
--   The Pol Fan construction uses the rcone bal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L96-L99

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
variable {X : Type} [AddCommGroup X] {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}

theorem GlobalTheory.PolFan.rcone_bal {O : Type} [CommRing O] {bar : O → O} [Module O X] (hb : ∀ i, γ i ∈ balForms bar X)
    {G : X →ₗ[ℤ] X →ₗ[ℤ] ℝ} (hG : G ∈ rcone γ) (a : O) (y z : X) : G (a • y) z = G y (bar a • z) := by sorry
