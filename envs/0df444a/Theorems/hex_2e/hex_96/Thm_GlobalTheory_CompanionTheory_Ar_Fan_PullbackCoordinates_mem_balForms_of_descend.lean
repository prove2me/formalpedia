-- Prove2me | Theorems.hex_2e.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Fan_PullbackCoordinates_mem_balForms_of_descend
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.PullbackCoordinates.mem_balForms_of_descend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:13:01.06848+00:00
-- url     : https://prove2.me/theorems/2e968ffc-c405-5e13-bf58-819291b3424a
-- title:
--   Pullback Coordinates: mem bal Forms of descend
-- statement:
--   The Pullback Coordinates construction uses the mem bal Forms of descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsPullbackCoordinateOfPos.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsPullbackCoordinateOfPos.lean#L14-L25

import Mathlib
import Definitions.hex_eb.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellRayInConeOfMarkedFormPieces
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullAddInjective
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_c4.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_EvalPullbackSemilinearSurjectiveStatement
import Definitions.hex_1b.hex_5c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsPullbackCoordinateOfPos
import Theorems.hex_d8.hex_d4.Thm_GlobalTheory_PolFan_OrbMark_mem_balForms_of_descend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.PullbackCoordinates

theorem GlobalTheory.CompanionTheory.Ar.Fan.PullbackCoordinates.mem_balForms_of_descend {O : Type} [CommRing O] {bar : O → O} (hb : CMOrd O bar) {X Y : Type} [AddCommGroup X]
    [Module O X] [AddCommGroup Y] [Module O Y] (τ : O ≃+* O) {f : X →+ Y} (hf : Function.Surjective f)
    (hsm : ∀ (a : O) (x : X), f (a • x) = τ a • f x) {δ : LinearMap.BilinForm ℤ X} (hδ : δ ∈ balForms bar X)
    {ε : LinearMap.BilinForm ℤ Y} (hε : ∀ x y, ε (f x) (f y) = δ x y) : ε ∈ balForms bar Y := by sorry
