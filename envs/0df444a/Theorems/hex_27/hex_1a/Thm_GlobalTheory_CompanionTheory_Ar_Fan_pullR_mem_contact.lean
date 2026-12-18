-- Prove2me | Theorems.hex_27.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Fan_pullR_mem_contact
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.pullR_mem_contact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:31.27818+00:00
-- url     : https://prove2.me/theorems/271a8b41-7b57-5070-a31a-93c85c8e5e0f
-- title:
--   Fan: pull R mem contact
-- statement:
--   The Fan construction uses the pull R mem contact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ContactSetSpannedOfCover.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ContactSetSpannedOfCover.lean#L33-L35

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_76.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ContactSetSpansOfPosDefStatement
import Definitions.hex_a4.hex_06.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeAddMemStatement
import Definitions.hex_21.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeDescendsAlongSurjectionStatement
import Definitions.hex_2f.hex_82.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeExistsMaximalSupportStatement
import Definitions.hex_8c.hex_5e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ContactSetSpannedOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
variable {O : Type} [CommRing O] {bar : O → O} {X X₁ : Type} [AddCommGroup X] [Module O X] [AddCommGroup X₁] [Module O X₁]

theorem GlobalTheory.CompanionTheory.Ar.Fan.pullR_mem_contact {r : X →ₗ[O] X₁} (hr : Function.Surjective r) {B : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] ℝ} {ι : Type} {a : ι → X}
    (h : B ∈ contact bar fun i => r (a i)) : pullR r B ∈ contact bar a := by sorry
