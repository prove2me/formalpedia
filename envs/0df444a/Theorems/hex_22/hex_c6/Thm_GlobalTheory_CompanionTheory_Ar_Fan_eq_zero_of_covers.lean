-- Prove2me | Theorems.hex_22.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Fan_eq_zero_of_covers
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.eq_zero_of_covers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:20:27.89154+00:00
-- url     : https://prove2.me/theorems/22c61683-19ed-58dd-b298-903640c560c3
-- title:
--   Fan: eq zero of covers
-- statement:
--   The Fan construction uses the eq zero of covers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/VoronoiFunctionIntegralPositive.lean#L47-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/VoronoiFunctionIntegralPositive.lean#L47-L63

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_d8.hex_57.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VorFunValueLe
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_f5.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFunctionIntegralPositive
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

theorem GlobalTheory.CompanionTheory.Ar.Fan.eq_zero_of_covers {X : Type} [AddCommGroup X] (β : LinearMap.BilinForm ℤ X) (hs : ∀ y z, β y z = β z y)
    (hβ : ∀ y, 0 ≤ β y y) {ι : Type} {a : ι → X} (hc : Covers2 a) (h0 : ∀ i, β (a i) (a i) = 0) : β = 0 := by sorry
