-- Prove2me | Theorems.hex_15.hex_da.Thm_GlobalTheory_T_psd_cone_descends_along_surjection
-- name    : GlobalTheory.T.psd_cone_descends_along_surjection
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:08:27.889606+00:00
-- url     : https://prove2.me/theorems/15daa3be-d535-53b6-8d9b-1d703dcbfc35
-- title:
--   T: psd cone descends along surjection
-- statement:
--   The T construction uses the psd cone descends along surjection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeDescendsAlongSurjectionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeDescendsAlongSurjectionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_67.hex_f7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeDescendsAlongSurjection
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_21.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeDescendsAlongSurjectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.psd_cone_descends_along_surjection : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (X X₁ : Type) [AddCommGroup X] [Module O X] [AddCommGroup X₁] [Module O X₁] (r : X →ₗ[O] X₁) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ), Function.Surjective r → B ∈ psdCone bar X → (∀ y, r y = 0 → B y y = 0) → ∃ B₁ ∈ psdCone bar X₁, B = pullR r B₁ := by sorry
