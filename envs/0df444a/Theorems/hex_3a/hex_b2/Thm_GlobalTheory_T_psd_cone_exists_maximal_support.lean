-- Prove2me | Theorems.hex_3a.hex_b2.Thm_GlobalTheory_T_psd_cone_exists_maximal_support
-- name    : GlobalTheory.T.psd_cone_exists_maximal_support
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:07:03.497679+00:00
-- url     : https://prove2.me/theorems/3ab2b7ed-57d3-5af5-b086-9a5a4b1cb0b1
-- title:
--   T: psd cone exists maximal support
-- statement:
--   The T construction uses the psd cone exists maximal support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeExistsMaximalSupportStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeExistsMaximalSupportStatement.lean#L6-L7

import Mathlib
import Definitions.hex_55.hex_dc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeExistsMaximalSupport
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_2f.hex_82.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeExistsMaximalSupportStatement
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

theorem GlobalTheory.T.psd_cone_exists_maximal_support : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (K : Set (X →ₗ[ℤ] X →ₗ[ℤ] ℝ)), K.Nonempty → K ⊆ psdCone bar X → (∀ B ∈ K, ∀ B' ∈ K, B + B' ∈ K) → ∃ B₁ ∈ K, ∀ B ∈ K, ∀ y, B₁ y y = 0 → B y y = 0 := by sorry
