-- Prove2me | Theorems.hex_32.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Fan_FanResolution_resolution
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.FanResolution.resolution
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:39:50.630527+00:00
-- url     : https://prove2.me/theorems/3245d0b7-102b-5d70-97b2-e212f5bc2749
-- title:
--   Fan Resolution: resolution
-- statement:
--   The Fan Resolution construction uses the resolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsSmoothSubordinateFan.lean#L15-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsSmoothSubordinateFan.lean#L15-L46

import Mathlib
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSmoothRefinementPolyFan
import Definitions.hex_36.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SimpLabMinValOne
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_10.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MaxMultiplicityLtTopStatement
import Definitions.hex_7e.hex_60.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsFanLowerMaxMultiplicityStatement
import Definitions.hex_c0.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_SmoothOfMaxMultiplicityLeOneStatement
import Definitions.hex_fb.hex_f8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsSmoothSubordinateFan
import Theorems.hex_3d.hex_b2.Thm_GlobalTheory_PolFan_resolution
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.FanResolution

theorem GlobalTheory.CompanionTheory.Ar.Fan.FanResolution.resolution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (φ lab : InvFun O), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q φ → IsTwG w0 φ → IsTwG w0 lab → SimpLab bar q φ lab → ∃ φ' : InvFun O, IsPolFan bar q φ' ∧ NoSelfInt bar q φ' ∧ IsTwG w0 φ' ∧ Subordinate bar q φ' φ := by sorry
