-- Prove2me | Theorems.hex_2e.hex_68.Thm_GlobalTheory_T_exists_smooth_subordinate_fan
-- name    : GlobalTheory.T.exists_smooth_subordinate_fan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:43:54.429257+00:00
-- url     : https://prove2.me/theorems/2e686657-2100-5d64-b598-c7115d677472
-- title:
--   T: exists smooth subordinate fan
-- statement:
--   The T construction uses the exists smooth subordinate fan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsSmoothSubordinateFanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsSmoothSubordinateFanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSmoothRefinementPolyFan
import Definitions.hex_36.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SimpLabMinValOne
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_fb.hex_f8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsSmoothSubordinateFan
import Definitions.hex_51.hex_c5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsSmoothSubordinateFanStatement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan

theorem GlobalTheory.T.exists_smooth_subordinate_fan : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (φ lab : InvFun O), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q φ → IsTwG w0 φ → IsTwG w0 lab → SimpLab bar q φ lab → ∃ φ' : InvFun O, IsPolFan bar q φ' ∧ NoSelfInt bar q φ' ∧ IsTwG w0 φ' ∧ Subordinate bar q φ' φ := by sorry
