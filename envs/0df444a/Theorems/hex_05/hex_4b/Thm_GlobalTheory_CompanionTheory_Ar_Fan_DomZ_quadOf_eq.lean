-- Prove2me | Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Fan_DomZ_quadOf_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.DomZ.quadOf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:22:43.881487+00:00
-- url     : https://prove2.me/theorems/054bbaed-3ca2-5699-b675-6025a1915836
-- title:
--   Dom Z: quad Of eq
-- statement:
--   The Dom Z construction uses the quad Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IntegerLatticeDominates.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IntegerLatticeDominates.lean#L16-L20

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_32.hex_16.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_RatFormPosOfIntPos
import Definitions.hex_b4.hex_5e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IntegerLatticeDominates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.DomZ
open Matrix

theorem GlobalTheory.CompanionTheory.Ar.Fan.DomZ.quadOf_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadOf A x = star x ⬝ᵥ (A *ᵥ x) := by sorry
