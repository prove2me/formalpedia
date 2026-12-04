-- Prove2me | Theorems.hex_09.hex_49.Thm_GlobalTheory_BijPointsIso_isIso_of_bijective_points
-- name    : GlobalTheory.BijPointsIso.isIso_of_bijective_points
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:00:13.744588+00:00
-- url     : https://prove2.me/theorems/09498bc9-f1e5-5e0a-90bd-288fb977795a
-- title:
--   Bij Points Iso: is Iso of bijective points
-- statement:
--   The Bij Points Iso construction uses the is Iso of bijective points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIsoOfBijectiveGeomPointsSmoothProjCharZero.lean#L90-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIsoOfBijectiveGeomPointsSmoothProjCharZero.lean#L90-L103

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfBijectiveGeomPointsSmoothProjCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjVar
open GlobalTheory GlobalTheory.BijPointsIso

theorem GlobalTheory.BijPointsIso.isIso_of_bijective_points : ∀ (F : Type) [Field F] [CharZero F] (Y₁ Y₂ : Var F)
    (h : Y₁.X ⟶ Y₂.X), h ≫ Y₂.str = Y₁.str →
      (∀ (K : Type) [Field K] [IsAlgClosed K], Function.Bijective (fun p : Sp K ⟶ Y₁.X => p ≫ h)) →
        IsIso h := by sorry
