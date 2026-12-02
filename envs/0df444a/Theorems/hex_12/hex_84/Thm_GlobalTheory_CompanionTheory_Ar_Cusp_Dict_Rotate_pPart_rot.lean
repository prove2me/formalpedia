-- Prove2me | Theorems.hex_12.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Rotate_pPart_rot
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate.pPart_rot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T17:29:53.920789+00:00
-- url     : https://prove2.me/theorems/1284f4a5-ffac-5786-a970-bce3d7d0a9a4
-- title:
--   Rotate: p Part rot
-- statement:
--   The Rotate construction uses the p Part rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsTranslatedRiemannLattice.lean#L249-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsTranslatedRiemannLattice.lean#L249-L253

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_b0.hex_b7.Def_GroundTheory_HeightsAndTheta_Theta_CMDatum
import Definitions.hex_4d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTranslatedRiemannLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable {F : UnivFam E Ψ j j' n g Λ} (C : LatEmb F)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate.pPart_rot {R R' : RiemLat E g Λ} {ai : Ψ → Matrix (Fin (j + j')) (Fin (j + j')) ℂ}
    (h : ∀ x, R'.P x = C.perExt R (rotL ai (C.vec x))) (τ : Ψ) (y : Fin (j + j') → ℂ) :
    C.pPart R' τ y = C.pPart R τ (ai τ *ᵥ y) := by sorry
