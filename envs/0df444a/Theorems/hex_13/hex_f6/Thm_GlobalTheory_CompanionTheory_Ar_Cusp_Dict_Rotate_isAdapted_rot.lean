-- Prove2me | Theorems.hex_13.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Rotate_isAdapted_rot
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate.isAdapted_rot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T17:29:54.017065+00:00
-- url     : https://prove2.me/theorems/13f63ed7-6426-575e-9e42-811214f88531
-- title:
--   Rotate: is Adapted rot
-- statement:
--   The Rotate construction uses the is Adapted rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsTranslatedRiemannLattice.lean#L271-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsTranslatedRiemannLattice.lean#L271-L290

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate.isAdapted_rot {R R' : RiemLat E g Λ} {a ai : Ψ → Matrix (Fin (j + j')) (Fin (j + j')) ℂ}
    (hone : ∀ τ, a τ * ai τ = 1) (ha : ∀ τ, (a τ)ᴴ * C.gr τ * a τ = C.gr τ)
    (h : ∀ x, R'.P x = C.perExt R (rotL ai (C.vec x))) {A : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ}
    (hA : C.IsAdapted R A) : C.IsAdapted R' fun τ => a τ * A τ := by sorry
