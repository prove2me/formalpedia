-- Prove2me | Theorems.hex_35.hex_5b.Thm_GlobalTheory_Survey_SobolevContinuityLowGeneration_sobCont_smul
-- name    : GlobalTheory.Survey.SobolevContinuityLowGeneration.sobCont_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:55:52.227675+00:00
-- url     : https://prove2.me/theorems/355bd66b-5731-53a1-bda8-f190e8c6f9d6
-- title:
--   Sobolev Continuity Low Generation: sob Cont smul
-- statement:
--   The Sobolev Continuity Low Generation construction uses the sob Cont smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SobolevContinuityLowGeneration.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SobolevContinuityLowGeneration.lean#L18-L24

import Mathlib
import Definitions.hex_47.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityAt
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.SobolevContinuityLowGeneration
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Survey.SobolevContinuityLowGeneration.sobCont_smul {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Lie : Set (Matrix (Fin n) (Fin n) ℂ)} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ℓ : H →ₗ[ℂ] ℂ} (c : ℂ)
    (h : Sobolev₂ Lie σ ℓ) : Sobolev₂ Lie σ (c • ℓ) := by sorry
