-- Prove2me | Theorems.hex_3a.hex_7b.Thm_GlobalTheory_TwInputs_EigModel_heckeVal_mul
-- name    : GlobalTheory.TwInputs.EigModel.heckeVal_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:43:10.840136+00:00
-- url     : https://prove2.me/theorems/3a7b9884-e344-5aa5-8f6c-7685f48bdb0b
-- title:
--   Eig Model: hecke Val mul
-- statement:
--   The Eig Model construction uses the hecke Val mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MeetsReferenceOfMeetsAll.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MeetsReferenceOfMeetsAll.lean#L15-L23

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.EigModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory.Triple (heckeVal satake muBase)
variable {D : D7}

theorem GlobalTheory.TwInputs.EigModel.heckeVal_mul (μ δ : HChar D.host.E) (π : D.naut.CG D.R.r) (k : ℕ) (P : PlE D.host) :
    heckeVal (μ * δ) π k P = (((δ.val P : ℂˣ) : ℂ)⁻¹) ^ k * heckeVal μ π k P := by sorry
