-- Prove2me | Theorems.hex_41.hex_9f.Thm_GlobalTheory_AdeleCharProd_psi_ofInt_single
-- name    : GlobalTheory.AdeleCharProd.psi_ofInt_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:24:11.838822+00:00
-- url     : https://prove2.me/theorems/419f1f26-133d-509a-8a15-552ad916c0bf
-- title:
--   Adele Char Prod: psi of Int single
-- statement:
--   The Adele Char Prod construction uses the psi of Int single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L53-L63

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.AdeleCharProd
variable {F : Type} [Field F] [NumberField F]
open Classical

theorem GlobalTheory.AdeleCharProd.psi_ofInt_single (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F))
    (t : HeightOneSpectrum.adicCompletionIntegers F v) (h : PsiUnr ψ v ∨ t = 0) :
    ψ (LinearMap.inr F (Ainf F) (Af F) (ofInt (Pi.single v t))) = 1 := by sorry
