-- Prove2me | Theorems.hex_3d.hex_08.Thm_GlobalTheory_AdeleCharProd_psiLoc_int
-- name    : GlobalTheory.AdeleCharProd.psiLoc_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:22:18.730865+00:00
-- url     : https://prove2.me/theorems/3d08714a-01cb-5aee-a547-27b1e40d68f8
-- title:
--   Adele Char Prod: psi Loc int
-- statement:
--   The Adele Char Prod construction uses the psi Loc int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L47-L50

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

theorem GlobalTheory.AdeleCharProd.psiLoc_int {ψ : AddChar (AF F) ℂ} {v : Pl F} (hv : PsiUnr ψ v) {t : Fv F v}
    (ht : t ∈ HeightOneSpectrum.adicCompletionIntegers F v) : psiLoc ψ v t = 1 := by sorry
