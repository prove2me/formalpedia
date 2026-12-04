-- Prove2me | Theorems.hex_0b.hex_32.Thm_GlobalTheory_AdeleCharProd_addChar_sum
-- name    : GlobalTheory.AdeleCharProd.addChar_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:24:30.003576+00:00
-- url     : https://prove2.me/theorems/0b32c1b4-429b-5be1-afde-77dcaa4a053b
-- title:
--   Adele Char Prod: add Char sum
-- statement:
--   The Adele Char Prod construction uses the add Char sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L161-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L161-L166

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

theorem GlobalTheory.AdeleCharProd.addChar_sum {ι : Type} (ψ : AddChar (AF F) ℂ) (S : Finset ι) (f : ι → AF F) :
    ψ (∑ v ∈ S, f v) = ∏ v ∈ S, ψ (f v) := by sorry
