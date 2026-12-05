-- Prove2me | Theorems.hex_21.hex_2a.Thm_GlobalTheory_AdeleCharProd_psi_ofInt
-- name    : GlobalTheory.AdeleCharProd.psi_ofInt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:24:18.261378+00:00
-- url     : https://prove2.me/theorems/212aa5cb-a6a7-56d5-bb5c-d6f029216b64
-- title:
--   Adele Char Prod: psi of Int
-- statement:
--   The Adele Char Prod construction uses the psi of Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L67-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L67-L103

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

theorem GlobalTheory.AdeleCharProd.psi_ofInt (ψ : AddChar (AF F) ℂ) (hc : Continuous ψ)
    (q : ∀ v : HeightOneSpectrum (𝓞 F), HeightOneSpectrum.adicCompletionIntegers F v)
    (hq : ∀ v, PsiUnr ψ v ∨ q v = 0) :
    ψ (LinearMap.inr F (Ainf F) (Af F) (ofInt q)) = 1 := by sorry
