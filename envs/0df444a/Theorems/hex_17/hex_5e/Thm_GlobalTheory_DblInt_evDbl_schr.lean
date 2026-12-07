-- Prove2me | Theorems.hex_17.hex_5e.Thm_GlobalTheory_DblInt_evDbl_schr
-- name    : GlobalTheory.DblInt.evDbl_schr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:06:28.961293+00:00
-- url     : https://prove2.me/theorems/175e82a1-4b63-5d41-9512-22171b32b494
-- title:
--   Dbl Int: ev Dbl schr
-- statement:
--   The Dbl Int construction uses the ev Dbl schr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelEvaluationPreservesSchwartz.lean#L27-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelEvaluationPreservesSchwartz.lean#L27-L71

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_a4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblESymmToLinearMap
import Definitions.hex_12.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwine
import Definitions.hex_ac.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameConjMap
import Definitions.hex_bd.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRightStatement
import Definitions.hex_6f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartLeftStatement
import Definitions.hex_7c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapPartRightEquivariant
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartzStatement
import Definitions.hex_e4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationBijectiveSchwartzStatement
import Definitions.hex_30.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesAdmissibleStatement
import Definitions.hex_c6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorHaarNormProportionalStatement
import Definitions.hex_e6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEvaluationBijectiveSchwartzStatement
import Definitions.hex_18.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesSchwartz
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory GlobalTheory.DoublingEv
open scoped Matrix ENNReal
open GlobalTheory GlobalTheory.DblInt

theorem GlobalTheory.DblInt.evDbl_schr {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) (hψ : ∀ x, ‖ψ x‖ = 1)
    {κ κ₁ : Type} [Fintype κ] [Fintype κ₁] (T : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ₁ → AF F) → ℂ))
    (A₁ B₁ A₂ B₂ : κ → AF F) (a₁ b₁ a₂ b₂ : κ₁ → AF F)
    (h1 : ∀ Φ ∈ schA F κ, T (schr ψ (A₁, B₁) Φ) = schr ψ (a₁, b₁) (T Φ))
    (h2 : ∀ Φ ∈ schA F κ, T (schr ψ (A₂, B₂) Φ) = schr ψ (a₂, b₂) (T Φ))
    (h3 : ∀ φ ∈ schA F (κ ⊕ κ), partR (conjMap T) φ ∈ schA F (κ ⊕ κ₁)) :
    ∀ φ ∈ schA F (κ ⊕ κ), evDbl T (schr ψ (Sum.elim A₁ A₂, Sum.elim B₁ (-B₂)) φ) =
      schr ψ (Sum.elim a₁ a₂, Sum.elim b₁ (-b₂)) (evDbl T φ) := by sorry
