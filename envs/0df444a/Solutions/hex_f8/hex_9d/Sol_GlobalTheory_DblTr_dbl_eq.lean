-- Prove2me | solution 1 for GlobalTheory.DblTr.dbl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:32:57.406139+00:00
-- url     : https://prove2.me/submissions/29ef0cf6-f202-4db6-80f0-12c5b43ea160

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionFirst
import Definitions.hex_ac.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMem
import Definitions.hex_f3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLocalOperator
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_35.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierPreservesSchwartzL2Statement
import Definitions.hex_66.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialRightPreservesL2NormStatement
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinEqOfEqOn
import Theorems.hex_54.hex_07.Thm_GlobalTheory_DblTr_partL_eq_of_eqOn
import Theorems.hex_19.hex_08.Thm_GlobalTheory_DblTr_partR_eq_of_eqOn
import Theorems.hex_82.hex_01.Thm_GlobalTheory_DblTr_conjLin_eq_of_eqOn
import Theorems.hex_b6.hex_2b.Thm_GlobalTheory_DblEval_ConjLoc_isLocOp_conjLin
import Theorems.hex_d5.hex_3d.Thm_GlobalTheory_DblEval_partL_mem
import Theorems.hex_63.hex_9c.Thm_GlobalTheory_DblEval_partR_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval GlobalTheory.WeilTr
noncomputable section
open GlobalTheory GlobalTheory.DblTr
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.DblTr
theorem _root_.solution {κ : Type} [Fintype κ] (U : ((κ → AF F) → ℂ) ≃ₗ[ℂ] ((κ → AF F) → ℂ))
    (u : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ)) (hu : IsLocOp u) (hUu : ∀ Φ ∈ schA F κ, U Φ = u Φ)
    {Φ : (κ ⊕ κ → AF F) → ℂ} (hΦ : Φ ∈ schA F (κ ⊕ κ)) :
    partR (conjLin U.toLinearMap) (partL U Φ) = partR (conjLin u) (partL u Φ) ∧
      partR (conjLin u) (partL u Φ) ∈ schA F (κ ⊕ κ) := by
  have h1 : partL U Φ = partL u Φ := partL_eq_of_eqOn hUu hΦ
  have h2 : partL u Φ ∈ schA F (κ ⊕ κ) := partL_mem u hu Φ hΦ
  refine ⟨?_, partR_mem (conjLin u) (GlobalTheory.DblEval.ConjLoc.isLocOp_conjLin u hu) _ h2⟩
  rw [h1]
  exact partR_eq_of_eqOn (conjLin_eq_of_eqOn (T := U.toLinearMap) hUu) h2
end GlobalTheory.DblTr
