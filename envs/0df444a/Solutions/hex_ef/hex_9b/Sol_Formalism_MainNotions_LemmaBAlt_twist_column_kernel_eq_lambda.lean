-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.twist_column_kernel_eq_lambda
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:06.508027+00:00
-- url     : https://prove2.me/submissions/56a658ea-aebc-4656-af08-1cd6a3d3a613

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_5f.hex_d4.Thm_Formalism_MainNotions_LemmaBAlt_wedge_lambda_intertwine
import Theorems.hex_c2.hex_36.Thm_Formalism_MainNotions_LemmaBAlt_contraction_lambda_intertwine
import Theorems.hex_e0.hex_9d.Thm_Formalism_MainNotions_LemmaBAlt_sum_U_mul_V_eq_one
import Theorems.hex_19.hex_37.Thm_Formalism_MainNotions_LemmaBAlt_sum_V_mul_U_eq_one
import Theorems.hex_8e.hex_47.Thm_Formalism_MainNotions_LemmaBAlt_laurent_power_mul_neg
import Theorems.hex_01.hex_55.Thm_Formalism_MainNotions_LemmaBAlt_twist_vector_letters_fun
import Theorems.hex_cc.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_twist_covector_letters_fun
import Theorems.hex_da.hex_12.Thm_Formalism_MainNotions_LemmaBAlt_total_contraction_exterior_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_15.hex_5d.Thm_Formalism_MainNotions_LemmaBAlt_column_height_mono
import Theorems.hex_2d.hex_75.Thm_Formalism_MainNotions_LemmaBAlt_map_column_operator
import Theorems.hex_8b.hex_9a.Thm_Formalism_MainNotions_LemmaBAlt_map_exterior_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (jj : Fin n)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {B : Fin N → ℕ} (Pa : PPath n N LL B) (c : ℤ) (j : ℕ) (hj : ∀ l : Fin N, l.val < j → l ∈ S)
    (J : Finset (Fin n)) :
    twistSub (R := ℤ) LL S jj (Kcol ℤ Pa.mu c j J) = columnLambdaOperator N jj c (Kcol (GLLaurent ℤ n) Pa.mu c j) J := by
  induction j generalizing J with
  | zero =>
    have h0 : columnLambdaOperator N jj c (extOne : Finset (Fin n) → TwistedRing N n) = extOne := by
      unfold columnLambdaOperator lambdaOperator
      split_ifs <;> simp [Module.End.mul_apply, total_contraction_exterior_one]
    simp only [Kcol]
    rw [h0, map_exterior_one]
  | succ j ih =>
    have ih' := ih (fun l hl => hj l (by omega))
    simp only [Kcol]
    split_ifs with h
    · have hst := Pa.step ⟨j, h⟩
      have hS : (⟨j, h⟩ : Fin N) ∈ S := hj ⟨j, h⟩ (by simp)
      rw [map_column_operator]
      have hK : (fun J => twistSub (R := ℤ) LL S jj (Kcol ℤ Pa.mu c j J)) =
          columnLambdaOperator N jj c (Kcol (GLLaurent ℤ n) Pa.mu c j) := funext ih'
      rw [hK]
      by_cases hv : LL.vec ⟨j, h⟩ = true
      · rw [if_pos hv] at hst
        have hle : colH (Pa.mu ⟨j, by omega⟩) c ≤ colH (Pa.mu ⟨j + 1, by omega⟩) c := column_height_mono hst.1 c
        rw [twist_vector_letters_fun LL S jj hS hv]
        unfold colStep
        by_cases hlt : colH (Pa.mu ⟨j, by omega⟩) c < colH (Pa.mu ⟨j + 1, by omega⟩) c
        · rw [if_pos hlt, if_pos hlt]
          by_cases hc : 1 ≤ c
          · have hL : columnLambdaOperator N jj c = lambdaOperator (twistColumnVector N jj) (twistRowVector N jj) (laurentPower N n 1) := if_pos hc
            rw [if_pos hc, if_pos hc, hL, wedge_lambda_intertwine]
          · have hL : columnLambdaOperator N jj c = lambdaOperator (twistRowVector N jj) (twistColumnVector N jj) (laurentPower N n (-1)) := if_neg hc
            rw [if_neg hc, if_neg hc, hL, contraction_lambda_intertwine (twistRowVector N jj) (twistColumnVector N jj) (laurentPower N n (-1)) (laurentPower N n 1)
              (by rw [mul_comm]; exact laurent_power_mul_neg 1) (sum_V_mul_U_eq_one jj)]
        · rw [if_neg hlt, if_neg hlt, if_neg (by omega), if_neg (by omega)]
      · rw [if_neg hv] at hst
        have hle : colH (Pa.mu ⟨j + 1, by omega⟩) c ≤ colH (Pa.mu ⟨j, by omega⟩) c := column_height_mono hst.1 c
        rw [twist_covector_letters_fun LL S jj hS hv]
        unfold colStep
        have hnl : ¬ colH (Pa.mu ⟨j, by omega⟩) c < colH (Pa.mu ⟨j + 1, by omega⟩) c := by omega
        simp only [if_neg hnl]
        by_cases hlt : colH (Pa.mu ⟨j + 1, by omega⟩) c < colH (Pa.mu ⟨j, by omega⟩) c
        · simp only [if_pos hlt]
          by_cases hc : 1 ≤ c
          · have hL : columnLambdaOperator N jj c = lambdaOperator (twistColumnVector N jj) (twistRowVector N jj) (laurentPower N n 1) := if_pos hc
            rw [if_pos hc, if_pos hc, hL, contraction_lambda_intertwine (twistColumnVector N jj) (twistRowVector N jj) (laurentPower N n 1) (laurentPower N n (-1))
              (laurent_power_mul_neg 1) (sum_U_mul_V_eq_one jj)]
          · have hL : columnLambdaOperator N jj c = lambdaOperator (twistRowVector N jj) (twistColumnVector N jj) (laurentPower N n (-1)) := if_neg hc
            rw [if_neg hc, if_neg hc, hL, wedge_lambda_intertwine]
        · simp only [if_neg hlt]
    · exact ih' J
end Formalism.MainNotions.LemmaBAlt
