-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.ruleG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:22:37.91412+00:00
-- url     : https://prove2.me/submissions/62a0a576-1fdb-47cd-a7cb-4beb5ec2b406

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_55.hex_21.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_const
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_28.hex_e5.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_X
import Theorems.hex_55.hex_13.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_GGi
import Theorems.hex_dd.hex_e1.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_multiplier_coordinate
import Theorems.hex_3b.hex_b3.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_zb
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_25.hex_a4.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_hGs
import Theorems.hex_9f.hex_91.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_kW_c
import Theorems.hex_7f.hex_bf.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_kWb_c
import Theorems.hex_64.hex_12.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_kW_last_eq_star_mul_inv
import Theorems.hex_93.hex_a7.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_antiholomorphic_kernel_last_eq
import Theorems.hex_73.hex_95.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_Gs
import Theorems.hex_07.hex_43.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_dW_Gs
import Theorems.hex_f6.hex_45.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_dWb_Gs
import Theorems.hex_fd.hex_5e.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_Gs_inv
import Theorems.hex_d4.hex_39.Thm_P2M_Formalism_MainNotions_LevelRaisingOperators_Setup_Gs_inv__92507acb4972
import Theorems.hex_89.hex_7d.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_fns_fn
import Theorems.hex_7a.hex_2e.Thm_Formalism_FourierDecayAlt_P_gaugeConjugation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
open Formalism.MainNotions.LevelRaisingOperators.Setup
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Setup r E)
open Formalism.FourierDecayAlt.R
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (s Y : ℂ) :
    S.Gs (-s) * S.lev.Ahat Y * S.Gs s = S.lev.Ahat (Y + s) ∧ S.Gs (-s) * S.lev.R0 Y * S.Gs s = S.lev.R0 (Y + s) ∧
      S.Gs (-s) * S.lev.Ahatv Y * S.Gs s = S.lev.Ahatv (Y - s) ∧
      S.Gs (-s) * S.lev.R0v Y * S.Gs s = S.lev.R0v (Y - s) := by
  refine Formalism.FourierDecayAlt.P.gaugeConjugation S.Rg r S.lev s (S.Gs s) (S.Gs (-s)) (S.Gs_inv s) (S.Gs_inv' s) ?_ ?_ ?_ ?_ ?_ Y
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := S.fns_fn hx
    exact fn_comm hf (S.hGs s)
  · intro l
    obtain ⟨K, hK, e⟩ := S.dW_Gs l.castSucc s
    have e2 := der_left (x := S.X l.castSucc 1) (fn_comm (S.hc _ 1) (S.hGs s)) e
    have e3 : S.X l.castSucc 1 * K = algebraMap ℂ S.Rg s * S.Gs s := by
      refine ((S.mul_X _ 1).mul hK).ext ((IsMul.const s).mul (S.mul_Gs s)) (fun x hx => ?_)
      have := S.kW_c hx l
      simp only [coef]
      linear_combination (s * Gfn S.T S.T' x ^ s) * this
    rw [e3] at e2; exact e2
  · intro l
    obtain ⟨K, hK, e⟩ := S.dWb_Gs l.castSucc s
    have e2 := der_left (x := S.X l.castSucc 4) (fn_comm (S.hc _ 4) (S.hGs s)) e
    have e3 : S.X l.castSucc 4 * K = algebraMap ℂ S.Rg s * S.Gs s := by
      refine ((S.mul_X _ 4).mul hK).ext ((IsMul.const s).mul (S.mul_Gs s)) (fun x hx => ?_)
      have := S.kWb_c hx l
      simp only [coef]
      linear_combination (s * Gfn S.T S.T' x ^ s) * this
    rw [e3] at e2; exact e2
  · obtain ⟨K, hK, e⟩ := S.dW_Gs (Fin.last r) s
    have e2 := S.nab_der (S.hGs s) e
    have e3 : K = algebraMap ℂ S.Rg s * (S.lev.ζb * S.lev.GGi * S.Gs s) := by
      refine hK.ext ((IsMul.const s).mul ((S.mul_zb.mul S.mul_GGi).mul (S.mul_Gs s))) (fun x _ => ?_)
      rw [S.kW_last_eq_star_mul_inv]; ring
    rw [e3] at e2; exact e2
  · obtain ⟨K, hK, e⟩ := S.dWb_Gs (Fin.last r) s
    have e2 := S.nabs_der (S.hGs s) e
    have e3 : K = algebraMap ℂ S.Rg s * (S.lev.ζ * S.lev.GGi * S.Gs s) := by
      refine hK.ext ((IsMul.const s).mul ((S.multiplier_coordinate.mul S.mul_GGi).mul (S.mul_Gs s))) (fun x _ => ?_)
      rw [S.antiholomorphic_kernel_last_eq]; ring
    rw [e3] at e2; exact e2
end Formalism.MainNotions.LevelRaisingOperators.Setup
