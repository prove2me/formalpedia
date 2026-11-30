-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.character_power_is_hc_type_U1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:13:46.688072+00:00
-- url     : https://prove2.me/submissions/c3f4c25b-999a-40a6-91d7-a3d2a94ff7c6

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_34.hex_02.Thm_Formalism_MainNotions_S_Inh_low_part_rank_one_eq
import Theorems.hex_59.hex_e6.Thm_Formalism_MainNotions_S_Inh_diagonal_torus_mem_maximal_compact
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (m : ℕ) : Formalism.MainNotions.S.IsHCTypeU (0 + 1) (fun _ => (m : ℝ)) (powerCharacterU1 m) := by
  have hσ : ∀ h, powerCharacterU1 m h = (h 0 0) ^ m • ContinuousLinearMap.id ℂ ℂ := fun _ => rfl
  generalize powerCharacterU1 m = σ at hσ
  refine ⟨inferInstance, inferInstance, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [hσ]; ext; simp
  · intro a _ b _
    rw [hσ, hσ, hσ]
    ext
    simp [Matrix.mul_apply, mul_pow, mul_comm]
  · intro g hg v
    have h0 := congrFun (congrFun (show gᴴ * Formalism.REAL.Jm (Formalism.MainNotions.S.allPos 1) * g = _ from hg) 0) 0
    simp [Matrix.mul_apply, Formalism.REAL.Jm, Formalism.MainNotions.S.allPos] at h0
    have h1 : ‖g 0 0‖ = 1 := by
      have h2 : ((‖g 0 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← h0]; push_cast; exact (Complex.conj_mul' (g 0 0)).symm
      have h3 : ‖g 0 0‖ ^ 2 = 1 := by exact_mod_cast h2
      nlinarith [norm_nonneg (g 0 0)]
    rw [hσ]
    simp [h1]
  · intro v
    simp only [hσ]
    refine Continuous.continuousOn ?_
    have : Continuous fun g : Matrix (Fin 1) (Fin 1) ℂ => g 0 0 := Continuous.matrix_elem continuous_id 0 0
    have h2 : Continuous fun g : Matrix (Fin 1) (Fin 1) ℂ => g 0 0 ^ m * v := (this.pow m).mul continuous_const
    simpa using h2
  · show Formalism.MainNotions.S.IsKTypeOf (Formalism.MainNotions.S.allPos 1) σ (lowK (Formalism.MainNotions.S.allPos 1) fun _ => (m : ℝ)) ⊤
    rw [low_part_rank_one_eq]
    refine ⟨inferInstance, fun _ _ _ _ => Submodule.mem_top, fun S' _ _ => eq_bot_or_eq_top S', ⟨1, Submodule.mem_top, one_ne_zero, ?_⟩, ?_⟩
    · intro θ _
      rw [hσ]
      simp [← Complex.exp_nat_mul]
      congr 1
      ring
    · intro μ v _ hv hw
      refine ⟨0, fun a b h => absurd rfl h, ?_⟩
      simp only [Pi.zero_apply, Nat.cast_zero, zero_smul, Finset.sum_const_zero]
      by_contra hne
      have hd : (m : ℝ) - μ 0 ≠ 0 := by
        intro h
        apply hne
        funext a
        have ha : a = 0 := Subsingleton.elim _ _
        subst ha
        simpa using h
      have e := hw (fun _ => Real.pi / ((m : ℝ) - μ 0)) (diagonal_torus_mem_maximal_compact _)
      rw [hσ] at e
      simp [← Complex.exp_nat_mul] at e
      rcases e with e | e
      · have e2 : Complex.exp ((m : ℂ) * (((Real.pi / ((m : ℝ) - μ 0) : ℝ) : ℂ) * Complex.I) -
            ((μ 0 * (Real.pi / ((m : ℝ) - μ 0)) : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [Complex.exp_sub]
          push_cast
          rw [e]
          exact div_self (Complex.exp_ne_zero _)
        have e3 : (m : ℂ) * (((Real.pi / ((m : ℝ) - μ 0) : ℝ) : ℂ) * Complex.I) -
            ((μ 0 * (Real.pi / ((m : ℝ) - μ 0)) : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I := by
          have hd' : ((m : ℂ) - (μ 0 : ℂ)) ≠ 0 := by exact_mod_cast hd
          push_cast
          field_simp
        rw [e3, Complex.exp_pi_mul_I] at e2
        norm_num at e2
      · exact hv e
end Formalism.MainNotions.S.Inh
