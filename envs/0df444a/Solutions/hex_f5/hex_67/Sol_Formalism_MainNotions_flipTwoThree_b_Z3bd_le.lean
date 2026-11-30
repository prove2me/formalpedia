-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_Z3bd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:33:13.950846+00:00
-- url     : https://prove2.me/submissions/4a340d1f-1671-47be-b3ae-874b69eef127

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_d8.hex_b5.Thm_Formalism_MainNotions_flipTwoThree_b_Wnum_one_le
import Theorems.hex_81.hex_d5.Thm_Formalism_MainNotions_flipTwoThree_b_summin_nonneg
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_0a.Thm_Formalism_HermitianLattices_TraceIntegrality_third_zeta_dimension_bound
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
open Formalism.HermitianLattices.TraceIntegrality Formalism.LogVandermondeBounds.flipTwoThree
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {n : ℕ} (c : ℝ) (lam : Fin (n + 1) → ℤ) (nu : Fin n → ℤ) (logT : ℝ) (h : Formalism.LogVandermondeBounds.flipTwoThree.Interlace lam nu) :
    Z3bd c lam nu logT ≤ MeanSquareTwistBound lam nu logT + (max c 1 - 1) * MeanSquareTwistBound lam nu 0 := by
  have hd := (Formalism.HermitianLattices.TraceIntegrality.third_zeta_dimension_bound n lam h.1).1
  have hld : 0 ≤ Real.log (weylDim lam) := Real.log_nonneg hd
  have hW : 0 ≤ Real.log (Wnum lam : ℝ) := Real.log_nonneg (b_Wnum_one_le lam h.1)
  have hS := b_summin_nonneg lam nu h
  set K := max c 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKc : c ≤ K := le_max_left _ _
  set S := ∑ i, ((min (len lam i) (B0 lam nu) : ℤ) : ℝ) with hSdef
  set W := Real.log (Wnum lam : ℝ) with hWdef
  have key : c * ((n : ℝ) + 1) * W * S ≤ K * (2 * (n : ℝ) * W * S) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : S = 0 := by rw [hSdef]; simp
      rw [this]; simp
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h0
      have hWS : 0 ≤ W * S := mul_nonneg hW hS
      have h1 : c * ((n : ℝ) + 1) ≤ K * (2 * n) := by
        have : K * ((n : ℝ) + 1) ≤ K * (2 * n) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 : c * ((n : ℝ) + 1) ≤ K * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hKc (by linarith)
        linarith
      calc c * ((n : ℝ) + 1) * W * S = (c * ((n : ℝ) + 1)) * (W * S) := by ring
        _ ≤ (K * (2 * n)) * (W * S) := mul_le_mul_of_nonneg_right h1 hWS
        _ = _ := by ring
  unfold Z3bd MeanSquareTwistBound
  have h3 : 0 ≤ (K - 1) * Real.log (weylDim lam) := mul_nonneg (by linarith) hld
  nlinarith [key, h3]
end Formalism.MainNotions.flipTwoThree
