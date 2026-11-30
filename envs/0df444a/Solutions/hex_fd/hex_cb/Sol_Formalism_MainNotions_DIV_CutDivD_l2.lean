-- Prove2me | solution 1 for Formalism.MainNotions.DIV.CutDivD.l2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:21:28.766454+00:00
-- url     : https://prove2.me/submissions/d0545174-df1a-4c10-86ed-36d4561a041d

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_ce.hex_3d.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ProjectorStatementOfIntegrality
import Definitions.hex_34.hex_2b.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_LocalAdditiveCharacterExpansion
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Theorems.hex_3b.hex_b9.Thm_Formalism_MainNotions_DIV_CutDivD_pow_val_add
import Theorems.hex_f7.hex_f5.Thm_Formalism_MainNotions_DIV_CutDivD_sum_char
import Theorems.hex_3e.hex_34.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_succ
import Theorems.hex_22.hex_fd.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_succ
import Theorems.hex_b2.hex_3c.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_zero
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_zero
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutDivD
open Finset
open Finset
namespace Formalism.MainNotions.DIV.CutDivD
theorem _root_.solution : ConditionalKappaBounds.L2.LocalAdditiveCharacterExpansion := by
  intro p _ f n R _ _ ζ hζ φ h1 h2
  classical
  let φb : (Fin f × Fin n → ZMod p) → R := fun v => φ (fun a => (((v a).val : ℕ) : ℚ_[p]))
  refine ⟨fun y => ∑ v : Fin f × Fin n → ZMod p, φb v * ζ ^ (∑ a, v a * (-y) a).val, fun x => ?_⟩
  by_cases h : ∀ a, ‖x a‖ ≤ 1
  · rw [dif_pos h]
    obtain ⟨xi, hxi, hxb0⟩ : ∃ xi : Fin f × Fin n → ℤ_[p], (∀ a, (xi a : ℚ_[p]) = x a) ∧
        ∀ a, PadicInt.toZMod (show ℤ_[p] from ⟨x a, h a⟩) = PadicInt.toZMod (xi a) :=
      ⟨fun a => ⟨x a, h a⟩, fun a => rfl, fun a => rfl⟩
    obtain ⟨xb, hxb⟩ : ∃ xb : Fin f × Fin n → ZMod p,
        ∀ a, PadicInt.toZMod (xi a) = xb a := ⟨_, fun a => rfl⟩
    simp only [hxb0, hxb]

    have hz : ∀ a, ∃ z : ℤ_[p], z * (p : ℤ_[p]) =
        xi a - (ZMod.cast (xb a) : ℤ_[p]) := by
      intro a
      have := PadicInt.toZMod_spec (xi a)
      rw [hxb a, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
      exact this
    choose z hz using hz
    have step1 : φ x = φb xb := by
      have := h2 (fun a => (((xb a).val : ℕ) : ℚ_[p])) z
      show φ x = φ (fun a => (((xb a).val : ℕ) : ℚ_[p]))
      rw [← this]
      congr 1
      funext a
      have e := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) (hz a)
      rw [PadicInt.coe_mul, PadicInt.coe_sub, ZMod.cast_eq_val, PadicInt.coe_natCast, PadicInt.coe_natCast] at e
      rw [hxi a] at e
      linear_combination (-1 : ℚ_[p]) * e
    rw [step1]

    have step2 : ∀ (y v : Fin f × Fin n → ZMod p),
        ζ ^ (∑ a, v a * (-y) a).val * ζ ^ (∑ a, xb a * y a).val = ζ ^ (∑ a, (xb - v) a * y a).val := by
      intro y v
      rw [← pow_val_add hζ, ← Finset.sum_add_distrib]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.neg_apply, Pi.sub_apply]
      ring
    simp_rw [Finset.sum_mul, mul_assoc, step2]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_char hζ]
    rw [Finset.sum_eq_single xb]
    · simp [Fintype.card_prod, mul_comm]
    · intro v _ hv
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
    · simp
  · rw [dif_neg h]
    have : φ x = 0 := by
      by_contra hx
      exact h (h1 x hx)
    rw [this, mul_zero]
end Formalism.MainNotions.DIV.CutDivD
