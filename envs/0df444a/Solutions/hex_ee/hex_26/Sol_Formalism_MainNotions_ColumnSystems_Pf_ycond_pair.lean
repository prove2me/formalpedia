-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ycond_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:54:32.657654+00:00
-- url     : https://prove2.me/submissions/97b07f1c-bf23-46c2-b317-be60da5484d4

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Theorems.hex_2b.hex_e8.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_mul__b193c896ff19
import Theorems.hex_c8.hex_b5.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_X__add93d47b5c4
import Theorems.hex_35.hex_cc.Thm_Formalism_MainNotions_ColumnSystems_Pf_chWt_add
import Theorems.hex_5b.hex_e2.Thm_Formalism_MainNotions_ColumnSystems_Pf_chWt_single
import Theorems.hex_7b.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_of_stable
import Theorems.hex_74.hex_c4.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_mono
import Theorems.hex_fb.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_mul
import Theorems.hex_82.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (LL : ChainLetters N) (j : ℕ) (a a' : Fin N) (ha : LL.vec a = true) (ha' : LL.vec a' = false) :
    tcPairP K (r := r) a a' ∈ YCond K (r := r) LL j ((pWt j a a' : ℤ) : WithTop ℤ) := by
  classical
  by_cases hboth : (a : ℕ) < j ∧ (a' : ℕ) < j
  · have hp : pWt j a a' = 0 := by unfold pWt; rw [if_neg]; tauto
    rw [hp]
    have key : Submodule.span K {tcPairP K (r := r) a a'} ≤ YCond K (r := r) LL j (((0 : ℕ) : ℤ) : WithTop ℤ) := by
      refine ycond_of_stable LL j _ _ ?_ ?_
      · rw [Submodule.span_le]
        rintro _ rfl
        show tcPairP K (r := r) a a' ∈ MvPolynomial.restrictSupport K _
        refine Submodule.sum_mem _ fun c _ => ?_
        rw [MvPolynomial.mem_restrictSupport_iff]
        intro m hm
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul _ _ (Finset.mem_coe.1 hm))
        rw [MvPolynomial.support_X] at hx hy
        rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
        show ((chWt LL j 0 _ : ℤ) : WithTop ℤ) ≤ _
        have hv' : ¬ LL.vec a' = true := by rw [ha']; exact Bool.false_ne_true
        rw [chWt_add, chWt_single, chWt_single, if_pos hboth.1, if_pos hboth.2, if_pos ha, if_neg hv']
        by_cases hc : c = 0 <;> simp [hc]
      · intro c d x hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
        have h0 : glAct K (⟨LL.vec⟩ : Letters (Fin N)) {i : Fin N | (i : ℕ) < j} c d (tcPairP K (r := r) a a') = 0 := by
          unfold tcPairP
          rw [map_sum]
          simp only [glAct_mul', glAct_X']
          have m1 : a ∈ {i : Fin N | (i : ℕ) < j} := hboth.1
          have m2 : a' ∈ {i : Fin N | (i : ℕ) < j} := hboth.2
          simp only [if_pos m1, if_pos m2, if_pos ha, ha', Bool.false_eq_true, if_false]
          rw [Finset.sum_add_distrib]
          simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          ring
        rw [map_smul, h0, smul_zero]
        exact Submodule.zero_mem _
    exact key (Submodule.subset_span rfl)
  · have hle : ((vWt LL j a : ℤ) : WithTop ℤ) + ((vWt LL j a' : ℤ) : WithTop ℤ) ≤ ((pWt j a a' : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      unfold vWt pWt
      simp only [ha, ha', true_and, Bool.false_eq_true, false_and, if_false]
      split_ifs <;> simp_all
    refine Submodule.sum_mem _ fun c _ => ?_
    exact ycond_mono LL j hle (ycond_mul LL j _ _ (ycond_X LL j a c) (ycond_X LL j a' c))
end Formalism.MainNotions.ColumnSystems.Pf
