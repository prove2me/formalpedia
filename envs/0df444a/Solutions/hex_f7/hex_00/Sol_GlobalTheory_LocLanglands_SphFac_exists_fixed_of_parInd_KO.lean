-- Prove2me | solution 1 for GlobalTheory.LocLanglands.SphFac.exists_fixed_of_parInd_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:41.32232+00:00
-- url     : https://prove2.me/submissions/332cbb5f-148a-43db-b4fb-50d13964ea89

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_37.hex_14.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInduction_aa5ea5fdca2dd31e
import Definitions.hex_72.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BrauerDegreeZero_fefd58e19a2fa426
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalFactorOfSphericalSubquotient
import Theorems.hex_14.hex_ac.Thm_P2M_GlobalTheory_LocLanglands_SphFac_leviEmb_mem_KO__44a2ae45706d
import Theorems.hex_a2.hex_18.Thm_GlobalTheory_LocLanglands_SphFac_deltaHalf_eq_one_of_KO
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_MultilinearContraction_contractMultilinear_apply
import Theorems.hex_9b.hex_66.Thm_GlobalTheory_MultilinearContraction_contract_tprod
import Theorems.hex_bd.hex_62.Thm_GlobalTheory_MultilinearContraction_prodForm_tprod
import Theorems.hex_3a.hex_a6.Thm_GlobalTheory_MultilinearContraction_prodMultilinear_apply
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_69.hex_68.Thm_GlobalTheory_SmGL_parInd_law
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.MultilinearContraction.contractMultilinear_apply
attribute [local simp] GlobalTheory.MultilinearContraction.contract_tprod
attribute [local simp] GlobalTheory.MultilinearContraction.prodForm_tprod
attribute [local simp] GlobalTheory.MultilinearContraction.prodMultilinear_apply
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.LocLanglands.SphFac
open GlobalTheory.SplitRead GlobalTheory.StepData GlobalTheory.SmGL.DepthZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
private theorem exists_KO_eq_one_add_of_sq_eq_zero (N : Matrix n n k) (hN : IntM N) (h2 : N * N = 0) :
    ∃ κ ∈ KO k n, κ.val = 1 + N := by
  let κ : GL n k := ⟨1 + N, 1 - N, by rw [mul_sub, mul_one, add_mul, one_mul, h2]; simp,
    by rw [sub_mul, one_mul, mul_add, mul_one, h2]; simp⟩
  refine ⟨κ, GlobalTheory.StepData.mem_KO.2 ⟨fun i j => ?_, fun i j => ?_⟩, rfl⟩
  · show (1 + N) i j ∈ 𝒪[k]
    rw [Matrix.add_apply, Matrix.one_apply]
    exact add_mem (by split_ifs <;> simp) (hN i j)
  · show (1 - N) i j ∈ 𝒪[k]
    rw [Matrix.sub_apply, Matrix.one_apply]
    exact sub_mem (by split_ifs <;> simp) (hN i j)
private theorem vv_pow_smul_mem_of_sen_eq_zero (C : Finset n) (i0 : n) (hi0 : i0 ∈ C) (X : Matrix n n k)
    (h1 : ∀ i ∉ C, ∀ j ∈ C, X i j = 0) :
    ∃ κ ∈ KO k n, (∀ i ∉ C, ∀ j, (X * κ.val) i j = X i j) ∧ ∀ j ∈ C, j ≠ i0 → (X * κ.val) i0 j = 0 := by
  have keep : ∀ (Y N : Matrix n n k), (∀ i ∉ C, ∀ j ∈ C, Y i j = 0) → (∀ l j, l ∉ C → N l j = 0) →
      ∀ i ∉ C, ∀ j, (Y * (1 + N)) i j = Y i j := by
    intro Y N hY hN i hi j
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_zero, add_zero]
    intro l _
    by_cases hl : l ∈ C
    · rw [hY i hi l hl, zero_mul]
    · rw [hN l j hl, mul_zero]
  have rowf : ∀ (Y N : Matrix n n k) (j : n), (Y * (1 + N)) i0 j = Y i0 j + ∑ l, Y i0 l * N l j := by
    intro Y N j
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image C (fun j => valuation k (X i0 j)) ⟨i0, hi0⟩
  classical
  let P : Prop := c ≠ i0 ∧ valuation k (X i0 i0) < valuation k (X i0 c)
  let N1 : Matrix n n k := Matrix.of fun l j => if l = c ∧ j = i0 ∧ P then 1 else 0
  have hN1s : ∀ l j, l ∉ C → N1 l j = 0 := by
    intro l j hl
    have : ¬ (l = c ∧ j = i0 ∧ P) := fun h => hl (h.1 ▸ hc)
    simp only [N1, Matrix.of_apply, if_neg this]
  have hN1i : IntM N1 := by
    intro l j
    simp only [N1, Matrix.of_apply]
    split_ifs <;> simp
  have hN1sq : N1 * N1 = 0 := by
    ext l j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    simp only [N1, Matrix.of_apply]
    split_ifs with ha hb
    · exact absurd (hb.1.symm.trans ha.2.1) ha.2.2.1
    all_goals simp
  obtain ⟨κ1, hκ1, hκ1v⟩ := exists_KO_eq_one_add_of_sq_eq_zero N1 hN1i hN1sq
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X * (1 + N1) := ⟨_, rfl⟩
  have hYkeep : ∀ i ∉ C, ∀ j, Y i j = X i j := fun i hi j => by rw [hY]; exact keep X N1 h1 hN1s i hi j
  have hY1 : ∀ i ∉ C, ∀ j ∈ C, Y i j = 0 := fun i hi j hj => by rw [hYkeep i hi j]; exact h1 i hi j hj
  have hYrow : ∀ j, Y i0 j = X i0 j + if j = i0 ∧ P then X i0 c else 0 := by
    intro j
    rw [hY, rowf]
    congr 1
    by_cases hj : j = i0 ∧ P
    · rw [if_pos hj, Finset.sum_eq_single c]
      · show X i0 c * (if c = c ∧ j = i0 ∧ P then (1 : k) else 0) = X i0 c
        rw [if_pos ⟨rfl, hj.1, hj.2⟩, mul_one]
      · intro l _ hl
        simp only [N1, Matrix.of_apply, if_neg (fun h : l = c ∧ j = i0 ∧ P => hl h.1), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ c) h
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [N1, Matrix.of_apply, if_neg (fun h : l = c ∧ j = i0 ∧ P => hj ⟨h.2.1, h.2.2⟩), mul_zero]
  have hYmax : ∀ j ∈ C, valuation k (Y i0 j) ≤ valuation k (Y i0 i0) := by
    intro j hj
    by_cases hP : P
    · have e0 : Y i0 i0 = X i0 i0 + X i0 c := by rw [hYrow, if_pos ⟨rfl, hP⟩]
      have hv0 : valuation k (Y i0 i0) = valuation k (X i0 c) := by
        rw [e0]; exact (valuation k).map_add_eq_of_lt_right hP.2
      rw [hv0]
      by_cases hji : j = i0
      · rw [hji, hv0]
      · rw [hYrow, if_neg (fun h => hji h.1), add_zero]; exact hcmax j hj
    · have e : ∀ j, Y i0 j = X i0 j := fun j => by rw [hYrow, if_neg (fun h => hP h.2), add_zero]
      rw [e, e]
      refine (hcmax j hj).trans ?_
      by_cases hci : c = i0
      · rw [hci]
      · exact not_lt.1 fun h => hP ⟨hci, h⟩
  let N2 : Matrix n n k := Matrix.of fun l j => if l = i0 ∧ j ∈ C ∧ j ≠ i0 then -(Y i0 j / Y i0 i0) else 0
  have hN2s : ∀ l j, l ∉ C → N2 l j = 0 := by
    intro l j hl
    have : ¬ (l = i0 ∧ j ∈ C ∧ j ≠ i0) := fun h => hl (h.1 ▸ hi0)
    simp only [N2, Matrix.of_apply, if_neg this]
  have hN2i : IntM N2 := by
    intro l j
    simp only [N2, Matrix.of_apply]
    split_ifs with h
    · refine neg_mem ?_
      by_cases hz : Y i0 i0 = 0
      · rw [hz, div_zero]; exact zero_mem _
      · refine (Valuation.mem_integer_iff _ _).2 ?_
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz))).2 (hYmax j h.2.1)
    · exact zero_mem _
  have hN2sq : N2 * N2 = 0 := by
    ext l j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    simp only [N2, Matrix.of_apply]
    split_ifs with ha hb
    · exact absurd hb.1 ha.2.2
    all_goals simp
  obtain ⟨κ2, hκ2, hκ2v⟩ := exists_KO_eq_one_add_of_sq_eq_zero N2 hN2i hN2sq
  refine ⟨κ1 * κ2, mul_mem hκ1 hκ2, fun i hi j => ?_, fun j hj hji => ?_⟩
  · rw [Units.val_mul, hκ1v, hκ2v, ← Matrix.mul_assoc, ← hY, keep Y N2 hY1 hN2s i hi j, hYkeep i hi j]
  · rw [Units.val_mul, hκ1v, hκ2v, ← Matrix.mul_assoc, ← hY, rowf, Finset.sum_eq_single i0]
    · show Y i0 j + Y i0 i0 * (if i0 = i0 ∧ j ∈ C ∧ j ≠ i0 then -(Y i0 j / Y i0 i0) else 0) = 0
      rw [if_pos ⟨rfl, hj, hji⟩]
      by_cases hz : Y i0 i0 = 0
      · have hj0 : Y i0 j = 0 := by
          have h := hYmax j hj
          rw [hz, map_zero, le_zero_iff, Valuation.zero_iff] at h
          exact h
        rw [hj0, hz]
        simp
      · rw [mul_neg, mul_div_cancel₀ _ hz, add_neg_cancel]
    · intro l _ hl
      simp only [N2, Matrix.of_apply, if_neg (fun h : l = i0 ∧ j ∈ C ∧ j ≠ i0 => hl h.1), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
private theorem exists_KO_mul_eq_zero_below_order (β : n → α) : ∀ (C : Finset n), (∀ i ∉ C, ∀ j ∈ C, β j ≤ β i) →
    ∀ X : Matrix n n k, (∀ i ∉ C, ∀ j ∈ C, X i j = 0) → (∀ i ∉ C, ∀ j ∉ C, β j < β i → X i j = 0) →
    ∃ κ ∈ KO k n, ∀ i j, β j < β i → (X * κ.val) i j = 0 := by
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
    intro h3 X h1 h2
    rcases C.eq_empty_or_nonempty with hC | hC
    · subst hC
      exact ⟨1, one_mem _, fun i j hij => by
        rw [Units.val_one, Matrix.mul_one]; exact h2 i (by simp) j (by simp) hij⟩
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image C β hC
    obtain ⟨κ1, hκ1, hrow, hzero⟩ := vv_pow_smul_mem_of_sen_eq_zero C i0 hi0 X h1
    have hne : ∀ i, i ∉ C.erase i0 → i ≠ i0 → i ∉ C := fun i hi hii h => hi (Finset.mem_erase.2 ⟨hii, h⟩)
    have h3' : ∀ i ∉ C.erase i0, ∀ j ∈ C.erase i0, β j ≤ β i := by
      intro i hi j hj
      by_cases hii : i = i0
      · rw [hii]; exact hmax j (Finset.mem_of_mem_erase hj)
      · exact h3 i (hne i hi hii) j (Finset.mem_of_mem_erase hj)
    have h1' : ∀ i ∉ C.erase i0, ∀ j ∈ C.erase i0, (X * κ1.val) i j = 0 := by
      intro i hi j hj
      by_cases hii : i = i0
      · rw [hii]; exact hzero j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      · rw [hrow i (hne i hi hii) j]; exact h1 i (hne i hi hii) j (Finset.mem_of_mem_erase hj)
    have h2' : ∀ i ∉ C.erase i0, ∀ j ∉ C.erase i0, β j < β i → (X * κ1.val) i j = 0 := by
      intro i hi j hj hij
      by_cases hii : i = i0
      · exfalso
        rw [hii] at hij
        by_cases hjj : j = i0
        · rw [hjj] at hij; exact lt_irrefl _ hij
        · exact not_lt.2 (h3 j (hne j hj hjj) i0 hi0) hij
      · rw [hrow i (hne i hi hii) j]
        by_cases hjj : j = i0
        · rw [hjj]; exact h1 i (hne i hi hii) i0 hi0
        · exact h2 i (hne i hi hii) j (hne j hj hjj) hij
    obtain ⟨κ2, hκ2, hT⟩ := ih (C.erase i0) (Finset.erase_ssubset hi0) h3' (X * κ1.val) h1' h2'
    refine ⟨κ1 * κ2, mul_mem hκ1 hκ2, fun i j hij => ?_⟩
    rw [Units.val_mul, ← Matrix.mul_assoc]
    exact hT i j hij
private theorem exists_parab_mul_KO_eq (e : (Σ a, m a) ≃ n) (x : GL n k) :
    ∃ p ∈ parab k e, ∃ κ ∈ KO k n, x = p * κ := by
  obtain ⟨κ, hκ, hT⟩ := exists_KO_mul_eq_zero_below_order (blk e) Finset.univ (by simp) x.val (by simp) (by simp)
  refine ⟨x * κ, mem_parab.2 fun i j hij => ?_, κ⁻¹, inv_mem hκ, (mul_inv_cancel_right x κ).symm⟩
  rw [Units.val_mul]
  exact hT i j hij
end GlobalTheory.LocLanglands.SphFac
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.SphFac
open GlobalTheory.SplitRead GlobalTheory.StepData GlobalTheory.SmGL.DepthZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
namespace GlobalTheory.LocLanglands.SphFac
theorem _root_.solution (e : (Σ a, m a) ≃ n) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Levi k m) W) {f : IndSp e ρ} (hf : f ∈ fixed (parInd e ρ) (KO k n)) (h0 : f ≠ 0) :
    ∃ w : W, w ≠ 0 ∧ ∀ g : Levi k m, (∀ a, g a ∈ KO k (m a)) → ρ g w = w := by
  have hfix : ∀ κ ∈ KO k n, ∀ x, f.1.1 (x * κ) = f.1.1 x := by
    intro κ hκ x
    rw [← parInd_apply e ρ κ x f, GlobalTheory.Parabolic.mem_fixed.1 hf κ hκ]
  refine ⟨f.1.1 1, fun h1 => h0 ?_, fun g hg => ?_⟩
  · refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    obtain ⟨p, hp, κ, hκ, rfl⟩ := exists_parab_mul_KO_eq e x
    have h2 := parInd_law e ρ f ⟨p, hp⟩ κ
    have h3 : f.1.1 κ = 0 := by simpa [h1] using hfix κ hκ 1
    show f.1.1 (p * κ) = 0
    rw [show p * κ = ((⟨p, hp⟩ : parab k e) : GL n k) * κ from rfl, h2, h3, map_zero, smul_zero]
  · have h1 := parInd_law e ρ f ⟨leviEmb k e g, leviEmb_mem_parab k e g⟩ 1
    have h2 : f.1.1 (leviEmb k e g) = f.1.1 1 := by simpa using hfix _ (leviEmb_mem_KO' e hg) 1
    simp only [mul_one, leviProj_leviEmb, deltaHalf_eq_one_of_KO hg, Units.val_one, one_smul] at h1
    rw [← h1, h2]
end GlobalTheory.LocLanglands.SphFac
