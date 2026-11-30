-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_restTail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:09:05.658392+00:00
-- url     : https://prove2.me/submissions/f8f9f90b-1ae2-4f5a-8a49-98d740c71fc5

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_3c.hex_6d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_coeff_normDeg
import Theorems.hex_12.hex_e8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_onTops_subst
import Theorems.hex_df.hex_de.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_isKeyProduct_one
import Theorems.hex_de.hex_73.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_filter_sum
import Theorems.hex_29.hex_b7.Thm_Formalism_CountingSumsFrames_Top_cleanArith
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) : bc_RestTail D := by
  intro p n' r k _ _ O _ _ _ _ S hO hH Fr L₁ N₁ hV Q hQ g hg ka ka0 o hk h1 h2
  obtain ⟨hA, hoQ, hnd, h0, htail, _⟩ := hk
  obtain ⟨T, hTdef⟩ : ∃ T, T = subst p n' O S.w n' r g ka - ka0 := ⟨_, rfl⟩
  rw [← hTdef]
  have hc1 : ∀ m, ∃ c : O, coeff m T = algebraMap O (KK O) (S.w ^ (o + 1) * c) := by
    rw [hTdef]; exact htail
  have hc2 : ∀ m, ∃ c : O, coeff m T = algebraMap O (KK O) (S.w ^ (normDeg r m) * c) := by
    intro m
    obtain ⟨c1, hc1⟩ := bx_coeff_normDeg S.w r hg hA m
    by_cases hm : m ∈ ka0.support
    · obtain ⟨c2, hc2⟩ := h0 m
      refine ⟨c1 - c2, ?_⟩
      rw [hTdef, coeff_sub, hc1, hc2, hnd m hm, ← map_sub]
      congr 1
      ring
    · exact ⟨c1, by rw [hTdef, coeff_sub, hc1, notMem_support_iff.1 hm, sub_zero]⟩
  have hTop : ∀ v ∈ T.vars, v.1 ∈ Fr.TT := by
    intro v hv
    rw [hTdef] at hv
    rcases Finset.mem_union.1 (vars_sub_subset _ hv) with h | h
    · exact bx_onTops_subst S.w Fr g h1 v h
    · exact h2 v h
  rw [T.as_sum]
  refine sum_mem fun m hm => ?_
  obtain ⟨x, c, hx1, hx2, hxc⟩ : ∃ (x : ℕ) (c : O), o + 1 ≤ x ∧ normDeg r m ≤ x ∧
      coeff m T = algebraMap O (KK O) (S.w ^ x * c) := by
    by_cases h : o + 1 ≤ normDeg r m
    · obtain ⟨c, hc⟩ := hc2 m; exact ⟨_, c, h, le_rfl, hc⟩
    · obtain ⟨c, hc⟩ := hc1 m; exact ⟨_, c, le_rfl, by omega, hc⟩
  have hmv : ∀ v ∈ m.support, v.1 ∈ Fr.TT := fun v hv => hTop v ((mem_vars v).2 ⟨m, hm, hv⟩)
  have hmon : ∀ v ∈ (monomial (m.filter fun v => ¬ IsNormal r v) c : MvPolynomial (TV n' k) O).vars,
      v ∈ (m.filter fun v => ¬ IsNormal r v).support := by
    intro v hv
    obtain ⟨d, hd, hvd⟩ := (mem_vars v).1 hv
    have hdm := Finset.mem_singleton.1 (support_monomial_subset hd)
    subst hdm
    exact hvd
  refine AddSubmonoid.subset_closure ⟨x, 0, x - o, 1, m.filter (IsNormal r), fun _ => 0,
    MvPolynomial.map (algebraMap O (KK O)) (monomial (m.filter fun v => ¬ IsNormal r v) c), isKeyProduct_one S.w Fr Q g,
    ⟨_, ?_, ?_, rfl⟩, ?_, by simp only; omega, by omega, ?_, ?_, fun j _ => by simp, ?_⟩
  · intro v hv
    have := hmon v hv
    rw [Finsupp.support_filter, Finset.mem_filter] at this
    exact this.2
  · intro v hv
    have := hmon v hv
    rw [Finsupp.support_filter, Finset.mem_filter] at this
    exact hmv v this.1
  · intro v hv
    rw [Finsupp.support_filter, Finset.mem_filter] at hv
    exact ⟨hv.2, hmv v hv.1⟩
  · rw [bc_filter_sum]; exact hx2
  · rw [bc_filter_sum]
    exact Formalism.CountingSumsFrames.Top.cleanArith.1 (normDeg r m) (x - normDeg r m) o (x - o) Q (by omega) hoQ (by omega)
  · rw [hxc, map_monomial]
    simp only [pow_zero, Finset.prod_const_one, mul_one]
    rw [C_mul_monomial, monomial_mul, Finsupp.filter_pos_add_filter_neg, mul_one, map_mul]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
