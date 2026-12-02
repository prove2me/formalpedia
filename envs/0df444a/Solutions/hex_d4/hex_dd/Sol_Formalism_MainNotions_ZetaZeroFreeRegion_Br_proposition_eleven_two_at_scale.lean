-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.Br.proposition_eleven_two_at_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:27:46.92598+00:00
-- url     : https://prove2.me/submissions/a343540c-9516-4637-9a52-dce068837959

import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_CostPropositionBasicBound
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_61.hex_be.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_GPsi_eq
import Theorems.hex_23.hex_60.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_inPhi_symm_iff
import Theorems.hex_60.hex_18.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_card_HA
import Theorems.hex_d1.hex_78.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_card_PhiSet
import Theorems.hex_63.hex_cb.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_cOf_chC
import Theorems.hex_1b.hex_f6.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_exists_cut
import Theorems.hex_45.hex_f4.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_windows
import Theorems.hex_f0.hex_5e.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_smallCosts
import Theorems.hex_40.hex_56.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_tHe_apply
import Theorems.hex_be.hex_df.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_card_TTm
import Theorems.hex_cd.hex_5f.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_card_thick_set_model
import Theorems.hex_58.hex_01.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_thick_iff
import Theorems.hex_2c.hex_d3.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_thick_inPhi
import Theorems.hex_c2.hex_36.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_lift_mem
import Theorems.hex_1c.hex_e0.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_topExcess_eq
import Theorems.hex_11.hex_e0.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_cOf_psC
import Theorems.hex_49.hex_a0.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_cOf_chpsC
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ff.hex_4f.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_lipschitz_weight_all
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_77.hex_ab.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_G_eq_Gz
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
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
import Theorems.hex_46.hex_ac.Thm_UpperTheory_GL_cost_proposition_at_scale
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
open scoped Pointwise ComplexConjugate
open Classical
variable (D : D7)
namespace Formalism.MainNotions.ZetaZeroFreeRegion.Br
theorem _root_.solution (s : Scale) (C c CL Cd : ℝ) (hC : 0 ≤ C) (hCd0 : 0 ≤ Cd)
    (hCd : ThickSetMeanBounds.DerivInt (AD D) (ell D) Cd)
    (h5 : adm5 D s c) (h6 : adm6 D s CL) (h7 : adm7 D s C)
    (hS : SizesAt D s (s.eps / 4)) (hP : PlacesAt D s) (hL : LargeX s.x s.eps c Cd CL) :
    Conclusion2 s.x s.eps (C + 3) := by
  obtain ⟨η, a, w, hG, hT⟩ := h7
  have hx0 : 0 < s.x := lt_trans one_pos s.one_lt_alt
  have hb : 0 < s.b := Real.exp_pos _
  have hX' : 0 < s.X' := Real.exp_pos _
  have hb' : 0 < s.b' := div_pos (mul_pos hx0 hb) hX'
  have hη0 : 0 < η := (hG 0).1
  have hη : Real.log η ≤ s.x ^ (s.eps / 4) := (hG 0).2.1
  have hw : ∀ u0, ∀ j ∈ SizeData₂.lifts D, ∀ ρ ∈ D.R.Psi, 0 < w u0 j ρ :=
    fun u0 j hj ρ hρ => ((hG u0).2.2.2 j hj ρ hρ).1
  obtain ⟨N, hN⟩ := exists_cut
    (fun i : HH D × Fin (D.R.m + 1) × HH D × D.R.GG => (a i.2.2.1 : ℝ) / w i.1 i.2.1 i.2.2.2)
  have hN1 : ∀ u0, ∀ j ∈ SizeData₂.lifts D, ∀ t, ∀ ρ ∈ D.R.Psi, (a t : ℝ) / w u0 j ρ ≤ N := by
    intro u0 j hj t ρ _
    have hj2 := (mem_Icc.1 hj).2
    exact hN (u0, ⟨j, by omega⟩, t, ρ)
  have hyp : ThickSetMeanBounds.GrowthInequalityHypotheses (AD D) (ell D) N (TTm D) (thickSetModel D) (aM D a) (wMM D w) s.x s.eps s.b s.b' η s.X'
      (Real.exp (-(c * s.x ^ (s.eps / 8)))) Cd CL (Err D s C) := by
    refine ⟨hL.1, hb, hη0.le, hX', hb', ?_, (Real.exp_pos _).le, hCd0, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
      ThickSetMeanBounds.lipschitz_weight_all _ _ _, hCd, ?_⟩
    · unfold Scale.b' Scale.a
      rw [div_mul_cancel₀ _ hX'.ne']
    · intro t ht
      obtain ⟨t0, ht0, rfl⟩ := mem_map.1 ht
      unfold aM
      rw [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      exact (hG 0).2.2.1 t0 ht0
    · intro u0 j ρ hρ
      exact hw _ _ (lift_mem D j) _ ((inPhi_symm_iff D ρ).2 hρ)
    · intro u0 j ρ hρ
      have hρ' : D5.IsThickAt (thickSetModel D) (tH D ((tHe D).symm u0)) ρ := by
        rw [← tHe_apply, Equiv.apply_symm_apply]; exact hρ
      exact ((hG _).2.2.2 _ (lift_mem D j) _ ((inPhi_symm_iff D ρ).2 (thick_inPhi D hρ))).2.1
        ((thick_iff D _ ρ).1 hρ')
    · intro u0 j ρ hρ hnt
      refine ((hG _).2.2.2 _ (lift_mem D j) _ ((inPhi_symm_iff D ρ).2 hρ)).2.2 (fun h => hnt ?_)
      have := (thick_iff D _ ρ).2 h
      rwa [← tHe_apply, Equiv.apply_symm_apply] at this
    · intro u0 j t ρ _ _
      exact hN ((tHe D).symm u0, ⟨j + 1, by have := j.2; omega⟩, (tHe D).symm t, (tE D).symm ρ)
    · rw [topExcess_eq D a w N hw hN1]
      unfold TOPineq at hT
      linarith
    · intro φ y hy
      rw [GPsi_eq]
      exact h5 _ y hy
    · intro φ hφ
      rw [GPsi_eq]
      unfold ell
      rcases hφ with rfl | rfl | rfl
      · rw [cOf_psC]; exact h6 _ (by simp)
      · rw [cOf_chC]; exact h6 _ (by simp)
      · rw [cOf_chpsC]; exact h6 _ (by simp)
  have hsm : ThickSetMeanBounds.SmallCosts s.x s.eps (ThickSetMeanBounds.fPl D.R.A) s.b η
      (Real.exp (-(c * s.x ^ (s.eps / 8)))) Cd CL := by
    unfold ThickSetMeanBounds.fPl
    rw [card_PhiSet]
    exact smallCosts D s c Cd CL η hS hη0 hη hL
  have hwin : ThickSetMeanBounds.SizeWindows C s.eps s.x (Fintype.card D.R.A) (TTm D).card (thickSetModel D).card
      D.R.m s.b D.R.k s.a (Err D s C) := by
    have e1 : Fintype.card D.R.A = D.R.n := card_HA D
    rw [e1, card_TTm, card_thick_set_model]
    exact windows D s C hC hS hP hL.1 hL.2.2.2.2.2
  have := UpperTheory.GL.cost_proposition_at_scale (AD D) _ (UpperTheory.Comparison₂.hostFactsS _ D.host.toHostAx) (ell D) N D.R.m (TTm D) (thickSetModel D)
    (aM D a) (wMM D w) C s.x s.eps s.b s.b' η s.X' _ Cd CL (Err D s C) D.R.k s.a hyp hsm hwin
  unfold Conclusion2
  rw [G_eq_Gz]
  exact this
end Formalism.MainNotions.ZetaZeroFreeRegion.Br
