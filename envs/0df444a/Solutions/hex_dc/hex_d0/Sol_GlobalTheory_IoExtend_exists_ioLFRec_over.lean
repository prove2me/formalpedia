-- Prove2me | solution 1 for GlobalTheory.IoExtend.exists_ioLFRec_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:17:31.662098+00:00
-- url     : https://prove2.me/submissions/17a81840-2961-45a0-ba50-31baf1c19732

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemOfForallLocP
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorValuedLiftFieldChange
import Theorems.hex_f3.hex_c3.Thm_GlobalTheory_IoExtend_coeff_cf
import Theorems.hex_d8.hex_3f.Thm_GlobalTheory_IoExtend_cf_zero
import Theorems.hex_a6.hex_ab.Thm_P2M_GlobalTheory_IoExtend_map_smul__08b09dd4f4f6
import Theorems.hex_7b.hex_85.Thm_GlobalTheory_IoExtend_cf_comm
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_IoExtend_eq_sum_cf
import Theorems.hex_79.hex_fc.Thm_GlobalTheory_IoExtend_exists_ext
import Theorems.hex_80.hex_ab.Thm_GlobalTheory_IoExtend_cf_mem_VV
import Theorems.hex_b8.hex_56.Thm_GlobalTheory_IoExtend_cf_mem_HHa
import Theorems.hex_15.hex_60.Thm_GlobalTheory_IoExtend_map_mem_nabStd
import Theorems.hex_93.hex_22.Thm_GlobalTheory_IoExtend_exists_coords
import Theorems.hex_b7.hex_0b.Thm_GlobalTheory_IoExtend_gaStar_map
import Theorems.hex_7a.hex_60.Thm_GlobalTheory_IoExtend_pG_map
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_IoExtend_rhoM_map
import Theorems.hex_50.hex_f6.Thm_Formalism_DivisionValues_StepBAux_exists_coords
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_74.hex_7a.Thm_Formalism_L2_Col_map_extremal
import Theorems.hex_aa.hex_69.Thm_Formalism_L2_Col_map_ten
import Theorems.hex_c6.hex_34.Thm_Formalism_L2_DIV_bVV_coe
import Theorems.hex_bb.hex_a1.Thm_Formalism_L2_DIV_map_extremal
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_d0.hex_bf.Thm_GlobalTheory_Proof_TensorMapDescent_bVVfun_desc
import Theorems.hex_44.hex_c0.Thm_GlobalTheory_Proof_TensorMapDescent_map_mem_VV
import Theorems.hex_a4.hex_22.Thm_GlobalTheory_Proof_TensorMapDescent_map_ten
import Theorems.hex_e5.hex_38.Thm_GlobalTheory_StdNab_nabAtr_stdLat
import Theorems.hex_49.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_harmK_map
import Theorems.hex_6f.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_rowDeg_map
import Theorems.hex_0f.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_rowInv_map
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FieldBC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IoExtend
namespace GlobalTheory.IoExtend
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c c' : Coeff l) (hle : c.F ≤ c'.F) (n : ℕ) (Ix : Type) [Fintype Ix] (pl : Ix → (E →+* ℂ)) (lam : Ix → DomWeight n) (a : (E →+* ℂ) × ℕ → ℕ) (io : VVc c lam →ₗ[c.F] MvPolynomial (LtN Dw n) c.F) (hw : VVc c lam), IoLFRec c (fun t => embF c (pl t)) lam a io hw → ∃ (io' : VVc c' lam →ₗ[c'.F] MvPolynomial (LtN Dw n) c'.F) (hw' : VVc c' lam), IoLFRec c' (fun t => embF c' (pl t)) lam a io' hw' ∧ IoOver hle lam io io' := by
  intro E _ _ _ H Dw l c c' hle n Ix _ pl lam a io hw ⟨hok, cga, h1, h2, h3, h4, _, _, h7, h8⟩
  obtain ⟨p, hp⟩ := LinearMap.exists_extend io
  obtain ⟨p', hp'⟩ := exists_ext (incF c c' hle) p
  obtain ⟨N, e, φ, hφ, hsum, hint⟩ := exists_coords (incF c c' hle)
  have hpv : ∀ v : VVc c lam, p v = io v := fun v => LinearMap.congr_fun hp v
  let up : VVc c lam → VVc c' lam := fun v => ⟨_, GlobalTheory.Proof.TensorMapDescent.map_mem_VV (incF c c' hle) lam _ v.2⟩
  let io' : VVc c' lam →ₗ[c'.F] MvPolynomial (LtN Dw n) c'.F := p' ∘ₗ (VV c'.F lam).subtype
  have hov : IoOver hle lam io io' := by
    intro v v' h
    show p' v' = _
    rw [h, hp', hpv]
  have hup : ∀ v, io' (up v) = map (incF c c' hle) (io v) := fun v => hov v _ rfl
  have hbas : ∀ i, ∃ v, bVV c'.F lam i = up v := by
    intro i
    obtain ⟨F, hF, h⟩ := GlobalTheory.Proof.TensorMapDescent.bVVfun_desc (incF c c' hle) lam i
    exact ⟨⟨F, hF⟩, Subtype.ext ((bVV_coe _ _ _).trans h)⟩
  have hHa : ∀ P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)),
      map (incF c c' hle) P ∈ HHa Dw.mult n c'.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)) :=
    fun P hP => ⟨PullbackSections.harmK_map _ hP.1, PullbackSections.rowInv_map _ hP.2.1, PullbackSections.rowDeg_map _ hP.2.2⟩
  have hok' : hwOK c' lam (up hw) := by
    show map (incF c c' hle) (hw : Pol c.F Ix n) = _
    rw [show (hw : Pol c.F Ix n) = _ from hok, GlobalTheory.Proof.TensorMapDescent.map_ten]
    simp only [Formalism.L2.DIV.map_extremal]
  obtain ⟨n1, -, -⟩ := GlobalTheory.StdNab.nabAtr_stdLat E c.F Ix n (fun t => embF c (pl t)) lam
  obtain ⟨m1, m2, m3⟩ := GlobalTheory.StdNab.nabAtr_stdLat E c'.F Ix n (fun t => embF c' (pl t)) lam
  refine ⟨io', up hw, ⟨hok', fun ga => incF c c' hle (cga ga), h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hov⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : ∀ i, cf (φ i) (v : Pol c'.F Ix n) = 0 := by
      intro i
      have h5 := cf_comm (incF c c' hle) (hφ i) p p' hp' v
      rw [show p' v = 0 from hv, cf_zero] at h5
      have h6 := hpv ⟨_, cf_mem_VV (incF c c' hle) (hφ i) lam v.2⟩
      have := h2 ((h6.symm.trans h5.symm).trans (map_zero io).symm)
      exact congrArg Subtype.val this
    apply Subtype.ext
    rw [eq_sum_cf (incF c c' hle) _ φ hsum (v : Pol c'.F Ix n)]
    simp [h0]
  · apply le_antisymm
    · rw [LinearMap.range_eq_map, ← (bVV c'.F lam).span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨v, hv⟩ := hbas i
      rw [hv, hup]
      have hm : io v ∈ LinearMap.range io := LinearMap.mem_range_self _ _
      rw [h3] at hm
      generalize io v = P at hm
      induction hm using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (hHa x hx)
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul s x _ hx => rw [map_smul']; exact Submodule.smul_mem _ _ hx
    · rw [Submodule.span_le]
      intro P hP
      rw [eq_sum_cf (incF c c' hle) _ φ hsum P]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      obtain ⟨v, hv⟩ : cf (φ i) P ∈ LinearMap.range io := by
        rw [h3]
        exact Submodule.subset_span (cf_mem_HHa (incF c c' hle) (hφ i) hP)
      exact ⟨up v, by rw [hup, hv]⟩
  · intro ga hga v
    have : io' ∘ₗ rhoM c' (fun t => embF c' (pl t)) lam ga =
        incF c c' hle (cga ga) • ((Formalism.L2.Pj.gaStar c' (ga.map (IsCMField.complexConj E))).toLinearMap ∘ₗ io') := by
      refine (bVV c'.F lam).ext fun i => ?_
      obtain ⟨u, hu⟩ := hbas i
      rw [hu]
      show io' (rhoM c' (fun t => embF c' (pl t)) lam ga (up u)) =
        incF c c' hle (cga ga) • Formalism.L2.Pj.gaStar c' (ga.map (IsCMField.complexConj E)) (io' (up u))
      rw [hup, hov _ _ (rhoM_map hle pl lam ga u (up u) rfl), h4 ga hga, map_smul', gaStar_map]
    exact LinearMap.congr_fun this v
  · exact (m1 _).2 (by rw [show (up hw : Pol c'.F Ix n) = _ from hok']; exact m2)
  · intro s hs
    refine m3 s ?_
    have := (m1 _).1 hs
    rwa [Submodule.coe_smul, show (up hw : Pol c'.F Ix n) = _ from hok'] at this
  · rw [hup, h7, ← pG_map]
  · intro P hP
    have h9 : ∀ i, ∃ v ∈ nab0M c (fun t => embF c (pl t)) lam, io v = cf (φ i) P := fun i =>
      h8 ⟨cf_mem_HHa (incF c c' hle) (hφ i) hP.1, fun m => by rw [coeff_cf]; exact hint i _ (hP.2 m)⟩
    choose v hv hv' using h9
    refine ⟨∑ i, (e i : c'.F) • up (v i), ?_, ?_⟩
    · refine Submodule.sum_mem _ fun i _ => ?_
      exact Submodule.smul_mem _ (e i) ((m1 (up (v i))).2 (map_mem_nabStd _ lam ((n1 _).1 (hv i))))
    · rw [eq_sum_cf (incF c c' hle) _ φ hsum P, map_sum]
      simp only [map_smul, hup, hv']
end GlobalTheory.IoExtend
