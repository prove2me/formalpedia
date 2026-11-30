-- Prove2me | solution 1 for PositivityTheory.jumpWindows.ConjugationOnUnits.hasFDerivAt_FT_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:20.338128+00:00
-- url     : https://prove2.me/submissions/c92a785d-28a4-44b5-a40a-414098529c98

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
import Theorems.hex_fa.hex_e3.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_continuous_ch
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {V P X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℂ X] (β : V →L[ℝ] V →L[ℝ] ℝ)
namespace PositivityTheory.jumpWindows.ConjugationOnUnits
theorem _root_.solution (y : V) {Ψ : P × V → X} {s : Set P} {k : Set V} (hs : IsOpen s)
    (hk : IsCompact k) (hΨ : ContDiffOn ℝ 1 Ψ (s ×ˢ Set.univ)) (h0 : ∀ p ∈ s, ∀ x ∉ k, Ψ (p, x) = 0)
    {p0 : P} (hp0 : p0 ∈ s) (L : V → P →L[ℝ] X) (hL : ∀ x, HasFDerivAt (fun p => Ψ (p, x)) (L x) p0) :
    ∃ D' : P →L[ℝ] X, (∀ Z, D' Z = ∫ x, Complex.exp (-(β x y : ℝ) * Complex.I) • L x Z ∂μ) ∧
      HasFDerivAt (fun p => FT μ β (fun x => Ψ (p, x)) y) D' p0 := by
  set f : V → ℂ := fun t => Complex.exp (-(β t y : ℝ) * Complex.I) with hf_def
  have hf : LocallyIntegrable f μ := (continuous_ch β y).locallyIntegrable
  set g : P → V → X := fun p t => Ψ (p, -t) with hg_def
  have hmaps : Set.MapsTo (fun q : P × V => (q.1, -q.2)) (s ×ˢ Set.univ) (s ×ˢ Set.univ) :=
    fun q hq => ⟨hq.1, trivial⟩
  have hg : ContDiffOn ℝ 1 (↿g) (s ×ˢ Set.univ) :=
    hΨ.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn hmaps
  have hgs : ∀ p x, p ∈ s → x ∉ -k → g p x = 0 := fun p x hp hx => h0 p hp (-x) (by simpa using hx)
  have H := hasFDerivAt_convolution_right_with_param (μ := μ) (ContinuousLinearMap.lsmul ℝ ℂ) hs hk.neg
    hgs hf hg (p0, 0) hp0
  dsimp only at H
  have hin : HasFDerivAt (fun p : P => (p, (0 : V))) ((ContinuousLinearMap.id ℝ P).prod 0) p0 :=
    (hasFDerivAt_id p0).prodMk (hasFDerivAt_const (0 : V) p0)
  have H2 := H.comp p0 hin
  have hdiff : ∀ x Z, fderiv ℝ (↿g) (p0, x) (Z, 0) = L (-x) Z := by
    intro x Z
    have hd : DifferentiableAt ℝ (↿g) (p0, x) :=
      (hg.contDiffAt ((hs.prod isOpen_univ).mem_nhds ⟨hp0, trivial⟩)).differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun p => (↿g) (p, x))
        ((fderiv ℝ (↿g) (p0, x)).comp ((ContinuousLinearMap.id ℝ P).prod 0)) p0 :=
      hd.hasFDerivAt.comp p0 (((hasFDerivAt_id p0).prodMk (hasFDerivAt_const x p0)) :
        HasFDerivAt (fun p : P => (p, x)) ((ContinuousLinearMap.id ℝ P).prod 0) p0)
    have h2 : HasFDerivAt (fun p => (↿g) (p, x)) (L (-x)) p0 := hL (-x)
    rw [← h1.unique h2]
    simp
  have hcont : Continuous fun x : V => fderiv ℝ (↿g) (p0, x) :=
    (hg.continuousOn_fderiv_of_isOpen (hs.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk continuous_id) fun x => ⟨hp0, trivial⟩
  have hcs : HasCompactSupport fun x : V => fderiv ℝ (↿g) (p0, x) := by
    refine HasCompactSupport.intro hk.neg fun x hx => ?_
    refine (hasFDerivAt_zero_of_eventually_const 0 ?_).fderiv
    have M2 : (-k)ᶜ ∈ 𝓝 x := hk.neg.isClosed.isOpen_compl.mem_nhds hx
    rw [nhds_prod_eq]
    filter_upwards [Filter.prod_mem_prod (hs.mem_nhds hp0) M2]
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    exact hgs p t hp ht
  refine ⟨_, fun Z => ?_, H2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply]
    rw [convolution_precompR_apply _ hf hcs hcont, convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [zero_sub, ContinuousLinearMap.lsmul_apply, hdiff, neg_neg, hf_def]
  · simp [Function.comp, convolution_def, FT, hg_def, hf_def]
end PositivityTheory.jumpWindows.ConjugationOnUnits
