-- Prove2me | solution 1 for GlobalTheory.ParamSard.ae_simple_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:26.222599+00:00
-- url     : https://prove2.me/submissions/a4f6719e-4fcd-4f86-8865-a6e06c78bfc8

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_eb.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_KappaStatementHolds
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_d5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AeCoefficientsCommonZerosSimple
import Theorems.hex_a4.hex_66.Thm_GlobalTheory_ParamSard_colInc_apply
import Theorems.hex_bf.hex_32.Thm_GlobalTheory_ParamSard_colProj_colInc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.ParamSard
namespace GlobalTheory.ParamSard
theorem _root_.solution {n N : ℕ} (U : Set (EuclideanSpace ℂ (Fin n))) (hU : IsOpen U)
    (w : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) (hw : ∀ j, DifferentiableOn ℂ (w j) U) (j0 : Fin N) :
    ∀ᵐ t : Fin (n + 1) × Fin N → ℂ, ∀ z ∈ U, w j0 z ≠ 0 → ∑ j, t (0, j) * w j z ≠ 0 →
      (∀ k : Fin n, ∑ j, t (k.succ, j) * w j z = 0) →
      (fderiv ℂ (fun y => (WithLp.toLp 2 fun k : Fin n =>
        (∑ j, t (k.succ, j) * w j y) / ∑ j, t (0, j) * w j y : EuclideanSpace ℂ (Fin n))) z).det ≠ 0 := by
  set S : (Fin (n + 1) × Fin N → ℂ) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun p y => WithLp.toLp 2 fun k => (∑ j, p (k.succ, j) * w j y) / w j0 y with hS
  set G : (Fin (n + 1) × Fin N → ℂ) → (Fin (n + 1) × Fin N → ℂ) :=
    fun p => p - colInc j0 (S p (colProj j0 p)) with hG
  have hnull : volume (G '' {p | DifferentiableAt ℝ G p ∧ (fderiv ℝ G p).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun p => fderiv ℝ G p)
      (fun p hp => hp.1.hasFDerivAt.hasFDerivWithinAt) (fun p hp => hp.2)
  rw [← compl_mem_ae_iff] at hnull
  filter_upwards [hnull] with t ht z hz hw0 hs0 hsk hdet
  apply ht
  set F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun y => WithLp.toLp 2 fun k : Fin n =>
        (∑ j, t (k.succ, j) * w j y) / ∑ j, t (0, j) * w j y with hF
  have hwz : ∀ j, DifferentiableAt ℂ (w j) z := fun j => (hw j).differentiableAt (hU.mem_nhds hz)
  set A : EuclideanSpace ℂ (Fin n) → (Fin (n + 1) × Fin N → ℂ) :=
    fun y => t + colInc j0 (y - colProj j0 t) with hA
  have hπA : ∀ y, colProj j0 (A y) = y := fun y => by simp [hA, colProj_colInc]
  have hGA : ∀ y, w j0 y ≠ 0 → G (A y) = t - colInc j0 (S t y) := by
    intro y hy
    have : S (A y) y = S t y + (y - colProj j0 t) := by
      ext k
      simp only [hS, hA, Pi.add_apply, colInc_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, PiLp.add_apply]
      field_simp
    simp only [hG, hπA, this]
    simp only [hA, map_add]
    abel
  have hSz : S t z = 0 := by
    ext k
    simp [hS, hsk]
  have hFz : F z = 0 := by
    ext k
    simp [hF, hsk]
  have hsum : ∀ i, DifferentiableAt ℂ (fun y => ∑ j, t (i, j) * w j y) z := fun i =>
    DifferentiableAt.fun_sum fun j _ => (hwz j).const_mul _
  have hFd : DifferentiableAt ℂ F z := by
    refine (differentiableAt_piLp 2).2 fun k => ?_
    have := (hsum k.succ).mul ((hsum 0).inv hs0)
    simp only [hF, div_eq_mul_inv]
    exact this
  have hGd : DifferentiableAt ℂ G (A z) := by
    refine differentiableAt_id.sub ((colInc j0).differentiableAt.comp _ ?_)
    have hwp : ∀ j, DifferentiableAt ℂ (fun p => w j (colProj j0 p)) (A z) := fun j =>
      DifferentiableAt.comp _ (by rw [hπA]; exact hwz j) (colProj j0).differentiableAt
    refine (differentiableAt_piLp 2).2 fun k => ?_
    have h1 : DifferentiableAt ℂ (fun p : Fin (n + 1) × Fin N → ℂ =>
        ∑ j, p (k.succ, j) * w j (colProj j0 p)) (A z) :=
      DifferentiableAt.fun_sum fun j _ => (differentiableAt_apply _ _).mul (hwp j)
    have := h1.mul ((hwp j0).inv (by rw [hπA]; exact hw0))
    simp only [hS, div_eq_mul_inv]
    exact this
  refine ⟨A z, ⟨hGd.restrictScalars ℝ, ?_⟩, by rw [hGA z hw0, hSz, map_zero, sub_zero]⟩
  obtain ⟨v, hv, hv0⟩ : ∃ v, fderiv ℂ F z v = 0 ∧ v ≠ 0 := by
    have := LinearMap.det_eq_zero_iff_ker_ne_bot.1 hdet
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 this
    exact ⟨v, hv, hv0⟩
  set c : EuclideanSpace ℂ (Fin n) → ℂ := fun y => (∑ j, t (0, j) * w j y) * (w j0 y)⁻¹ with hc
  have hcd : DifferentiableAt ℂ c z := (hsum 0).mul ((hwz j0).inv hw0)
  have hev : G ∘ A =ᶠ[𝓝 z] fun y => t - colInc j0 (c y • F y) := by
    filter_upwards [(hwz j0).continuousAt.eventually_ne hw0, (hsum 0).continuousAt.eventually_ne hs0]
      with y h1 h2
    have : S t y = c y • F y := by
      ext k
      simp only [hS, hc, hF, PiLp.smul_apply, smul_eq_mul]
      field_simp
    rw [← this]
    exact hGA y h1
  have hAd : HasFDerivAt A (colInc j0) z := by
    have := (((colInc j0).hasFDerivAt (x := z - colProj j0 t)).comp z
      ((hasFDerivAt_id z).sub_const (colProj j0 t))).const_add t
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  have e1 := hGd.hasFDerivAt.comp z hAd
  have e2 := (((colInc j0).hasFDerivAt).comp z (hcd.hasFDerivAt.smul hFd.hasFDerivAt)).const_sub t
  have e3 := e1.unique (e2.congr_of_eventuallyEq hev)
  have e4 : fderiv ℂ G (A z) (colInc j0 v) = 0 := by
    have := congrArg (fun L => L v) e3
    simpa [hv, hFz] using this
  have e5 : fderiv ℝ G (A z) (colInc j0 v) = 0 := by
    rw [(hGd.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact e4
  refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨colInc j0 v, e5, fun h => hv0 ?_⟩)
  rw [← colProj_colInc j0 v, h, map_zero]
end GlobalTheory.ParamSard
