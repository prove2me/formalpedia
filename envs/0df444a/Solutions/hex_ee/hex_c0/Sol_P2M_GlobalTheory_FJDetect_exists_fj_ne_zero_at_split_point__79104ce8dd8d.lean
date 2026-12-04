-- Prove2me | solution 1 for P2M_GlobalTheory_FJDetect_exists_fj_ne_zero_at_split_point__79104ce8dd8d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:59:54.858733+00:00
-- url     : https://prove2.me/submissions/3cc02f8d-d04c-478d-91f9-0bb43e392fd6

import Mathlib
import Definitions.hex_f4.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainOfTransference
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_0b.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_NearSupremumBounds_Inputs
import Definitions.hex_d9.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_FourierJacobiDifferentiable
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_24.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFjNeZeroAtSplitPoint
import Theorems.hex_6d.hex_05.Thm_GlobalTheory_CMTransference_cmApproximation_transference
import Theorems.hex_a0.hex_b4.Thm_PI_FdFjNearSup_W_isIsoV_embV
import Theorems.hex_41.hex_e9.Thm_PI_FdFjNearSup_W_nfac_pos
import Theorems.hex_e4.hex_89.Thm_PI_FdFjNearSup_W_pnorm_eq
import Theorems.hex_4d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_nfac_pos
import Theorems.hex_88.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_eq
import Theorems.hex_c5.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_sign_of_bdd
import Theorems.hex_69.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_FD_CuspCoefficientFlow_fj_diffOn
import Theorems.hex_e8.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_fj_flow_real
import Theorems.hex_8d.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_maj_pos
import Theorems.hex_86.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_pointNorm_nonneg
import Theorems.hex_96.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_flow
import Theorems.hex_97.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_fj_bound
import Theorems.hex_b2.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_nfac_pos
import Theorems.hex_0c.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_flow_differentiable
import Theorems.hex_a8.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientMatrices_pnorm_eq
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
import Theorems.hex_ed.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_nfac_pos
import Theorems.hex_3a.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_FD_d4l4_c_pos
import Theorems.hex_64.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_FD_flowDomainCriterion_holds
import Theorems.hex_45.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_FD_holomorphic_periodicity_extension
import Theorems.hex_8a.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_FD_isotropicCoefficientSplitting_holds
import Theorems.hex_36.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_FD_m3bNorm_holds
import Theorems.hex_3e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_FD_moderateCoefficientPositivity_holds
import Theorems.hex_2c.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_FD_noShortVectorLowerBound_holds
import Theorems.hex_21.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_FD_orthonormalChartNormControl_holds
import Theorems.hex_c9.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_FD_orthonormalFlagTranslate_holds
import Theorems.hex_2d.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_FD_orthonormalShortVectorBound_of
import Theorems.hex_2f.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_FD_schwarzLemmaBall_holds
import Theorems.hex_76.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_FD_shortVectorBound
import Theorems.hex_47.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_FD_unipotent_majorant_bound
import Theorems.hex_1a.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_unitaryComplementMove
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_0b.hex_91.Thm_fd_fj_near_sup
import Theorems.hex_df.hex_c5.Thm_fd_point_assembly
import Theorems.hex_c4.hex_31.Thm_fd_unip_move
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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


section
namespace GlobalTheory.FJDetect
open ReciprocityTheory.ChartRestriction.G.FD NumberField Complex
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open NumberField Complex in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] in
private lemma eq_at_imag_of_real_translation_invariant {ι : Type} [Fintype ι] (F : (ι → ℂ) → ℂ)
    (U : Set (ι → ℂ)) (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hreal : ∀ s ∈ U, ∀ t : ι → ℝ, F (s + fun i => (t i : ℂ)) = F s)
    (a : ι → ℝ) (hseg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ((u : ℂ) • fun i => I * (a i : ℂ)) ∈ U) :
    F (fun i => I * (a i : ℂ)) = F 0 := by
  set v : ι → ℂ := fun i => I * (a i : ℂ) with hv
  have hD : ∀ s ∈ U, ∀ t : ι → ℝ, fderiv ℂ F s (fun i => (t i : ℂ)) = 0 := by
    intro s hs t
    have hd : HasFDerivAt F (fderiv ℂ F s) s :=
      (hF.differentiableAt (hU.mem_nhds hs)).hasFDerivAt
    have hline : HasDerivAt (fun u : ℝ => s + (u : ℂ) • fun i => (t i : ℂ))
        (fun i => (t i : ℂ)) 0 := by
      have h0 : HasDerivAt (fun u : ℝ => (u : ℂ) • fun i => (t i : ℂ))
          ((1 : ℂ) • fun i => (t i : ℂ)) 0 := by
        have := (hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const (fun i => (t i : ℂ))
        simpa using this
      simpa using h0.const_add s
    have hd0 : HasFDerivAt F (fderiv ℂ F s) (s + ((0 : ℝ) : ℂ) • fun i => (t i : ℂ)) := by
      simpa using hd
    have h1 := (hd0.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hline
    have h2 : (fun u : ℝ => F (s + (u : ℂ) • fun i => (t i : ℂ))) = fun _ => F s := by
      funext u
      have := hreal s hs (fun i => u * t i)
      have he : (s + (u : ℂ) • fun i => (t i : ℂ)) = s + fun i => ((u * t i : ℝ) : ℂ) := by
        funext i; simp
      rw [he, this]
    have h3 : HasDerivAt (fun u : ℝ => F (s + (u : ℂ) • fun i => (t i : ℂ)))
        (fderiv ℂ F s (fun i => (t i : ℂ))) 0 := by
      simpa [Function.comp_def] using h1
    rw [h2] at h3
    exact h3.unique (hasDerivAt_const _ _)
  have hDv : ∀ s ∈ U, fderiv ℂ F s v = 0 := by
    intro s hs
    have : v = I • fun i => (a i : ℂ) := by funext i; simp [hv]
    rw [this, map_smul, hD s hs a, smul_zero]
  set g : ℝ → ℂ := fun u => F ((u : ℂ) • v) with hg
  have hderiv : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → HasDerivAt g 0 u := by
    intro u hu0 hu1
    have hs := hseg u hu0 hu1
    have hd : HasFDerivAt F (fderiv ℂ F ((u : ℂ) • v)) ((u : ℂ) • v) :=
      (hF.differentiableAt (hU.mem_nhds hs)).hasFDerivAt
    have hl : HasDerivAt (fun w : ℝ => (w : ℂ) • v) v u := by
      have := (hasDerivAt_id u).ofReal_comp.smul_const v
      simpa using this
    have h4 := (hd.restrictScalars ℝ).comp_hasDerivAt u hl
    have h5 : ((fderiv ℂ F ((u : ℂ) • v)).restrictScalars ℝ) v = 0 := hDv _ hs
    rw [h5] at h4
    exact h4
  have hconst := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := 1)
    (fun u hu => (hderiv u hu.1 hu.2).continuousAt.continuousWithinAt)
    (fun u hu => (hderiv u hu.1 hu.2.le).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  simpa [hg] using hconst
open NumberField Complex in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] in
private lemma exists_mem_D1set_fj_ne_zero {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r)
    (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (P : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → ℂ) (hP : X.IsBddSec la P)
    {ξ : Fin r → E} (hξ : X.IsIso ξ) (ν : X.Ψ → ℝ) {x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (hx : x ∈ X.dom)
    (hfx : X.fj la ξ ν P x ≠ 0) :
    ∃ y ∈ X.FramesOverBasis ξ, X.fj la ξ ν P y ≠ 0 := by
  have hV : X.IsIsoV (X.embV ξ) := _root_.PI.FdFjNearSup.W.isIsoV_embV X hξ
  have hM := fun s => _root_.ReciprocityTheory.ChartRestriction.G.FD.flowDomainCriterion_holds r X (X.embV ξ) hV x hx s
  set tt : X.Ψ → ℝ := fun τ => X.ttV (X.embV ξ) x τ with htt
  have htt_pos : ∀ τ, 0 < tt τ := by
    intro τ
    have hc := _root_.ReciprocityTheory.ChartRestriction.G.FD.d4l4_c_pos X τ
    have hm := X.maj_pos hx τ (hV τ).2
    simp only [htt, _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.ttV]
    positivity
  set a : X.Ψ → ℝ := fun τ => 1 - tt τ with ha
  set U : Set (X.Ψ → ℂ) := {s | X.flow ξ s x ∈ X.dom} with hUdef
  have hUeq : U = {s | ∀ τ, 0 < 1 + (s τ).im / tt τ} := by
    ext s; exact (hM s).1
  have hU : IsOpen U := by
    rw [hUeq]
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun τ => isOpen_lt continuous_const (by fun_prop)
  set F : (X.Ψ → ℂ) → ℂ := fun s => X.fj la ξ ν P (X.flow ξ s x) *
      Complex.exp (-(4 * Real.pi * I * ∑ τ, (ν τ : ℂ) * s τ)) with hFdef
  have hFd : DifferentiableOn ℂ F U := by
    refine DifferentiableOn.mul ?_ ?_
    · exact (_root_.ReciprocityTheory.ChartRestriction.G.FD.CuspCoefficientFlow.fj_diffOn X la P hP hξ ν).comp (_root_.ReciprocityTheory.ChartRestriction.G.FD.FlowMeanContinuity.flow_differentiable X ξ x).differentiableOn (fun s hs => hs)
    · exact Differentiable.differentiableOn (by fun_prop)
  have hreal : ∀ s ∈ U, ∀ t : X.Ψ → ℝ, F (s + fun i => (t i : ℂ)) = F s := by
    intro s hs t
    have hfl : X.flow ξ (s + fun i => (t i : ℂ)) x
        = X.flow ξ (fun i => (t i : ℂ)) (X.flow ξ s x) := by
      rw [_root_.ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs.flow_flow X hξ.2.1, add_comm]
    simp only [hFdef, hfl, _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.fj_flow_real X la ξ hξ ν P hP.1 hP.2 _ hs t]
    rw [mul_comm (Complex.exp _) (X.fj la ξ ν P (X.flow ξ s x)), mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hseg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ((u : ℂ) • fun i => I * (a i : ℂ)) ∈ U := by
    intro u hu0 hu1
    rw [hUeq]
    intro τ
    have ht := htt_pos τ
    have him : (((u : ℂ) • fun i => I * (a i : ℂ)) τ).im = u * a τ := by simp
    rw [him]
    have hq : 1 + u * a τ / tt τ = ((1 - u) * tt τ + u) / tt τ := by
      simp only [ha]; field_simp; ring
    rw [hq]
    apply div_pos _ ht
    rcases eq_or_lt_of_le hu0 with h | h
    · subst h; simpa using ht
    · nlinarith
  have hconst := eq_at_imag_of_real_translation_invariant F U hU hFd hreal a hseg
  set v : X.Ψ → ℂ := fun i => I * (a i : ℂ) with hvdef
  have hvU : v ∈ U := by simpa using hseg 1 zero_le_one le_rfl
  refine ⟨X.flow ξ v x, ⟨hvU, fun τ => ?_⟩, ?_⟩
  · have h2 := (hM v).2 hvU τ
    have hv : (v τ).im = a τ := by simp [hvdef]
    rw [hv] at h2
    have h3 : X.ttV (X.embV ξ) (X.flowV (X.embV ξ) v x) τ = 1 := by
      rw [h2]; simp [ha, htt]
    simp only [_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.ttV, one_div, inv_eq_one] at h3
    exact h3
  · intro h0
    have hF0 : F 0 = X.fj la ξ ν P x := by
      have := _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.fj_flow_real X la ξ hξ ν P hP.1 hP.2 x hx 0
      simp only [hFdef]
      have h' : X.flow ξ 0 x = X.flow ξ (fun _ => 0) x := rfl
      rw [h']
      simpa using this
    have hFv : F v = 0 := by
      simp only [hFdef]
      rw [h0, zero_mul]
    rw [hconst, hF0] at hFv
    exact hfx hFv
open NumberField Complex in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] in
private lemma exists_mem_D1set_sSup_hatN_lt_two_mul {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r)
    (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (P : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → ℂ) (hP : X.IsBddSec la P)
    {ξ : Fin r → E} (hξ : X.IsIso ξ) (ν : X.Ψ → ℝ) {x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (hx : x ∈ X.dom)
    (hfx : X.fj la ξ ν P x ≠ 0) :
    ∃ z0 ∈ X.FramesOverBasis ξ, sSup {t | ∃ y ∈ X.FramesOverBasis ξ, t = X.hatN la (X.fj la ξ ν P) y}
      < 2 * X.hatN la (X.fj la ξ ν P) z0 := by
  obtain ⟨C, hC⟩ := hP.2
  have hB : ∀ y ∈ X.dom, X.pnorm la (X.fj la ξ ν P) y ≤ C :=
    fun y hy => _root_.ReciprocityTheory.ChartRestriction.G.FD.FlowCoefficientBounds.fj_bound X la P C hC hξ ν hy
  have hC0 : 0 ≤ C := (X.pointNorm_nonneg la _ x).trans (hB x hx)
  have hle : ∀ y, X.hatN la (X.fj la ξ ν P) y ≤ C := by
    intro y
    unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.hatN
    apply Real.sSup_le _ hC0
    rintro t ⟨x', hx', -, rfl⟩
    exact hB x' hx'
  have hge : ∀ y ∈ X.dom, X.pnorm la (X.fj la ξ ν P) y ≤ X.hatN la (X.fj la ξ ν P) y := by
    intro y hy
    unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.hatN
    apply le_csSup
    · refine ⟨C, ?_⟩
      rintro t ⟨x', hx', -, rfl⟩
      exact hB x' hx'
    · exact ⟨y, hy, fun τ => rfl, rfl⟩
  obtain ⟨y, hy, hfy⟩ := exists_mem_D1set_fj_ne_zero X la P ⟨hP.1, C, hC⟩ hξ ν hx hfx
  set S := {t | ∃ y ∈ X.FramesOverBasis ξ, t = X.hatN la (X.fj la ξ ν P) y} with hS
  have hSb : BddAbove S := ⟨C, by rintro t ⟨y, -, rfl⟩; exact hle y⟩
  have hpos : 0 < X.hatN la (X.fj la ξ ν P) y := by
    refine lt_of_lt_of_le ?_ (hge y hy.1)
    rw [_root_.ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra.pnorm_eq]
    exact mul_pos (norm_pos_iff.2 hfy) (_root_.ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra.nfac_pos X hy.1 la)
  have hyS : X.hatN la (X.fj la ξ ν P) y ∈ S := ⟨y, hy, rfl⟩
  have hM : 0 < sSup S := lt_of_lt_of_le hpos (le_csSup hSb hyS)
  obtain ⟨t, ⟨z0, hz0, rfl⟩, ht⟩ := exists_lt_of_lt_csSup ⟨_, hyS⟩ (half_lt_self hM)
  exact ⟨z0, hz0, by linarith⟩
end GlobalTheory.FJDetect
end

set_option autoImplicit false
open GlobalTheory GlobalTheory.FJDetect
open ReciprocityTheory.ChartRestriction.G.FD NumberField Complex
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open NumberField Complex
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.FJDetect
namespace _root_.GlobalTheory.FJDetect
theorem _root_.solution {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.DataX E r)
    (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (P : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → ℂ) (c1 w : ℝ)
    (hdom : X.IsDominant la) (hc1 : 0 < c1) (hw : 1 ≤ w) (hspr : (∑ τ, X.spread la τ) ≤ w)
    (hr : (r : ℝ) ≤ w)
    (hχ : ∀ γ ∈ X.Γ, (∀ v ∈ X.Λ, ∃ y ∈ X.Λ,
      Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) v - v = (X.g : E) • y) → X.χ la γ = 1)
    (hP : P ∈ X.SS la) (hP' : P ∉ X.SSgt la c1) :
    ∃ (ξ : Fin r → E) (ν : X.Ψ → ℝ), X.IsIso ξ ∧ ∑ τ, ν τ ≤ c1 ∧ (∀ τ, 0 ≤ ν τ) ∧
      (∃ z0, _root_.ReciprocityTheory.ChartRestriction.G.FD.ShortVectorHypotheses X la P ξ ν c1 w z0) ∧
      let ep0 := _root_.ReciprocityTheory.ChartRestriction.G.FD.flowEpsilonBound X.g (_root_.ReciprocityTheory.ChartRestriction.G.FD.dE E) (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E) X.NA X.NC c1 w
      let rh := _root_.ReciprocityTheory.ChartRestriction.G.FD.d6rh c1 w
      let La := _root_.ReciprocityTheory.ChartRestriction.G.FD.d6La r X.p0 (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E) (_root_.ReciprocityTheory.ChartRestriction.G.FD.dE E) ep0 rh
      let ms := _root_.ReciprocityTheory.ChartRestriction.G.FD.frameIndexBound r (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E) (_root_.ReciprocityTheory.ChartRestriction.G.FD.dE E) (_root_.ReciprocityTheory.ChartRestriction.G.FD.rdE E) X.NA X.NC ep0
      ∀ n' : ℕ, 1000 * ms / rh ≤ n' →
      ∃ x ∈ X.dom, ∃ lam : Fin (r - 2) → Fin r → E,
        (∀ j, lam j ∈ X.L' ∧ _root_.ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm (lam j) ξ = 0) ∧
        LinearIndependent E (Fin.cons ξ lam : Fin (r - 2 + 1) → Fin r → E) ∧
        (∀ j k : Fin (r - 2), (j : ℕ) < X.p0 - 1 → X.p0 - 1 ≤ (k : ℕ) →
          _root_.ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm (lam j) (lam k) = 0) ∧
        (∀ j : Fin (r - 2), (j : ℕ) < X.p0 - 1 →
          (∀ τ : X.Ψ, 0 < (τ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm (lam j) (lam j))).re) ∧
          X.Jz x (X.ucomp x ξ (X.embV (lam j))) = I • X.ucomp x ξ (X.embV (lam j))) ∧
        (∀ j : Fin (r - 2), X.p0 - 1 ≤ (j : ℕ) →
          (∀ τ : X.Ψ, (τ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm (lam j) (lam j))).re < 0) ∧
          X.Jz x (X.ucomp x ξ (X.embV (lam j))) = -(I • X.ucomp x ξ (X.embV (lam j)))) ∧
        (∀ j (τ : X.Ψ), ‖τ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm (lam j) (lam j))‖ ≤ La ^ 2) ∧
        (∀ μ ∈ X.Λp ξ, ∃ e : E, e • ξ ∈ X.Λ ∧
          (n' : ℂ) • X.aproj x ξ (X.embV μ) = X.embV (e • ξ)) ∧
        X.fj la ξ ν P x ≠ 0 := by
  have hnot : ∃ ξ, X.IsIso ξ ∧ ∃ ν : X.Ψ → ℝ, ∑ τ, ν τ ≤ c1 ∧
      ∃ x ∈ X.dom, X.fj la ξ ν P x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hP' ⟨hP, fun ξ hξ ν hν x hx => h ξ hξ ν hν x hx⟩
  obtain ⟨ξ, hξ, ν, hν, x, hx, hfx⟩ := hnot
  have hbdd := hP.1
  have hνpos : ∀ τ, 0 ≤ ν τ := _root_.ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra.sign_of_bdd _ _root_.ReciprocityTheory.ChartRestriction.G.FD.moderateCoefficientPositivity_holds hbdd hξ ν hx hfx
  obtain ⟨z0, hz0, hsup⟩ := exists_mem_D1set_sSup_hatN_lt_two_mul _ la P hbdd hξ ν hx hfx
  have hD4 : _root_.ReciprocityTheory.ChartRestriction.G.FD.ShortVectorHypotheses X la P ξ ν c1 w z0 :=
    ⟨hdom, hP, hξ, hc1, hν, ⟨x, hx, hfx⟩, hw, hspr, hχ, hz0, hsup⟩
  refine ⟨ξ, ν, hξ, hν, hνpos, ⟨z0, hD4⟩, ?_⟩
  exact (_root_.fd_point_assembly _root_.ReciprocityTheory.ChartRestriction.G.FD.shortVectorBound _root_.ReciprocityTheory.ChartRestriction.G.FD.orthonormalFlagTranslate_holds _root_.ReciprocityTheory.ChartRestriction.G.FD.orthonormalChartNormControl_holds (_root_.fd_fj_near_sup _root_.ReciprocityTheory.ChartRestriction.G.FD.holomorphic_periodicity_extension _root_.ReciprocityTheory.ChartRestriction.G.FD.m3bNorm_holds _root_.ReciprocityTheory.ChartRestriction.G.FD.moderateCoefficientPositivity_holds) _root_.ReciprocityTheory.ChartRestriction.G.FD.schwarzLemmaBall_holds
    (_root_.ReciprocityTheory.ChartRestriction.G.FD.orthonormalShortVectorBound_of _root_.ReciprocityTheory.ChartRestriction.G.FD.shortVectorBound _root_.GlobalTheory.CMTransference.cmApproximation_transference) _root_.ReciprocityTheory.ChartRestriction.G.FD.isotropicCoefficientSplitting_holds _root_.ReciprocityTheory.ChartRestriction.G.FD.noShortVectorLowerBound_holds
    (_root_.fd_unip_move _root_.ReciprocityTheory.ChartRestriction.G.FD.shortVectorBound _root_.ReciprocityTheory.ChartRestriction.G.FD.unitaryComplementMove _root_.ReciprocityTheory.ChartRestriction.G.FD.unipotent_majorant_bound _root_.ReciprocityTheory.ChartRestriction.G.FD.isotropicCoefficientSplitting_holds _root_.ReciprocityTheory.ChartRestriction.G.FD.noShortVectorLowerBound_holds)) r X la P ξ ν c1 w z0 hD4 hr
end _root_.GlobalTheory.FJDetect
end GlobalTheory.FJDetect
