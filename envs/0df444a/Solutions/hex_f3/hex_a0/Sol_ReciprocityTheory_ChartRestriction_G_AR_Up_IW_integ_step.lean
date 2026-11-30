-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.integ_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:37.511795+00:00
-- url     : https://prove2.me/submissions/20ae9d2b-951d-49f9-bcc9-84d3fa4ddba8

import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Definitions.hex_cd.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfL
import Definitions.hex_f6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPf
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Theorems.hex_67.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_rhoF_cont
import Theorems.hex_4c.hex_6d.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_nfac_pos__d90924d5d330
import Theorems.hex_cd.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_rhoF_eq
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_f6.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_norm_le
import Theorems.hex_71.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_zero
import Theorems.hex_7c.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_nonneg
import Theorems.hex_f4.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_sq_le_two
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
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
import Theorems.hex_a8.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalChartBounds_nsq_nonneg
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
theorem _root_.solution (x0 : Frame X.Ψ r) (ho : IsOrth X x0) (Xa : ArchInM X) (Fl : FlatM X Xa)
    (ψ : Frame X.Ψ r → ℝ) (hψs : ContDiffOn ℝ ∞ (fun z => ψ (cpt X x0 z)) (OmF X x0)) (bb : ℝ)
    (ε : ℝ) (hε : 0 < ε) (hball : closedBall (0 : V (nd X)) (2 * ε) ⊆ OmF X x0)
    (hnull : volume {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} = 0)
    (F : V (nd X) → ℂ)
    (hI : ∫⁻ y in OmF X x0, ENNReal.ofReal (‖HE.cut ε hε y - F y‖ ^ 2 *
          Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb y) *
          HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y ^ (-(nd X : ℝ))) < ⊤) :
    ∫⁻ z in OmF X x0, ENNReal.ofReal (‖F z‖ ^ 2 * rhoF X x0 Xa.Fp ψ bb z) < ⊤ := by
  have hO := ExF.isOpen_OmF X x0

  have hCk : ∀ k, ∃ C : ℝ, ∀ x ∈ X.dom, X.pnorm Xa.L (Fl.s k) x ≤ C := fun k => (Fl.s_van k).1.1.2
  choose C hC using hCk
  set Ks : ℝ := 1 + ∑ k, C k ^ 2 with hKs
  have hKs1 : 1 ≤ Ks := by rw [hKs]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (C k)]
  have hpn : ∀ x ∈ X.dom, ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 ≤ Ks := by
    intro x hx
    have : ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 ≤ ∑ k, C k ^ 2 := Finset.sum_le_sum fun k _ => by
      have h0 : 0 ≤ X.pnorm Xa.L (Fl.s k) x := mul_nonneg (norm_nonneg _) (nfac_pos' X _ hx).le
      exact pow_le_pow_left₀ h0 (hC k x hx) 2
    linarith

  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V (nd X)) (2 * ε)).exists_bound_of_continuousOn
    ((rhoF_cont X x0 ho Xa.Fp ψ hψs bb).mono hball)

  have hpt : ∀ᵐ z ∂(volume.restrict (OmF X x0)), ENNReal.ofReal (‖F z‖ ^ 2 * rhoF X x0 Xa.Fp ψ bb z) ≤
      (closedBall (0 : V (nd X)) (2 * ε)).indicator (fun _ => ENNReal.ofReal (2 * |B|)) z +
        ENNReal.ofReal (2 * Ks ^ (nd X : ℝ)) * ENNReal.ofReal (‖HE.cut ε hε z - F z‖ ^ 2 *
          Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb z) *
          HE.nsq (fun k z => Fl.s k (cpt X x0 z)) z ^ (-(nd X : ℝ))) := by
    rw [ae_restrict_iff' hO.measurableSet]
    have hnull' : ∀ᵐ z ∂(volume : Measure (V (nd X))),
        z ∉ {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} :=
      measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [hnull'] with z hz0 hz
    have hN : 0 < HE.nsq (fun k z => Fl.s k (cpt X x0 z)) z := by
      rcases (HE.nsq_nonneg _ z).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨hz, h.symm⟩ hz0
    have hx : cpt X x0 z ∈ X.dom := hz
    have hrho := rhoF_eq X x0 Xa.Fp Xa.L ψ bb Fl.s hz hN
    set A := Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb z) * HE.nsq (fun k z => Fl.s k (cpt X x0 z)) z ^ (-(nd X : ℝ)) with hAdef
    have hA : 0 ≤ A := by positivity
    have hP := hpn _ hx
    have hP0 : 0 ≤ ∑ k, X.pnorm Xa.L (Fl.s k) (cpt X x0 z) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hrho_le : rhoF X x0 Xa.Fp ψ bb z ≤ A * Ks ^ (nd X : ℝ) := by
      rw [hrho]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP0 hP (Nat.cast_nonneg _)) hA
    have hrho0 : 0 ≤ rhoF X x0 Xa.Fp ψ bb z := (Real.exp_pos _).le
    have hsq := HE.sq_le_two (HE.cut ε hε z) (F z)
    have hc1 := HE.cut_norm_le ε hε z

    have hsplit : ‖F z‖ ^ 2 * rhoF X x0 Xa.Fp ψ bb z ≤ 2 * ‖HE.cut ε hε z‖ ^ 2 * rhoF X x0 Xa.Fp ψ bb z +
        2 * Ks ^ (nd X : ℝ) * (‖HE.cut ε hε z - F z‖ ^ 2 * A) := by
      have h1 := mul_le_mul_of_nonneg_right hsq hrho0
      have h2 : 2 * ‖HE.cut ε hε z - F z‖ ^ 2 * rhoF X x0 Xa.Fp ψ bb z ≤
          2 * ‖HE.cut ε hε z - F z‖ ^ 2 * (A * Ks ^ (nd X : ℝ)) :=
        mul_le_mul_of_nonneg_left hrho_le (by positivity)
      nlinarith
    have hfirst : ENNReal.ofReal (2 * ‖HE.cut ε hε z‖ ^ 2 * rhoF X x0 Xa.Fp ψ bb z) ≤
        (closedBall (0 : V (nd X)) (2 * ε)).indicator (fun _ => ENNReal.ofReal (2 * |B|)) z := by
      by_cases hzb : z ∈ closedBall (0 : V (nd X)) (2 * ε)
      · rw [Set.indicator_of_mem hzb]
        apply ENNReal.ofReal_le_ofReal
        have hBz := hB z hzb
        rw [Real.norm_of_nonneg hrho0] at hBz
        have : ‖HE.cut ε hε z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (HE.cut ε hε z)]
        have hB0 : rhoF X x0 Xa.Fp ψ bb z ≤ |B| := hBz.trans (le_abs_self B)
        nlinarith
      · have hcz : HE.cut ε hε z = 0 := HE.cut_zero ε hε (by
          rw [mem_closedBall, dist_zero_right, not_le] at hzb; exact hzb.le)
        rw [hcz]
        simp
    calc ENNReal.ofReal (‖F z‖ ^ 2 * rhoF X x0 Xa.Fp ψ bb z)
        ≤ ENNReal.ofReal (2 * ‖HE.cut ε hε z‖ ^ 2 * rhoF X x0 Xa.Fp ψ bb z +
          2 * Ks ^ (nd X : ℝ) * (‖HE.cut ε hε z - F z‖ ^ 2 * A)) := ENNReal.ofReal_le_ofReal hsplit
      _ = ENNReal.ofReal (2 * ‖HE.cut ε hε z‖ ^ 2 * rhoF X x0 Xa.Fp ψ bb z) +
          ENNReal.ofReal (2 * Ks ^ (nd X : ℝ)) * ENNReal.ofReal (‖HE.cut ε hε z - F z‖ ^ 2 * A) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 2 * Ks ^ (nd X : ℝ)) (by positivity)]
      _ ≤ _ := by
        have hAeq : ‖HE.cut ε hε z - F z‖ ^ 2 * A = ‖HE.cut ε hε z - F z‖ ^ 2 *
            Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb z) *
            HE.nsq (fun k z => Fl.s k (cpt X x0 z)) z ^ (-(nd X : ℝ)) := by
          rw [hAdef]; ring
        rw [hAeq]
        exact add_le_add hfirst le_rfl
  calc ∫⁻ z in OmF X x0, ENNReal.ofReal (‖F z‖ ^ 2 * rhoF X x0 Xa.Fp ψ bb z)
      ≤ ∫⁻ z in OmF X x0, ((closedBall (0 : V (nd X)) (2 * ε)).indicator
          (fun _ => ENNReal.ofReal (2 * |B|)) z + ENNReal.ofReal (2 * Ks ^ (nd X : ℝ)) *
          ENNReal.ofReal (‖HE.cut ε hε z - F z‖ ^ 2 * Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb z) *
            HE.nsq (fun k z => Fl.s k (cpt X x0 z)) z ^ (-(nd X : ℝ)))) := lintegral_mono_ae hpt
    _ = (∫⁻ z in OmF X x0, (closedBall (0 : V (nd X)) (2 * ε)).indicator
          (fun _ => ENNReal.ofReal (2 * |B|)) z) + ENNReal.ofReal (2 * Ks ^ (nd X : ℝ)) *
          ∫⁻ z in OmF X x0, ENNReal.ofReal (‖HE.cut ε hε z - F z‖ ^ 2 *
            Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb z) *
            HE.nsq (fun k z => Fl.s k (cpt X x0 z)) z ^ (-(nd X : ℝ))) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_closedBall),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI⟩
        refine (setLIntegral_le_lintegral _ _).trans_lt ?_
        rw [lintegral_indicator_const measurableSet_closedBall]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
