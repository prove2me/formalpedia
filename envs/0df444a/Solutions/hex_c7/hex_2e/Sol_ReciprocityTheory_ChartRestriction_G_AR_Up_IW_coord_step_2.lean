-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.coord_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T06:32:49.517084+00:00
-- url     : https://prove2.me/submissions/e5235002-0efb-4be4-95a3-c890bca66af4

import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Definitions.hex_cd.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfL
import Definitions.hex_f6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPf
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Theorems.hex_91.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_nonneg
import Theorems.hex_5b.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_levi
import Theorems.hex_f8.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_smooth
import Theorems.hex_cd.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_eF_compact
import Theorems.hex_27.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_psie_cdAt
import Theorems.hex_3c.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_psie_levi
import Theorems.hex_62.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_coord_data
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_21.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_coord_ne_of_det
import Theorems.hex_43.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hgn_of
import Theorems.hex_b2.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_interp_euclid
import Theorems.hex_bb.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_iso_zero
import Theorems.hex_da.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_levi_unif
import Theorems.hex_02.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_zeros_null
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_09.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_comp_cpt_diffOn
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_4a.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_cpt_cdAt
import Theorems.hex_f2.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_sig_cpt_diffAt
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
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
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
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
theorem _root_.solution (hLU : LUStatement (E := E)) (hC : OmFConnStatement (E := E)) (Xa : ArchInM X)
    (Fl : FlatM X Xa) (ψ : Frame X.Ψ r → ℝ) (x0 : Frame X.Ψ r) (ho : IsOrth X x0)
    (hψs : ContDiffOn ℝ ∞ (fun z => ψ (cpt X x0 z)) (OmF X x0)) (bb m : ℝ) (hbb : 0 < bb) (hbm : bb < m)
    (hmar : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      m * leviRh X x0 z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ)
    (η : ℝ) (hη : 0 < η)
    (hstr : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      2 * η * leviO X x0 (phla X Xa.L) z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ)
    (hLnn : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, 0 ≤ leviO X x0 (phla X Xa.L) z ξ)
    (j : Fin Fl.δ) (b0 : Frame X.Ψ r) (hb0 : b0 ∈ Bor X.Ψ r) (hx : Fl.xs j = rmul x0 b0) :
    ∃ (ε : ℝ) (hε : 0 < ε), closedBall (0 : V (nd X)) (2 * ε) ⊆ OmF X x0 ∧
      (∀ y ∈ closedBall (0 : V (nd X)) (2 * ε), (∀ k, Fl.s k (cpt X x0 y) = 0) → y = 0) ∧
      volume {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} = 0 ∧
      ∃ F : V (nd X) → ℂ, DifferentiableOn ℂ F (OmF X x0) ∧
        ∫⁻ y in OmF X x0, ENNReal.ofReal (‖HE.cut ε hε y - F y‖ ^ 2 *
          Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb y) *
          HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y ^ (-(nd X : ℝ))) < ⊤ := by
  obtain ⟨hw, hs0, hdet⟩ := coord_data X hLU Xa Fl j x0 ho b0 hb0 hx
  have hw0 : X.IsSec Xa.L Fl.w0 := Fl.weightForm_vanishes.1.1.1
  have hs : ∀ k, X.IsSec Xa.L (Fl.s k) := fun k => (Fl.s_van k).1.1.1
  have hx0 := orth_mem_dom X x0 ho
  have hO := ExF.isOpen_OmF X x0
  have h00 := zero_mem_OmF X x0 ho
  have hσd : DifferentiableAt ℂ (fun z => sig X Fl.w0 Fl.s (cpt X x0 z)) 0 :=
    sig_cpt_diffAt X hw0 hs (by rw [cpt_zero]; exact hx0) (by rw [cpt_zero]; exact hw)
  have hσ0 : (fun z => sig X Fl.w0 Fl.s (cpt X x0 z)) 0 = 0 := by
    show WithLp.toLp 2 (fun k => Fl.s k (cpt X x0 0) / Fl.w0 (cpt X x0 0)) = 0
    simp only [cpt_zero, hs0, zero_div]
    rfl
  obtain ⟨δ, hδ, hiso0⟩ := HE.iso_zero hσd.hasFDerivAt hdet hσ0
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hO 0 h00
  have hε : 0 < min (δ / 2) (ρ / 4) := lt_min (by positivity) (by positivity)
  have hε1 := min_le_left (δ / 2) (ρ / 4)
  have hε2 := min_le_right (δ / 2) (ρ / 4)
  have hball : closedBall (0 : V (nd X)) (2 * min (δ / 2) (ρ / 4)) ⊆ OmF X x0 := fun y hy =>
    hρU (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) (by linarith)))
  have hiso : ∀ y ∈ closedBall (0 : V (nd X)) (2 * min (δ / 2) (ρ / 4)),
      (∀ k, Fl.s k (cpt X x0 y) = 0) → y = 0 := by
    intro y hy hsy
    refine hiso0 y (mem_closedBall.2 ((mem_closedBall.1 hy).trans (by linarith))) ?_
    show WithLp.toLp 2 (fun k => Fl.s k (cpt X x0 y) / Fl.w0 (cpt X x0 y)) = 0
    simp only [hsy, zero_div]
    rfl
  obtain ⟨k0, hk0⟩ := HE.coord_ne_of_det (f := fun z => sig X Fl.w0 Fl.s (cpt X x0 z))
    (by have := Xa.n_ge; omega) hdet
  have hsd : ∀ k, DifferentiableOn ℂ (fun z => Fl.s k (cpt X x0 z)) (OmF X x0) :=
    fun k => comp_cpt_diffOn X (hs k).1 x0
  have hk0' : ¬ (fun z => Fl.s k0 (cpt X x0 z)) =ᶠ[𝓝 0] 0 := by
    intro h
    apply hk0
    filter_upwards [h] with z hz
    show Fl.s k0 (cpt X x0 z) / Fl.w0 (cpt X x0 z) = 0
    rw [show Fl.s k0 (cpt X x0 z) = 0 from hz, zero_div]
  have hgn := HE.hgn_of hO (hC r X x0 ho) (hsd k0) h00 hk0'
  have hm : 0 < m := hbb.trans hbm
  have hq : 0 < 1 - bb / m := by rw [sub_pos, div_lt_one hm]; exact hbm
  have hlevi : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      (1 - bb / m) * (leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ) ≤
      (leviV (nd X) (fun w => (psie X x0 Xa.Fp Xa.L ψ bb w : ℂ)) z ξ).re := by
    intro z hz ξ
    rw [psie_levi X x0 ho Xa.Fp Xa.L ψ hψs bb hz ξ]
    have h1 := hmar z hz ξ
    have h2 : bb * leviRh X x0 z ξ ≤ bb / m * (leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ) := by
      have := mul_le_mul_of_nonneg_left h1 (div_nonneg hbb.le hm.le)
      rwa [← mul_assoc, div_mul_cancel₀ _ hm.ne'] at this
    nlinarith
  have hψl : ∀ y ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      0 ≤ (leviV (nd X) (fun w => (psie X x0 Xa.Fp Xa.L ψ bb w : ℂ)) y ξ).re := by
    intro y hy ξ
    refine le_trans ?_ (hlevi y hy ξ)
    have := hstr y hy ξ
    have := hLnn y hy ξ
    exact mul_nonneg hq.le (by nlinarith)
  have hgL : ContDiffOn ℝ ∞ (fun w => phla X Xa.L (cpt X x0 w)) (OmF X x0) :=
    fun z hz => (phla_cpt_cdAt X x0 hz Xa.L).contDiffWithinAt
  obtain ⟨cL, hcL, hcLb⟩ := HE.levi_unif hO hgL (isCompact_closedBall _ _) hball
    (fun z hz ξ hξ => Xa.posL x0 hx0 z (hball hz) ξ hξ)
  have hc : 0 < (1 - bb / m) * (2 * η) * cL := by positivity
  have hpos : ∀ y ∈ closedBall (0 : V (nd X)) (2 * min (δ / 2) (ρ / 4)), ∀ ξ : Fin (nd X) → ℂ,
      (1 - bb / m) * (2 * η) * cL * ∑ j, ‖ξ j‖ ^ 2 ≤
        (leviV (nd X) (fun w => (psie X x0 Xa.Fp Xa.L ψ bb w : ℂ)) y ξ).re := by
    intro y hy ξ
    refine le_trans ?_ (hlevi y (hball hy) ξ)
    have h1 := hcLb y hy ξ
    have h2 := hstr y (hball hy) ξ
    have h3 : (1 - bb / m) * (2 * η) * (cL * ∑ j, ‖ξ j‖ ^ 2) ≤
        (1 - bb / m) * (2 * η * leviO X x0 (phla X Xa.L) y ξ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hq.le
    nlinarith
  obtain ⟨F, hFd, hI⟩ := HE.interp_euclid hO (eF X x0) (eF_smooth X x0 ho) (eF_levi X x0 ho)
    (eF_compact X x0 ho) (fun y hy => eF_nonneg X x0 ho hy) (fun k z => Fl.s k (cpt X x0 z)) hsd k0
    hgn (psie X x0 Xa.Fp Xa.L ψ bb)
    (fun z hz => (psie_cdAt X x0 ho Xa.Fp Xa.L ψ hψs bb hz).contDiffWithinAt) hψl
    (min (δ / 2) (ρ / 4)) hε hball hiso _ hc hpos
  have hnull : volume {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} = 0 := by
    have hsub : {y | y ∈ OmF X x0 ∧ HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y = 0} ⊆
        {y | y ∈ OmF X x0 ∧ Fl.s k0 (cpt X x0 y) = 0} := by
      intro y hy
      refine ⟨hy.1, ?_⟩
      have h0 := hy.2
      unfold HE.nsq at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).1 h0 k0
        (Finset.mem_univ _)
      exact Complex.normSq_eq_zero.1 this
    exact measure_mono_null hsub (HE.zeros_null hO (hsd k0) hgn)
  exact ⟨min (δ / 2) (ρ / 4), hε, hball, hiso, hnull, F, hFd, hI⟩
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
