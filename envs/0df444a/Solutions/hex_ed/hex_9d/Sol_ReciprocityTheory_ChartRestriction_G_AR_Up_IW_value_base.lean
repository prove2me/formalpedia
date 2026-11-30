-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.value_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:23:59.88913+00:00
-- url     : https://prove2.me/submissions/c35c857b-5c56-493e-afc8-52fd01580eef

import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_d8.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfN
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_09.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_comp_cpt_diffOn
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_27.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_psie_cdAt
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
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
theorem _root_.solution (hV : VanishAtSStatement (E := E)) (x0 : Frame X.Ψ r) (ho : IsOrth X x0)
    (Xa : ArchInM X) (Fl : FlatM X Xa) (ψ : Frame X.Ψ r → ℝ)
    (hψs : ContDiffOn ℝ ∞ (fun z => ψ (cpt X x0 z)) (OmF X x0)) (bb : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hball : closedBall (0 : V (nd X)) (2 * ε) ⊆ OmF X x0) (F : V (nd X) → ℂ)
    (hFd : DifferentiableOn ℂ F (OmF X x0))
    (hI : ∫⁻ y in OmF X x0, ENNReal.ofReal (‖HE.cut ε hε y - F y‖ ^ 2 *
          Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb y) *
          HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y ^ (-(nd X : ℝ))) < ⊤)
    (P : Frame X.Ψ r → ℂ) (hPF : ∀ z ∈ OmF X x0, P (cpt X x0 z) = F z)
    (hw : Fl.w0 x0 ≠ 0) (hs0 : ∀ k, Fl.s k x0 = 0)
    (hdet : (fderiv ℂ (fun z => sig X Fl.w0 Fl.s (cpt X x0 z)) 0).det ≠ 0) : P x0 = 1 := by
  have hn : 0 < nd X := by have := Xa.n_ge; omega
  have h0 : cpt X x0 0 ∈ X.dom := hball (mem_closedBall_self (by linarith))
  have hx0 : x0 ∈ X.dom := by rwa [cpt_zero] at h0
  have hsub2 : closedBall (0 : V (nd X)) ε ⊆ OmF X x0 :=
    fun z hz => hball (closedBall_subset_closedBall (by linarith) hz)
  have hsub : ball (0 : V (nd X)) ε ⊆ OmF X x0 := fun z hz => hsub2 (ball_subset_closedBall hz)
  have hu : DifferentiableOn ℂ (fun z => (fun x => P x - 1) (cpt X x0 z)) (ball 0 ε) :=
    ((hFd.mono hsub).sub_const 1).congr fun z hz => by
      show P (cpt X x0 z) - 1 = F z - 1
      rw [hPF z (hsub hz)]
  have hsd : ∀ k, DifferentiableOn ℂ (fun z => Fl.s k (cpt X x0 z)) (ball 0 ε) :=
    fun k => (comp_cpt_diffOn X (Fl.s_van k).1.1.1.1 x0).mono hsub
  have hwd : DifferentiableOn ℂ (fun z => Fl.w0 (cpt X x0 z)) (ball 0 ε) :=
    (comp_cpt_diffOn X Fl.weightForm_vanishes.1.1.1.1 x0).mono hsub
  have hcont : ContinuousOn (psie X x0 Xa.Fp Xa.L ψ bb) (closedBall 0 ε) := fun z hz =>
    (psie_cdAt X x0 ho Xa.Fp Xa.L ψ hψs bb (hsub2 hz)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V (nd X)) ε).bddAbove_image hcont
  have hmeasB : MeasurableSet (ball (0 : V (nd X)) ε) := measurableSet_ball
  have hint : ∫⁻ z in ball (0 : V (nd X)) ε, ENNReal.ofReal (‖(fun x => P x - 1) (cpt X x0 z)‖ ^ 2 *
      (∑ k, ‖Fl.s k (cpt X x0 z)‖ ^ 2) ^ (-(nd X : ℝ))) < ⊤ := by
    have hfin : ∫⁻ y in OmF X x0, ENNReal.ofReal (Real.exp M) *
        ENNReal.ofReal (‖HE.cut ε hε y - F y‖ ^ 2 * Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb y) *
          HE.nsq (fun k z => Fl.s k (cpt X x0 z)) y ^ (-(nd X : ℝ))) < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
    refine lt_of_le_of_lt ?_ hfin
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hmeasB] with z hz
    have hzc : z ∈ closedBall (0 : V (nd X)) ε := ball_subset_closedBall hz
    have hcut : HE.cut ε hε z = 1 := by
      unfold HE.cut
      rw [(HE.bumpE ε hε).one_of_mem_closedBall hzc]
      simp
    have hnsq : HE.nsq (fun k z => Fl.s k (cpt X x0 z)) z = ∑ k, ‖Fl.s k (cpt X x0 z)‖ ^ 2 := by
      unfold HE.nsq
      simp [Complex.normSq_eq_norm_sq]
    have hpe : 1 ≤ Real.exp M * Real.exp (-psie X x0 Xa.Fp Xa.L ψ bb z) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have := hM ⟨z, hzc, rfl⟩
      linarith
    beta_reduce
    rw [hcut, hnsq, hPF z (hsub hz), ← ENNReal.ofReal_mul (Real.exp_pos _).le, norm_sub_rev (1 : ℂ) (F z)]
    apply ENNReal.ofReal_le_ofReal
    have hN : 0 ≤ (∑ k, ‖Fl.s k (cpt X x0 z)‖ ^ 2) ^ (-(nd X : ℝ)) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _
    have hA : 0 ≤ ‖F z - 1‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpe (mul_nonneg hA hN)]
  have key := hV r X x0 hn ho hx0 (fun x => P x - 1) Fl.w0 Fl.s ε hε hu hsd hwd hw hs0 hdet hint
  simpa [sub_eq_zero] using key
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
