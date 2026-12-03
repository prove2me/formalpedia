-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.extF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:07:22.112301+00:00
-- url     : https://prove2.me/submissions/644074f5-9a93-416c-8cb8-2058404618f6

import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Definitions.hex_6c.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPf
import Theorems.hex_ef.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_local_ext
import Theorems.hex_12.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_dense_cell
import Theorems.hex_e3.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_cont
import Theorems.hex_37.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_cell_rmul
import Theorems.hex_64.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_cpt_cell
import Theorems.hex_e2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_luData_of
import Theorems.hex_c8.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_poincareLift_borel_equivariant
import Theorems.hex_4f.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_poincareLift_on_chart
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
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom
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



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
  ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
open scoped ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution (hLU : LUStatement (E := E)) (hM : FrameMeasStatement (E := E)) :
    ExtFStatement (E := E) := by
  intro r X x0 hx0 la F hF hL2
  obtain ⟨D⟩ := luData_of hLU X x0 hx0
  have hloc := fun (x : Frame X.Ψ r) (hx : x ∈ X.dom) => local_ext D la F hM hx0 hF hL2 hx
  choose ρ hρ hsub U hU hUeq using hloc
  classical

  have hagree : ∀ x (hx : x ∈ X.dom) y (hy : y ∈ X.dom) w, w ∈ ball (chartE X x) (ρ x hx) →
      w ∈ ball (chartE X y) (ρ y hy) → U x hx w = U y hy w := by
    intro x hx y hy w hwx hwy
    set T := ball (chartE X x) (ρ x hx) ∩ ball (chartE X y) (ρ y hy) with hT
    set s := T ∩ {w | D.Δ ((chartE X).symm w) ≠ 0} with hs
    have hTo : IsOpen T := isOpen_ball.inter isOpen_ball
    have heq : Set.EqOn (U x hx) (U y hy) s := by
      intro w' hw'
      have h1 := hUeq x hx ((chartE X).symm w') (by simpa using hw'.1.1) hw'.2
      have h2 := hUeq y hy ((chartE X).symm w') (by simpa using hw'.1.2) hw'.2
      simp only [ContinuousLinearEquiv.apply_symm_apply] at h1 h2
      rw [h1, h2]
    have hcl : T ⊆ closure s := by
      intro w' hw'
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨δ0, hδ0, hb0⟩ := Metric.isOpen_iff.mp hTo w' hw'
      have hz : (chartE X).symm w' ∈ X.dom :=
        hsub x hx _ (by simpa using ball_subset_closedBall hw'.1)
      set κ := ‖((chartE X) : Frame X.Ψ r →L[ℂ] V (Module.finrank ℂ (Frame X.Ψ r)))‖ + 1 with hκ
      have hκ0 : 0 < κ := by positivity
      obtain ⟨y', hy', hΔ'⟩ := D.dense _ hz (min δ δ0 / κ) (by positivity)
      have hd : dist w' (chartE X y') < min δ δ0 := by
        have h1 : dist w' (chartE X y') = ‖(chartE X) ((chartE X).symm w' - y')‖ := by
          rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, dist_eq_norm]
        rw [h1]
        calc ‖(chartE X) ((chartE X).symm w' - y')‖
            ≤ ‖((chartE X) : Frame X.Ψ r →L[ℂ] V (Module.finrank ℂ (Frame X.Ψ r)))‖ *
                ‖(chartE X).symm w' - y'‖ :=
              ((chartE X) : Frame X.Ψ r →L[ℂ] V (Module.finrank ℂ (Frame X.Ψ r))).le_opNorm _
          _ ≤ ‖((chartE X) : Frame X.Ψ r →L[ℂ] V (Module.finrank ℂ (Frame X.Ψ r)))‖ *
                (min δ δ0 / κ) := by
              gcongr
              rw [← dist_eq_norm, dist_comm]
              exact (mem_ball.mp hy').le
          _ < κ * (min δ δ0 / κ) := by
              gcongr
              rw [hκ]; linarith
          _ = min δ δ0 := by field_simp
      refine ⟨chartE X y', ⟨hb0 (mem_ball.mpr (by rw [dist_comm]; exact lt_of_lt_of_le hd (min_le_right _ _))),
        by simpa using hΔ'⟩, lt_of_lt_of_le hd (min_le_left _ _)⟩
    have := Set.EqOn.of_subset_closure heq ((hU x hx).continuousOn.mono Set.inter_subset_left)
      ((hU y hy).continuousOn.mono Set.inter_subset_right) Set.inter_subset_left hcl
    exact this ⟨hwx, hwy⟩
  set P : Frame X.Ψ r → ℂ := fun x => if hx : x ∈ X.dom then U x hx (chartE X x) else 0 with hP

  have hPcell : ∀ y ∈ cell D, P y = P0 D la F y := by
    intro y hy
    rw [hP]
    simp only [dif_pos hy.1]
    exact hUeq y hy.1 y (mem_ball_self (hρ y hy.1)) hy.2

  have hPd : DifferentiableOn ℂ P X.dom := by
    intro x hx
    have hev : P =ᶠ[𝓝 x] (fun y => U x hx (chartE X y)) := by
      have hO : (chartE X) ⁻¹' ball (chartE X x) (ρ x hx) ∈ 𝓝 x :=
        (isOpen_ball.preimage (chartE X).continuous).mem_nhds (mem_ball_self (hρ x hx))
      filter_upwards [hO] with y hy
      have hyd : y ∈ X.dom := hsub x hx y (ball_subset_closedBall hy)
      rw [hP]
      simp only [dif_pos hyd]
      exact (hagree x hx y hyd (chartE X y) hy (mem_ball_self (hρ y hyd))).symm
    have hd : DifferentiableAt ℂ (fun y => U x hx (chartE X y)) x :=
      ((hU x hx).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (hρ x hx)))).comp x
        (chartE X).differentiableAt
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  refine ⟨P, ⟨hPd, fun x hx b hb => ?_⟩, fun z hz => ?_⟩
  · have heq : Set.EqOn (fun x => P (rmul x b)) (fun x => bchar la b * P x) (cell D) := by
      intro y hy
      obtain ⟨h1, -, -⟩ := cell_rmul D hy.1 hy.2 hb
      have hyb : rmul y b ∈ cell D := ⟨OrthogonalFrameDomain.rmul_mem_dom X hy.1 hb, h1⟩
      simp only
      rw [hPcell _ hyb, hPcell _ hy, poincareLift_borel_equivariant D la F hy.1 hb]
    have hc1 : ContinuousOn (fun x => P (rmul x b)) X.dom :=
      hPd.continuousOn.comp (rmul_cont b).continuousOn fun y hy => OrthogonalFrameDomain.rmul_mem_dom X hy hb
    have hc2 : ContinuousOn (fun x => bchar la b * P x) X.dom := continuousOn_const.mul hPd.continuousOn
    exact Set.EqOn.of_subset_closure heq hc1 hc2 (fun y hy => hy.1) (fun y hy => dense_cell D hy) hx
  · obtain ⟨h1, -, -⟩ := cpt_cell D hz
    rw [hPcell _ ⟨hz, h1⟩, poincareLift_on_chart D la F hz]
end ReciprocityTheory.ChartRestriction.G.AR.Up
