-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.local_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:46.1911+00:00
-- url     : https://prove2.me/submissions/452420e7-559f-4219-af9e-c72fcdffd309

import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Definitions.hex_6c.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPf
import Theorems.hex_a4.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_lint_transfer
import Theorems.hex_c0.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_poincareLift_differentiableOn
import Theorems.hex_d7.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_poincareLift_locally_squareIntegrable
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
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
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {x0 : Frame X.Ψ r} (D : LUData X x0) (la : Wt X.Ψ r) (F : V (nd X) → ℂ)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
theorem _root_.solution (hM : FrameMeasStatement (E := E)) (hx0 : IsOrth X x0)
    (hF : DifferentiableOn ℂ F (OmF X x0))
    (hL2 : ∀ C : Set (Frame X.Ψ r), IsCompact C → C ⊆ X.dom →
      ∫⁻ z in sat X x0 C, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-phla X la (cpt X x0 z))) ∂muF X x0 < ⊤)
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    ∃ ρ > 0, (∀ y, chartE X y ∈ closedBall (chartE X x) ρ → y ∈ X.dom) ∧
      ∃ U : V (Module.finrank ℂ (Frame X.Ψ r)) → ℂ, DifferentiableOn ℂ U (ball (chartE X x) ρ) ∧
        ∀ y, chartE X y ∈ ball (chartE X x) ρ → D.Δ y ≠ 0 → U (chartE X y) = P0 D la F y := by
  have hO : IsOpen ((chartE X).symm ⁻¹' X.dom) :=
    (FourierCoefficientDomain.isOpen_dom X).preimage (chartE X).symm.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (chartE X x) (by simpa using hx)
  have hsub : ∀ y, chartE X y ∈ closedBall (chartE X x) (ε / 2) → y ∈ X.dom := fun y hy => by
    have := hball (closedBall_subset_ball (by linarith) hy)
    simpa using this
  refine ⟨ε / 2, by positivity, hsub, ?_⟩
  have hC : IsCompact ((chartE X) ⁻¹' closedBall (chartE X x) (ε / 2)) :=
    (chartE X).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hCd : (chartE X) ⁻¹' closedBall (chartE X x) (ε / 2) ⊆ X.dom := fun y hy => hsub y hy
  have hint := poincareLift_locally_squareIntegrable D la F hM hx0 hF hL2 hC hCd
  obtain ⟨c, hc, htr⟩ := lint_transfer X (closedBall (chartE X x) (ε / 2))
    (fun w => ENNReal.ofReal (‖P0 D la F ((chartE X).symm w)‖ ^ 2))
  have hfin : ∫⁻ w in ball (chartE X x) (ε / 2) \ {w | D.Δ ((chartE X).symm w) = 0},
      ENNReal.ofReal (‖P0 D la F ((chartE X).symm w)‖ ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_set (Set.sdiff_subset.trans ball_subset_closedBall)) ?_
    rw [htr]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact ENNReal.mul_lt_top hc hint
  have hΔd : DifferentiableOn ℂ (fun w => D.Δ ((chartE X).symm w)) (ball (chartE X x) (ε / 2)) :=
    (D.hΔ.comp (chartE X).symm.differentiable).differentiableOn
  have hud : DifferentiableOn ℂ (fun w => P0 D la F ((chartE X).symm w))
      (ball (chartE X x) (ε / 2) \ {w | D.Δ ((chartE X).symm w) = 0}) := by
    refine (poincareLift_differentiableOn D la F hF).comp (chartE X).symm.differentiable.differentiableOn fun w hw => ?_
    refine ⟨hsub _ ?_, hw.2⟩
    simpa using ball_subset_closedBall hw.1
  obtain ⟨U, hU, hUe⟩ := ReciprocityTheory.L2DbarEstimates.ext _ (chartE X x) (ε / 2) _ _ hΔd hud hfin
  refine ⟨U, hU, fun y hy hΔ => ?_⟩
  have := hUe ⟨hy, by simpa using hΔ⟩
  simpa using this
end ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
