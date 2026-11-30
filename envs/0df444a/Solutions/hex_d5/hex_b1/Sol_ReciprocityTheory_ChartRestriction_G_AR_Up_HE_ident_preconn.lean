-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.ident_preconn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:23:59.880369+00:00
-- url     : https://prove2.me/submissions/24efb8da-2f31-4768-be8f-88a3f5935d7f

import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
import Definitions.hex_4f.hex_a9.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ImportsAlt
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
private theorem eq_zero_on_ball_of_eventuallyEq_zero {F : V n → ℂ} {w : V n} {ρ : ℝ}
    (hF : DifferentiableOn ℂ F (ball w ρ)) (h0 : F =ᶠ[𝓝 w] 0) :
    ∀ y ∈ ball w ρ, F y = 0 := by
  intro y hy
  by_cases hyw : y = w
  · subst hyw
    exact h0.self_of_nhds
  have hρ : 0 < ρ := pos_of_mem_ball hy
  have hd : 0 < ‖y - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hyw)
  have hyd : ‖y - w‖ < ρ := by rw [← dist_eq_norm]; exact hy
  have hmaps : Set.MapsTo (fun t : ℂ => w + t • (y - w)) (ball (0 : ℂ) (ρ / ‖y - w‖)) (ball w ρ) := by
    intro t ht
    rw [mem_ball, dist_zero_right, lt_div_iff₀ hd] at ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact ht
  have hLd : Differentiable ℂ (fun t : ℂ => w + t • (y - w)) := by fun_prop
  have hg : DifferentiableOn ℂ (fun t : ℂ => F (w + t • (y - w))) (ball (0 : ℂ) (ρ / ‖y - w‖)) :=
    hF.comp hLd.differentiableOn hmaps
  have hT : Filter.Tendsto (fun t : ℂ => w + t • (y - w)) (𝓝 0) (𝓝 w) := by
    have h := hLd.continuous.tendsto 0
    rwa [zero_smul, add_zero] at h
  have hg0 : (fun t : ℂ => F (w + t • (y - w))) =ᶠ[𝓝 0] 0 := h0.comp_tendsto hT
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (ρ / ‖y - w‖) := by
    rw [mem_ball, dist_zero_right, norm_one, lt_div_iff₀ hd, one_mul]
    exact hyd
  have h2 := (hg.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) _).isPreconnected (mem_ball_self (div_pos hρ hd)) hg0 h1
  simpa using h2
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (hU : IsOpen U) (hc : IsPreconnected U) {F : V n → ℂ}
    (hF : DifferentiableOn ℂ F U) {a : V n} (ha : a ∈ U) (h0 : F =ᶠ[𝓝 a] 0) : Set.EqOn F 0 U := by
  have hS : IsOpen {z : V n | F =ᶠ[𝓝 z] 0} := isOpen_setOf_eventually_nhds
  have hcl : closure {z : V n | F =ᶠ[𝓝 z] 0} ∩ U ⊆ {z : V n | F =ᶠ[𝓝 z] 0} := by
    rintro z ⟨hzc, hzU⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hzU
    obtain ⟨w, hwS, hzw⟩ := Metric.mem_closure_iff.1 hzc (r / 2) (half_pos hr)
    have hsub : ball w (r / 2) ⊆ U := by
      intro y hy
      apply hrU
      rw [mem_ball] at hy ⊢
      calc dist y z ≤ dist y w + dist w z := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by rw [dist_comm w z]; exact add_lt_add hy hzw
        _ = r := add_halves r
    have hzb : z ∈ ball w (r / 2) := by rw [mem_ball]; exact hzw
    have hw0 : F =ᶠ[𝓝 w] 0 := hwS
    show F =ᶠ[𝓝 z] 0
    exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hzb)
      (fun y hy => eq_zero_on_ball_of_eventuallyEq_zero (hF.mono hsub) hw0 y hy)
  have hUS := hc.subset_of_closure_inter_subset hS ⟨a, ha, h0⟩ hcl
  intro z hz
  have h' : F =ᶠ[𝓝 z] 0 := hUS hz
  exact h'.self_of_nhds
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
