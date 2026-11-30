-- Prove2me | solution 1 for continuous_dMix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:26:09.143084+00:00
-- url     : https://prove2.me/submissions/9a13efaf-bf74-42f9-81c4-6225d574cdcd

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous (dMix G r) := by
  have h1 : ContinuousOn (deriv G) (ball 0 1) := (hG.deriv isOpen_ball).continuousOn
  have h2 : ContinuousOn (deriv (deriv G)) (ball 0 1) :=
    ((hG.deriv isOpen_ball).deriv isOpen_ball).continuousOn
  have hγ : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
  unfold dMix
  have := h1.comp_continuous hγ (circ_mem_ball hr)
  have := h2.comp_continuous hγ (circ_mem_ball hr)
  fun_prop
