-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_derivative_above_origin_slope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T12:56:41.583312+00:00
-- url     : https://prove2.me/submissions/dfee2a60-4359-4652-8b3f-7c457aed4c80

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Grey_branching_derivative_at_positive_parameter
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hM : FiniteLargeJumpFirstMoment T) (ρ : ℝ)
    (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal))
    (r : ℝ) (hr : 0 < r) :
    ρ ≤ deriv (fun v : ℝ => Mechanism.psi T v.toNNReal) r := by
  let ψ := fun v : ℝ => Mechanism.psi T v.toNNReal
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hc := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
  have hs : Tendsto (fun θ : Time => Mechanism.psi T θ / (θ : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds ρ) := by
    apply EReal.tendsto_coe.mp
    simpa only [HasRightSlope,h0,EReal.coe_zero,sub_zero,EReal.coe_div] using hρ
  have hrT : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr
  have hb : ∀ᶠ θ : Time in nhdsWithin (0 : Time) (Ioi 0), Mechanism.psi T θ / (θ : ℝ) ≤ ψ r / r := by
    filter_upwards [Ioo_mem_nhdsGT hrT] with θ hθ
    have hθ0 : 0 < (θ : ℝ) := by exact_mod_cast hθ.1
    have hθr : (θ : ℝ) < r := by
      have hh : (θ : ℝ) < (r.toNNReal : ℝ) := by exact_mod_cast hθ.2
      simpa only [Real.coe_toNNReal _ hr.le] using hh
    have h := hc.secant_mono_aux2 (x := (0 : ℝ)) (y := (θ : ℝ)) (z := r)
      (by simp) hr.le hθ0 hθr
    simpa only [ψ,Real.toNNReal_coe,Real.toNNReal_zero,h0,sub_zero] using h
  have h₁ := le_of_tendsto hs hb
  have hDiff := (Kyprianou.Ch10.Grey.branching_derivative_at_positive_parameter T hM r.toNNReal hrT).2.differentiableAt
  have hrD : DifferentiableAt ℝ ψ r := by
    simpa only [ψ,Real.coe_toNNReal _ hr.le] using hDiff
  have h₂ := hc.slope_le_deriv (x := (0 : ℝ)) (y := r) (by simp) hr.le hr hrD
  exact h₁.trans (by simpa [slope,ψ,h0,div_eq_mul_inv,mul_comm] using h₂)
