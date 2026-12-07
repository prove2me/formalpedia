-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_jump_secants_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:27:24.208976+00:00
-- url     : https://prove2.me/submissions/e08e273e-aa79-4c57-94eb-71d64306db36

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

private theorem compensated_exp_quadratic (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - 1 + x ∧ Real.exp (-x) - 1 + x ≤ x^2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-x)],?_⟩
  let f : ℝ → ℝ := fun y => y^2/2 - (Real.exp (-y) - 1 + y)
  let d : ℝ → ℝ := fun y => y + Real.exp (-y) - 1
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc 0 x)
    · exact (by dsimp [f]; fun_prop : Continuous f).continuousOn
    · rw [interior_Icc]
      intro y hy
      have h1 := ((hasDerivAt_id y).pow 2).div_const 2
      have h2 := (((hasDerivAt_id y).neg.exp).sub_const 1).add (hasDerivAt_id y)
      have hh := h1.sub h2
      apply hh.hasDerivWithinAt.congr_deriv
      simp [d,Pi.neg_apply]
      ring
    · rw [interior_Icc]
      intro y hy
      dsimp [d]
      linarith [Real.add_one_le_exp (-y)]
  have h := hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simp only [f, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, neg_zero, Real.exp_zero,
    sub_self, add_zero] at h
  linarith

/-- The normalized compensated small-jump term has a quadratic spatial
envelope tending to zero. For the uncompensated large-jump term its
negative is bounded by the jump size and converges to that size. -/
theorem solution (z : Time) :
    (z < 1 → ∀ θ : Time, 0 < θ →
      0 ≤ Mechanism.jumpIntegrand θ z / (θ : ℝ) ∧
        Mechanism.jumpIntegrand θ z / (θ : ℝ) ≤ (θ : ℝ) * (z : ℝ)^2 / 2) ∧
    (∀ θ : Time, 0 < θ →
      0 ≤ (1 - Real.exp (-((θ : ℝ) * (z : ℝ)))) / (θ : ℝ) ∧
        (1 - Real.exp (-((θ : ℝ) * (z : ℝ)))) / (θ : ℝ) ≤ (z : ℝ)) ∧
    Tendsto (fun θ : Time => (1 - Real.exp (-((θ : ℝ) * (z : ℝ)))) / (θ : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (z : ℝ)) := by
  refine ⟨?_,?_,?_⟩
  · intro hz θ hθ
    have hθ' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
    have h := compensated_exp_quadratic ((θ : ℝ)*(z : ℝ))
      (mul_nonneg hθ'.le z.coe_nonneg)
    rw [Mechanism.jumpIntegrand, neg_mul, if_pos hz]
    refine ⟨div_nonneg h.1 hθ'.le, (div_le_iff₀ hθ').mpr ?_⟩
    exact h.2.trans_eq (by ring)
  · intro θ hθ
    have hθ' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
    have hp := mul_nonneg hθ'.le z.coe_nonneg
    refine ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)))
      hθ'.le, (div_le_iff₀ hθ').mpr ?_⟩
    linarith [Real.add_one_le_exp (-((θ : ℝ)*(z : ℝ)))]
  · let f := fun r : ℝ => 1 - Real.exp (-(r * (z : ℝ)))
    have hh := (((hasDerivAt_id (0 : ℝ)).mul_const (z : ℝ)).neg.exp).const_sub 1
    have hD : HasDerivAt f (z : ℝ) 0 := by
      simpa [f,Pi.neg_apply] using hh
    have hr : Tendsto (fun r : ℝ => (1 - Real.exp (-(r * (z : ℝ)))) / r)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (z : ℝ)) := by
      simpa [f,smul_eq_mul,div_eq_mul_inv,mul_comm] using hD.tendsto_slope_zero_right
    have hθ : Tendsto (fun t : Time => (t : ℝ)) (nhdsWithin (0 : Time) (Ioi 0))
        (nhdsWithin (0 : ℝ) (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [NNReal.coe_zero] using
          (NNReal.continuous_coe.continuousAt (x := (0 : Time))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0)] with θ hθ
        exact NNReal.coe_lt_coe.mpr (show (0 : Time) < θ from hθ)
    exact hr.comp hθ
