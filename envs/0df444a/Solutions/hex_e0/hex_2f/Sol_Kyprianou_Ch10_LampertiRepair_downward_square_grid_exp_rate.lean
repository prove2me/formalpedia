-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.downward_square_grid_exp_rate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:27:46.230237+00:00
-- url     : https://prove2.me/submissions/5ba684e2-56cc-400f-ad26-7c7fc6740587

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution (d K : ℝ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((((n+1)^2+1 : ℕ)) : Mass) *
      ENNReal.ofReal (Real.exp (K-d*((n : ℝ)+1)))) atTop (𝓝 0) := by
  let r (n : ℕ) := (n : ℝ)+1
  let p (n : ℕ) := Real.exp (K-d*r n)
  have hc : Tendsto (fun n => d*r n) atTop atTop := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hr : Tendsto r atTop atTop := tendsto_atTop_mono (fun n => show (n : ℝ) ≤ r n by dsimp [r]; linarith) hn
    exact hr.const_mul_atTop hd
  have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hc
  have H' := H.const_mul (2 * Real.exp K / d^2)
  have hRight :
      Tendsto (fun n => (2 * (r n)^2) * p n) atTop (𝓝 0) := by
    rw [mul_zero] at H'
    apply H'.congr'
    exact Eventually.of_forall fun n => by
      change (2 * Real.exp K / d^2) * ((d*r n)^2 * Real.exp (-(d*r n))) = 2*(r n)^2 * Real.exp (K-d*r n)
      rw [show K-d*r n = K+ -(d*r n) by ring, Real.exp_add]
      field_simp [hd.ne']
      <;> ring
  have h0 (n : ℕ) : 0 ≤ (((n+1)^2+1 : ℕ) : ℝ) * p n := by positivity
  have hLe (n : ℕ) : (((n+1)^2+1 : ℕ) : ℝ) * p n ≤ 2*(r n)^2*p n := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    have hR : 1 ≤ r n := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
    push_cast
    change (r n)^2 + 1 ≤ 2*(r n)^2
    nlinarith
  have Hs := squeeze_zero h0 hLe hRight
  have Hm := ENNReal.continuous_ofReal.continuousAt.tendsto.comp Hs
  rw [ENNReal.ofReal_zero] at Hm
  apply Hm.congr'
  exact Eventually.of_forall fun n => by
    change ENNReal.ofReal (((((n+1)^2+1 : ℕ)) : ℝ) * p n) = _
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
