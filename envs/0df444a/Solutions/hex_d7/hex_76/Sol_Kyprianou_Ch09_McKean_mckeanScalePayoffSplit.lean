-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckeanScalePayoffSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:22:26.127645+00:00
-- url     : https://prove2.me/submissions/c72f5e75-1b52-4c0e-aab2-5d1aaa1c6d50

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_ef.hex_74.Thm_Kyprianou_Ch09_McKean_stoppedBoundedPayoffIntegrable
import Mathlib.Tactic.Ring

open MeasureTheory Filter Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- At a finite lower contact the put payoff is affine in the stock price,
so it is a signed combination of the two bounded tilted passage payoffs. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (q K x z : ℝ) (hq : 0 ≤ q) (hz : Real.exp z ≤ K)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (hState : Measurable (fun w => X ((τ w).untopD 0) w))
    (hContact : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τ w = (t : WithTop ℝ≥0) → x + X t w ≤ z) :
    let a := fun w => match τ w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ))
    let b := fun w => match τ w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ) + (X t w + (x-z)))
    (∫ w, stoppedGain X (putGain K) q x (fun _ => 0) τ w ∂P) =
      K * (∫ w, a w ∂P) - Real.exp z * (∫ w, b w ∂P) := by
  intro a b
  let bl := stoppedGain X (fun y => Real.exp (min y 0)) q (x-z) (fun _ => 0) τ
  have hA : a = stoppedGain X (fun _ => (1 : ℝ)) q x (fun _ => 0) τ := by
    funext w
    unfold a stoppedGain
    induction τ w using WithTop.recTopCoe with
    | top => rfl
    | coe t => simp
  have hB : b =ᵐ[P] bl := by
    filter_upwards [hContact] with w hw
    unfold b bl stoppedGain
    induction ht : τ w using WithTop.recTopCoe with
    | top => rfl
    | coe t =>
      have hL : x-z + X t w ≤ 0 := by linarith [hw t ht]
      change Real.exp (-q * (t : ℝ) + (X t w + (x-z))) =
        Real.exp (-q * (t : ℝ)) * Real.exp (min (x-z+X t w) 0)
      rw [min_eq_left hL, ← Real.exp_add, add_comm (x-z) (X t w)]
  have ha : Integrable a P := by
    rw [hA]
    exact Kyprianou.Ch09.McKean.stoppedBoundedPayoffIntegrable P X _ q x 1 hq
      measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩) τ hτ hState
  have hb : Integrable b P := by
    apply Integrable.congr _ hB.symm
    exact Kyprianou.Ch09.McKean.stoppedBoundedPayoffIntegrable P X _ q (x-z) 1 hq
      (Real.measurable_exp.comp (measurable_id.min measurable_const))
      (fun y => ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (min_le_right _ _)⟩) τ hτ hState
  have hEq : stoppedGain X (putGain K) q x (fun _ => 0) τ =ᵐ[P]
      (fun w => K * a w - Real.exp z * b w) := by
    filter_upwards [hContact] with w hw
    unfold a b stoppedGain
    induction ht : τ w using WithTop.recTopCoe with
    | top => simp
    | coe t =>
      have hK' : Real.exp (x+X t w) ≤ K := (Real.exp_le_exp.mpr (hw t ht)).trans hz
      change Real.exp (-q*(t : ℝ)) * max (K - Real.exp (x+X t w)) 0 =
        K * Real.exp (-q*(t : ℝ)) -
          Real.exp z * Real.exp (-q*(t : ℝ) + (X t w + (x-z)))
      have hE : Real.exp z * Real.exp (-q*(t : ℝ) + (X t w + (x-z))) =
          Real.exp (-q*(t : ℝ)) * Real.exp (x+X t w) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [max_eq_left (sub_nonneg.mpr hK'), hE]
      ring
  rw [integral_congr_ae hEq, integral_sub (ha.const_mul _) (hb.const_mul _),
    integral_const_mul, integral_const_mul]
