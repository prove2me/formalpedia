-- Prove2me | solution 1 for FoundationsML.ModelSelection.binary_kl_ge_sq_div_two_mul_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:39:02.649375+00:00
-- url     : https://prove2.me/submissions/7b833115-0915-48d5-a2d6-00e031bc9367

import Mathlib

open Real

theorem solution (p q : ℝ) (hq : 0 < q) (hqp : q ≤ p) (hp1 : p < 1) :
    (p - q) ^ 2 / (2 * p) ≤
      q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  set f : ℝ → ℝ := fun x => x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) -
    (p - x) ^ 2 / (2 * p) with hf
  have hderiv : ∀ x, 0 < x → x < 1 →
      HasDerivAt f (Real.log (x / p) - Real.log ((1 - x) / (1 - p)) + (p - x) / p) x := by
    intro x hx0 hx1
    have h1x : (1 - x) ≠ 0 := by linarith
    have hl1 : HasDerivAt (fun y : ℝ => Real.log (y / p)) ((1 / p) / (x / p)) x :=
      ((hasDerivAt_id x).div_const p).log (by positivity)
    have hl2 : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / (1 - p))) ((-1 / (1 - p)) / ((1 - x) / (1 - p))) x := by
      have := ((hasDerivAt_id x).const_sub 1).div_const (1 - p)
      have h' : (1 - x) / (1 - p) ≠ 0 := div_ne_zero h1x (by linarith)
      exact (this.log h').congr_deriv (by simp)
    have hA := (hasDerivAt_id x).mul hl1
    have hB := ((hasDerivAt_id x).const_sub 1).mul hl2
    have hC := (((hasDerivAt_id x).const_sub p).pow 2).div_const (2 * p)
    have := (hA.add hB).sub hC
    refine this.congr_deriv ?_
    have hp1' : (1 - p) ≠ 0 := by linarith
    simp only [id]
    field_simp
    ring
  have hanti : AntitoneOn f (Set.Icc q p) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc q p)
    · intro x hx
      exact (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx1 : x < 1 := by linarith [hx.2]
      rw [(hderiv x hx0 hx1).deriv]
      have e1 : Real.log (x / p) ≤ x / p - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have e2 : 0 ≤ Real.log ((1 - x) / (1 - p)) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ (by linarith)]
        linarith [hx.2]
      have e3 : x / p - 1 + (p - x) / p = 0 := by field_simp; ring
      linarith
  have := hanti (Set.left_mem_Icc.2 hqp) (Set.right_mem_Icc.2 hqp) hqp
  have hfp : f p = 0 := by
    simp only [hf]
    rw [div_self hp.ne', div_self (by linarith : (1 - p) ≠ 0)]
    simp
  rw [hfp] at this
  simp only [hf] at this
  linarith
