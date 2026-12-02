-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.appendix_F_f_alpha_monotone
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T20:34:01.9857+00:00
-- url     : https://prove2.me/submissions/9c674356-e080-4267-b4df-73597fb5eb82

import Mathlib

open Set

theorem solution (x : ℝ) (hx : 0 < x) :
    StrictMonoOn (fun α : ℝ => Real.exp (-x) * (1 + (1 - α) * x) ^ (α / (1 - α))) (Iic 0) ∧
    ContinuousOn (fun α : ℝ => Real.exp (-x) * (1 + (1 - α) * x) ^ (α / (1 - α))) (Iic 0) := by
  have hpos : ∀ α ∈ Iic (0 : ℝ), 0 < 1 + (1 - α) * x := by
    intro α hα
    have h1 : 1 ≤ 1 - α := by linarith [mem_Iic.mp hα]
    nlinarith
  have hne : ∀ α ∈ Iic (0 : ℝ), 1 - α ≠ 0 := by
    intro α hα; linarith [mem_Iic.mp hα]
  let g : ℝ → ℝ := fun α => α / (1 - α) * Real.log (1 + (1 - α) * x)
  have hf_eq : ∀ α ∈ Iic (0 : ℝ),
      Real.exp (-x) * (1 + (1 - α) * x) ^ (α / (1 - α)) = Real.exp (-x + g α) := by
    intro α hα
    rw [Real.rpow_def_of_pos (hpos α hα), ← Real.exp_add]
    congr 1; simp only [g]; ring
  have hg_deriv : ∀ α ∈ Iic (0 : ℝ),
      HasDerivAt g ((Real.log (1 + (1 - α) * x) - α * (1 - α) * x / (1 + (1 - α) * x)) / (1 - α) ^ 2) α := by
    intro α hα
    have h1 : 1 - α ≠ 0 := hne α hα
    have h2 : 0 < 1 + (1 - α) * x := hpos α hα
    have hd1 : HasDerivAt (fun t : ℝ => t / (1 - t)) (1 / (1 - α) ^ 2) α := by
      have h := (hasDerivAt_id α).div ((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α)) h1
      exact h.congr_deriv (by simp only [Pi.sub_apply, id_eq]; field_simp [h1]; ring)
    have hd2 : HasDerivAt (fun t : ℝ => 1 + (1 - t) * x) (-x) α := by
      have h := (hasDerivAt_const α (1 : ℝ)).add
        (((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α)).mul_const x)
      exact h.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun t : ℝ => Real.log (1 + (1 - t) * x)) (-x / (1 + (1 - α) * x)) α :=
      hd2.log h2.ne'
    have hmul := hd1.mul hd3
    exact hmul.congr_deriv (by field_simp [h1, h2.ne']; ring)
  have hg_cont : ContinuousOn g (Iic 0) :=
    fun α hα => (hg_deriv α hα).continuousAt.continuousWithinAt
  have hg_strict : StrictMonoOn g (Iic 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic 0) hg_cont
    intro α hα
    rw [interior_Iic] at hα
    have hα_le : α ∈ Iic (0 : ℝ) := mem_Iic.mpr (le_of_lt (mem_Iio.mp hα))
    rw [(hg_deriv α hα_le).deriv]
    have h1pos : 0 < 1 - α := by linarith [mem_Iio.mp hα]
    have h2pos : 0 < 1 + (1 - α) * x := hpos α hα_le
    have hlog : 0 < Real.log (1 + (1 - α) * x) := Real.log_pos (by nlinarith)
    have hα_neg : α < 0 := mem_Iio.mp hα
    have hterm : α * (1 - α) * x / (1 + (1 - α) * x) < 0 := by
      apply div_neg_of_neg_of_pos _ h2pos
      have : α * (1 - α) < 0 := mul_neg_of_neg_of_pos hα_neg h1pos
      nlinarith
    exact div_pos (by linarith) (sq_pos_of_pos h1pos)
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    dsimp only
    rw [hf_eq a ha, hf_eq b hb]
    exact Real.exp_lt_exp.mpr (by linarith [hg_strict ha hb hab])
  · have hcont : ContinuousOn (fun α => Real.exp (-x + g α)) (Iic 0) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.add hg_cont)
    exact hcont.congr hf_eq
