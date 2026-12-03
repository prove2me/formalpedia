-- Prove2me | solution 1 for Multihoming.Hump.profit_hump_at_r1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:09.24191+00:00
-- url     : https://prove2.me/submissions/fb1ae5c2-2d5b-483b-b0c3-300387d65fdd

import Theorems.hex_9b.hex_5e.Thm_Multihoming_Hump_deriv_profit_factor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Multihoming.Hump

theorem solution (t e : ℝ) (ht : 0 < t) (he0 : 0 ≤ e) (he : e < 2 * t) :
    r1 t e ∈ Set.Ioo 0 t ∧
    StrictMonoOn (fun μ => piM t μ e) (Set.Icc 0 (r1 t e)) ∧
    StrictAntiOn (fun μ => piM t μ e) (Set.Icc (r1 t e) t) := by
  let s : ℝ := Real.sqrt (3 * (4 * t ^ 2 - e ^ 2))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have harg : 0 ≤ 3 * (4 * t ^ 2 - e ^ 2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * t - e)
      (by linarith : 0 ≤ 2 * t + e)]
  have hs : s ^ 2 = 3 * (4 * t ^ 2 - e ^ 2) := Real.sq_sqrt harg
  have hslow : 2 * t - e < s := by
    apply (sq_lt_sq₀ (by linarith : 0 ≤ 2 * t - e) hs0).mp
    nlinarith [mul_pos (by linarith : 0 < 2 * t - e)
      (by linarith : 0 < t + e)]
  have hshigh : s < 4 * t + e := by
    apply (sq_lt_sq₀ hs0 (by linarith : 0 ≤ 4 * t + e)).mp
    nlinarith [sq_pos_of_pos (by linarith : 0 < t + e)]
  have hden : 0 < 2 * (e + t) := by linarith
  have hrpos : 0 < r1 t e := by
    unfold r1
    apply div_pos ?_ hden
    change 0 < t * s - 2 * t ^ 2 + e * t
    nlinarith [mul_pos ht (sub_pos.mpr hslow)]
  have hrlt : r1 t e < t := by
    unfold r1
    apply (div_lt_iff₀ hden).mpr
    change t * s - 2 * t ^ 2 + e * t < t * (2 * (e + t))
    nlinarith [mul_pos ht (sub_pos.mpr hshigh)]
  have hr2 : 0 < r2 t e := by
    change 0 < t * (2 * t - e + s) / (2 * (e + t))
    exact div_pos (mul_pos ht (by linarith)) hden
  have hcont : ContinuousOn (fun μ => piM t μ e) (Set.Icc 0 t) := by
    intro μ hμ
    exact (deriv_profit_factor t e μ ht he0 he hμ.1 hμ.2).continuousAt.continuousWithinAt
  have hcoef : ∀ μ : ℝ, 0 < μ → μ ≤ t →
      0 < 2 * t * (e + μ) * (e + t) /
        ((t + μ) ^ 2 * (2 * t - μ) ^ 3) := by
    intro μ hμ0 hμt
    apply div_pos
    · exact mul_pos (mul_pos (mul_pos (by norm_num) ht) (by linarith)) (by linarith)
    · exact mul_pos (sq_pos_of_pos (by linarith)) (pow_pos (by linarith) 3)
  refine ⟨⟨hrpos, hrlt⟩, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 (r1 t e))
    · exact hcont.mono (fun μ hμ => ⟨hμ.1, le_trans hμ.2 (le_of_lt hrlt)⟩)
    · intro μ hμ
      rw [interior_Icc] at hμ
      have hμt : μ ≤ t := le_of_lt (lt_trans hμ.2 hrlt)
      rw [(deriv_profit_factor t e μ ht he0 he (le_of_lt hμ.1) hμt).deriv]
      exact mul_pos (mul_pos (hcoef μ hμ.1 hμt) (sub_pos.mpr hμ.2)) (add_pos hr2 hμ.1)
  · apply strictAntiOn_of_deriv_neg (convex_Icc (r1 t e) t)
    · exact hcont.mono (fun μ hμ => ⟨le_trans (le_of_lt hrpos) hμ.1, hμ.2⟩)
    · intro μ hμ
      rw [interior_Icc] at hμ
      have hμ0 : 0 < μ := lt_trans hrpos hμ.1
      rw [(deriv_profit_factor t e μ ht he0 he (le_of_lt hμ0) (le_of_lt hμ.2)).deriv]
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (hcoef μ hμ0 (le_of_lt hμ.2)) (sub_neg.mpr hμ.1))
        (add_pos hr2 hμ0)
