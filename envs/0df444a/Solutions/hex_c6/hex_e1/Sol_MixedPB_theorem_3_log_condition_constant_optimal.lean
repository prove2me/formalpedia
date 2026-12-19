-- Prove2me | solution 1 for MixedPB.theorem_3_log_condition_constant_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:32:40.792591+00:00
-- url     : https://prove2.me/submissions/0c204612-a467-477e-949c-74278f11f1fc

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace MixedPB.T3LogOpt

/-- `1 - 2t + t ln t < 0` for `e⁻¹ < t ≤ 1/2`. -/
theorem f_neg (t : ℝ) (ht : Real.exp (-1) < t) (ht2 : t ≤ 1 / 2) :
    1 - 2 * t + t * Real.log t < 0 := by
  have he1 := Real.exp_one_lt_d9
  have he0 := Real.exp_one_gt_d9
  have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
  have ht0 : 0 < t := lt_trans (Real.exp_pos _) ht
  have ht36 : (36 / 100 : ℝ) < t := by
    have : (36 / 100 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; norm_num at he1 ⊢; linarith
    linarith
  -- tangent bound: ln t ≤ e t - 2
  have hlog : Real.log t ≤ Real.exp 1 * t - 2 := by
    have h := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos 1) ht0)
    rw [Real.log_mul (Real.exp_pos 1).ne' ht0.ne', Real.log_exp] at h
    linarith
  have h1 : t * Real.log t ≤ t * (Real.exp 1 * t - 2) := mul_le_mul_of_nonneg_left hlog ht0.le
  have h2 : Real.exp 1 * t ^ 2 ≤ (27183 / 10000) * t ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg t); norm_num at he1 ⊢; linarith
  nlinarith

end MixedPB.T3LogOpt

open MixedPB.T3LogOpt in
theorem solution (k : ℕ) (hk : 2 ≤ k) (γ : ℝ)
    (hγ : ((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))) < γ) (hγ1 : γ ≤ 1) :
    ∃ u : ℝ, 0 < u ∧ (k : ℝ) * u ≤ γ ∧
      1 - (γ - ((k : ℝ) - 1) * u) +
        (γ - ((k : ℝ) - 1) * u) * Real.log (γ - ((k : ℝ) - 1) * u) < u := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set K : ℝ := (k : ℝ) - 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  have hkK : (k : ℝ) = K + 1 := by rw [hK]; ring
  set s : ℝ := Real.exp (-1 / K) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hlogs : Real.log s = -1 / K := Real.log_exp _
  -- (K+1) s ≤ K, from e^{1/K} ≥ 1 + 1/K
  have hsK : (K + 1) * s ≤ K := by
    have h := Real.add_one_le_exp (1 / K)
    have hss : s * Real.exp (1 / K) = 1 := by
      rw [hs, ← Real.exp_add]; rw [show -1 / K + 1 / K = 0 by ring, Real.exp_zero]
    have : s * (1 / K + 1) ≤ 1 := by
      calc s * (1 / K + 1) ≤ s * Real.exp (1 / K) := mul_le_mul_of_nonneg_left h hs0.le
        _ = 1 := hss
    have e : (K + 1) * s = K * (s * (1 / K + 1)) := by field_simp; ring
    rw [e]; nlinarith
  have hγs : s < γ := by nlinarith
  by_cases hcase : γ ≤ (K + 1) * s
  · -- the minimiser a = s lies in range
    refine ⟨(γ - s) / K, div_pos (by linarith) hK0, ?_, ?_⟩
    · rw [hkK, mul_div_assoc', div_le_iff₀ hK0]; nlinarith
    · have ha : γ - K * ((γ - s) / K) = s := by field_simp; ring
      rw [ha, hlogs]
      rw [lt_div_iff₀ hK0]
      have : (1 - s + s * (-1 / K)) * K = K - K * s - s := by field_simp; ring
      rw [this]; nlinarith
  · -- otherwise take u = γ / k, so a = γ / k
    push Not at hcase
    refine ⟨γ / (K + 1), div_pos (by linarith) (by linarith), ?_, ?_⟩
    · rw [hkK, mul_div_cancel₀ _ (by linarith)]
    · have ha : γ - K * (γ / (K + 1)) = γ / (K + 1) := by field_simp; ring
      rw [ha]
      set t := γ / (K + 1) with ht
      have hts : s < t := by rw [ht, lt_div_iff₀ (by linarith)]; linarith
      have hse : Real.exp (-1) ≤ s := by
        rw [hs]; apply Real.exp_le_exp.2
        rw [le_div_iff₀ hK0]; linarith
      have ht2 : t ≤ 1 / 2 := by
        rw [ht, div_le_iff₀ (by linarith)]; linarith
      have := f_neg t (lt_of_le_of_lt hse hts) ht2
      linarith
