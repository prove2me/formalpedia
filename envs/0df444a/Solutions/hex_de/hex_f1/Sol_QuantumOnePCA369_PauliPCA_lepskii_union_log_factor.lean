-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lepskii_union_log_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:34:21.384905+00:00
-- url     : https://prove2.me/submissions/51a2e027-b946-4806-97a0-6a8a87ac9387

import Mathlib
namespace QuantumOnePCA369.PauliPCA.UB2aux
theorem union_log (R d δ : ℝ) (hR : 8 ≤ R) (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ ⌈Real.logb 2 R⌉₊ ∧
    Real.log (4 * d * ⌈Real.logb 2 R⌉₊ / δ) ≤ 2 * Real.log (R * d / δ) := by
  have hR0 : 0 < R := by linarith
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlogR : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos hR0
  have hlb : Real.logb 2 R = Real.log R / Real.log 2 := rfl
  have hlogpos : 0 < Real.log R := Real.log_pos (by linarith)
  have hlb0 : 0 < Real.logb 2 R := by rw [hlb]; positivity
  have hI1 : 1 ≤ ⌈Real.logb 2 R⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  refine ⟨hI1, ?_⟩
  have hI : (⌈Real.logb 2 R⌉₊ : ℝ) < Real.logb 2 R + 1 := Nat.ceil_lt_add_one hlb0.le
  have hlbR : Real.logb 2 R ≤ (R - 1) / 0.6931471803 := by
    rw [hlb]
    calc Real.log R / Real.log 2 ≤ (R - 1) / Real.log 2 :=
          div_le_div_of_nonneg_right hlogR (by linarith)
      _ ≤ (R - 1) / 0.6931471803 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hl2.le
  have h4I : 4 * (⌈Real.logb 2 R⌉₊ : ℝ) ≤ R ^ 2 := by
    have : (R - 1) / 0.6931471803 ≤ 1.45 * R := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    nlinarith
  have hI0 : (0 : ℝ) < ⌈Real.logb 2 R⌉₊ := by exact_mod_cast hI1
  have hd0 : 0 < d := by linarith
  have harg : 4 * d * ⌈Real.logb 2 R⌉₊ / δ ≤ (R * d / δ) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hδ (by positivity)]
    have hdδ : d * δ ≤ d ^ 2 := by nlinarith
    calc 4 * d * ⌈Real.logb 2 R⌉₊ * δ ^ 2 = (4 * ⌈Real.logb 2 R⌉₊) * (d * δ) * δ := by ring
      _ ≤ R ^ 2 * d ^ 2 * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ.le
          exact mul_le_mul h4I hdδ (by positivity) (by positivity)
      _ = (R * d) ^ 2 * δ := by ring
  have hpos : 0 < 4 * d * ⌈Real.logb 2 R⌉₊ / δ := by positivity
  calc Real.log (4 * d * ⌈Real.logb 2 R⌉₊ / δ) ≤ Real.log ((R * d / δ) ^ 2) :=
        Real.log_le_log hpos harg
    _ = 2 * Real.log (R * d / δ) := by rw [Real.log_pow]; norm_num
end QuantumOnePCA369.PauliPCA.UB2aux
theorem solution :
    ∀ (R d δ : ℝ), 8 ≤ R → 1 ≤ d → 0 < δ → δ ≤ 1 → 1 ≤ ⌈Real.logb 2 R⌉₊ ∧ Real.log (4 * d * ⌈Real.logb 2 R⌉₊ / δ) ≤ 2 * Real.log (R * d / δ) := by
  intro R d δ hR hd hδ hδ1
  exact QuantumOnePCA369.PauliPCA.UB2aux.union_log R d δ hR hd hδ hδ1
