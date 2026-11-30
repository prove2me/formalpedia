-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.young_case_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:24.593787+00:00
-- url     : https://prove2.me/submissions/172b601c-c10e-4d06-8eca-599fef6b36cf

import Mathlib
namespace QuantumOnePCA369.PauliPCA.YCaux
theorem case_split (lam vv trν t k e r : ℝ) (hlam : 0 < lam) (hvv : 0 < vv) (htr : 0 ≤ trν)
    (ht : trν ≤ t) (hk : 1 ≤ k) :
    (lam * vv / 2 ≤ t → r ≤ trν / (lam * k) + 2 * e / lam →
        r ≤ 2 * t / (lam * k) + 4 * k * e ^ 2 / (lam * (lam * vv + t))) ∧
    (t < lam * vv / 2 →
        lam * vv / 2 ≤ lam * vv - trν / k ∧ (lam * vv + t) / 4 ≤ lam * vv / 2) := by
  have hk0 : 0 < k := by linarith
  constructor
  · intro hbig hr
    have htp : 0 < t := by nlinarith [mul_pos hlam hvv]
    have h1 : trν / (lam * k) ≤ t / (lam * k) :=
      div_le_div_of_nonneg_right ht (by positivity)
    have h2 : 2 * e / lam ≤ t / (lam * k) + k * e ^ 2 / (lam * t) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hlam.le hlam.le) (sq_nonneg (t - k * e)))
        hlam.le, mul_pos hlam hk0, mul_pos (mul_pos hlam hlam) hk0]
    have h3 : k * e ^ 2 / (lam * t) ≤ 4 * k * e ^ 2 / (lam * (lam * vv + t)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_nonneg (mul_nonneg (mul_nonneg hk0.le (sq_nonneg e)) hlam.le)
        (by linarith : (0 : ℝ) ≤ 3 * t - lam * vv)
      nlinarith
    have h4 : 2 * t / (lam * k) = t / (lam * k) + t / (lam * k) := by ring
    linarith
  · intro hsmall
    have : trν / k ≤ trν := div_le_self htr hk
    constructor <;> linarith
end QuantumOnePCA369.PauliPCA.YCaux
theorem solution :
    ∀ (lam vv trν t k e r : ℝ), 0 < lam → 0 < vv → 0 ≤ trν → trν ≤ t → 1 ≤ k → (lam * vv / 2 ≤ t → r ≤ trν / (lam * k) + 2 * e / lam → r ≤ 2 * t / (lam * k) + 4 * k * e ^ 2 / (lam * (lam * vv + t))) ∧ (t < lam * vv / 2 → lam * vv / 2 ≤ lam * vv - trν / k ∧ (lam * vv + t) / 4 ≤ lam * vv / 2) := by
  intro lam vv trν t k e r hlam hvv htr ht hk
  exact QuantumOnePCA369.PauliPCA.YCaux.case_split lam vv trν t k e r hlam hvv htr ht hk
