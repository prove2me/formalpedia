-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_binary_alpha_printed
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:48:57.6919+00:00
-- url     : https://prove2.me/submissions/04d53b77-5b09-4ff4-aac3-f5662594d8cf

import Mathlib

open Finset in
theorem solution : ¬ (∀ (m k : ℕ) (Y : Fin m → Finset (Fin k)) (D : Fin m → Fin k → Fin k → ℝ)
    (h : Fin m → Fin k → ℝ), (∀ i l, h i l = 1 ∨ h i l = -1) → (∀ i l0 l1, 0 ≤ D i l0 l1) →
    (∀ i l0 l1, D i l0 l1 ≠ 0 → l0 ∉ Y i ∧ l1 ∈ Y i) →
    ∑ i, ∑ l0, ∑ l1, D i l0 l1 = 1 →
    ∀ W : ℝ → ℝ,
    (∀ b, W b = ∑ i, ∑ l0, ∑ l1, if h i l0 - h i l1 = 2 * b then D i l0 l1 else 0) →
    0 < W 1 → 0 < W (-1) →
    ∑ i, ∑ l0, ∑ l1, D i l0 l1 *
        Real.exp (1 / 2 * (1 / 2 * Real.log (W 1 / W (-1))) * (h i l0 - h i l1)) =
      W 0 + 2 * Real.sqrt (W (-1) * W 1)) := by
  intro H
  set M : Fin 4 → Fin 4 → ℝ := ![![0, 0, 2/5, 1/4], ![0, 0, 1/4, 1/10], ![0, 0, 0, 0], ![0, 0, 0, 0]]
    with hM
  set hv : Fin 4 → ℝ := ![1, -1, -1, 1] with hhv
  set W : ℝ → ℝ := fun b => ∑ i : Fin 1, ∑ l0 : Fin 4, ∑ l1 : Fin 4,
    if hv l0 - hv l1 = 2 * b then M l0 l1 else 0 with hW
  have hh : ∀ (i : Fin 1) (l : Fin 4), hv l = 1 ∨ hv l = -1 := by
    intro i l; fin_cases l <;> simp [hhv]
  have hD : ∀ (i : Fin 1) (l0 l1 : Fin 4), 0 ≤ M l0 l1 := by
    intro i l0 l1; fin_cases l0 <;> fin_cases l1 <;> norm_num [hM]
  have hsupp : ∀ (i : Fin 1) (l0 l1 : Fin 4), M l0 l1 ≠ 0 →
      l0 ∉ ({2, 3} : Finset (Fin 4)) ∧ l1 ∈ ({2, 3} : Finset (Fin 4)) := by
    intro i l0 l1 hne; fin_cases l0 <;> fin_cases l1 <;> simp [hM] at hne ⊢
  have hsum : ∑ i : Fin 1, ∑ l0 : Fin 4, ∑ l1 : Fin 4, M l0 l1 = 1 := by
    simp [Fin.sum_univ_four, hM]; norm_num
  have hW1 : W 1 = 2 / 5 := by simp [hW, Fin.sum_univ_four, hM, hhv]; norm_num
  have hWm : W (-1) = 1 / 10 := by simp [hW, Fin.sum_univ_four, hM, hhv]; norm_num
  have hW0 : W 0 = 1 / 2 := by simp [hW, Fin.sum_univ_four, hM, hhv]; norm_num
  have key := H 1 4 (fun _ => {2, 3}) (fun _ => M) (fun _ => hv) hh hD hsupp hsum W
    (fun b => rfl) (by rw [hW1]; norm_num) (by rw [hWm]; norm_num)
  rw [hW1, hWm, hW0] at key
  have hlog : 1 / 2 * Real.log ((2 / 5 : ℝ) / (1 / 10)) = Real.log 2 := by
    rw [show (2 / 5 : ℝ) / (1 / 10) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [hlog] at key
  have hsq : Real.sqrt ((1 / 10 : ℝ) * (2 / 5)) = 1 / 5 := by
    rw [show (1 / 10 : ℝ) * (2 / 5) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq] at key
  have e2 : Real.exp (1 / 2 * Real.log 2 * 2) = 2 := by
    rw [show 1 / 2 * Real.log 2 * 2 = Real.log 2 by ring, Real.exp_log (by norm_num)]
  have em2 : Real.exp (1 / 2 * Real.log 2 * (-2)) = 1 / 2 := by
    rw [show 1 / 2 * Real.log 2 * (-2) = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  simp [Fin.sum_univ_four, hM, hhv] at key
  norm_num [e2, em2] at key
  have em3 : Real.exp (-(1 / 2 * Real.log 2 * 2)) = 1 / 2 := by
    rw [show -(1 / 2 * Real.log 2 * 2) = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  rw [em3] at key
  norm_num at key
