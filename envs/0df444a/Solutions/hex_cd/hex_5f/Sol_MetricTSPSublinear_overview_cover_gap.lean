-- Prove2me | solution 1 for MetricTSPSublinear.overview_cover_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:12:13.223434+00:00
-- url     : https://prove2.me/submissions/225761da-5b8c-4c4d-9e6f-c873f65e19be

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

theorem solution :
    let d : Fin 3 → Fin 3 → ℝ := fun x y => if x = y then 0 else if x.val + y.val = 1 then 2 else 1
    DoublingMST.IsMetric d ∧ d 1 0 = 2 ∧ d 2 0 = 1 ∧ d 1 2 = 1 ∧
    (Finset.Icc 1 2 ×ˢ Finset.Icc 1 1).filter (fun p : ℕ × ℕ => 1 < p.1 + p.2) = {(1, 1), (2, 1)} ∧
    (∀ p ∈ (Finset.Icc 1 2 ×ˢ Finset.Icc 1 1).filter (fun p : ℕ × ℕ => 1 < p.1 + p.2), p.2 = 1) ∧
    ((2 : ℝ) ≤ d 1 0 ∧ (1 : ℝ) ≤ d 2 0) ∧ d 1 2 < (2 : ℝ) + 0 ∧
    ¬ ((2 : ℝ) ≤ d 1 2) := by
  intro d
  have h10 : d 1 0 = 2 := by simp [d]
  have h20 : d 2 0 = 1 := by simp [d]
  have h12 : d 1 2 = 1 := by simp [d]
  refine ⟨⟨?_, ?_, ?_⟩, h10, h20, h12, by decide, by decide, ⟨by rw [h10], by rw [h20]⟩,
    by rw [h12]; norm_num, by rw [h12]; norm_num⟩
  · intro x y; fin_cases x <;> fin_cases y <;> simp [d]
  · intro x y; fin_cases x <;> fin_cases y <;> simp [d]
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [d]
