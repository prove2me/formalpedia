-- Prove2me | solution 1 for ChoresWMMS.lp_feasible_of_allocation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:20:31.093756+00:00
-- url     : https://prove2.me/submissions/a9933eca-103b-4757-80c6-4090e04ba5fe

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

theorem solution {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hI : I.Valid) (T : Fin n → ℝ)
    (A : Fin m → Fin n) (hA : ∀ i, I.cost i (bundle A i) ≤ T i) :
    ∃ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → I.v i j ≤ T i) ∧ (∀ i, ∑ j, I.v i j * x i j ≤ T i) ∧
      (∀ i j, x i j = 1 ∨ x i j = 0) := by
  refine ⟨fun i j => if A j = i then 1 else 0, fun i j => by dsimp only; split_ifs <;> norm_num,
    fun j => by simp, fun i j hx => ?_, fun i => ?_, fun i j => by dsimp only; split_ifs <;> simp⟩
  · have hij : A j = i := by by_contra h; simp [h] at hx
    subst hij
    have h1 : I.v (A j) j ≤ I.cost (A j) (bundle A (A j)) := by
      unfold Instance.cost bundle
      exact Finset.single_le_sum (f := fun e => I.v (A j) e) (fun e _ => hI.2 _ e) (by simp)
    exact le_trans h1 (hA (A j))
  · have : ∑ j, I.v i j * (if A j = i then (1 : ℝ) else 0) = I.cost i (bundle A i) := by
      unfold Instance.cost bundle
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _; split_ifs <;> simp
    rw [this]; exact hA i
