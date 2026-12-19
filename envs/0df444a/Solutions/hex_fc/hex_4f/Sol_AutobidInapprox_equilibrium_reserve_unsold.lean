-- Prove2me | solution 1 for AutobidInapprox.equilibrium_reserve_unsold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:49:15.681009+00:00
-- url     : https://prove2.me/submissions/75ed57c2-7359-4595-ade1-27554f7b74a8

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_58.hex_67.Thm_AutobidInapprox_opt_alloc_welfare_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M : ℝ) (hM : 1 ≤ M) :
    ∃ (I : Instance (Fin 1) (Fin 1)) (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ i j, I.signal i j = 0) ∧ I.IsEquilibrium m x ∧
      I.welfare x = 0 ∧ I.optAllocWelfare = 1 := by
  let I : Instance (Fin 1) (Fin 1) :=
    { val := fun _ _ => 1, M := M, reserve := fun _ => 2 * M, signal := fun _ _ => 0 }
  let m : Fin 1 → ℝ := fun _ => 1
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  have heff : ∀ i j, I.effReserve i j = 2 * M := by
    intro i j; simp only [Instance.effReserve, I]; exact max_eq_left (by linarith)
  refine ⟨I, m, x, rfl, ⟨fun _ _ => zero_le_one, hM, fun _ => by simp [I]; linarith,
    fun _ _ => le_rfl⟩, fun _ _ => rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i; exact ⟨le_rfl, hM⟩
  · intro i j; exact ⟨le_rfl, zero_le_one⟩
  · intro i j h; exact absurd h (lt_irrefl 0)
  · intro j
    refine ⟨by simp [x], fun _ i _ => ⟨by rw [heff]; linarith, ?_⟩⟩
    rw [heff]; simp [Instance.bid, m, I]; linarith
  · intro i; simp [x]
  · intro i _; simp [x]
  · simp [Instance.welfare, x]
  · rw [opt_alloc_welfare_eq]; simp [I]
