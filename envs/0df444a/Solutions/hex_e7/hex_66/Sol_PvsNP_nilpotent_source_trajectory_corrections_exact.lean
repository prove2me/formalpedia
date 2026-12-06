-- Prove2me | solution 1 for PvsNP.nilpotent_source_trajectory_corrections_exact
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:36:38.082804+00:00
-- url     : https://prove2.me/submissions/7c3e6457-8f1a-494d-97c9-707629f11fa6

import Mathlib

set_option autoImplicit false

theorem solution {M : Type} [AddCommGroup M]
    (linear : M →+ M) (initial : M) (source : ℕ → M → M)
    (level : ℕ → AddSubgroup M)
    (linear_preserves : ∀ i x, x ∈ level i → linear x ∈ level i)
    (small : ∀ time x, source time x ∈ level 1)
    (improves : ∀ time i x y, x - y ∈ level i →
      source time x - source time y ∈ level (i + 1))
    (actual : ℕ → M) (correction : ℕ → ℕ → M)
    (actual_initial : actual 0 = initial)
    (actual_step : ∀ time, actual (time + 1) = linear (actual time) + source time (actual time))
    (correction_initial : ∀ depth, correction depth 0 = initial)
    (zero_step : ∀ time, correction 0 (time + 1) = linear (correction 0 time))
    (correction_step : ∀ depth time, correction (depth + 1) (time + 1) =
      linear (correction (depth + 1) time) + source time (correction depth time)) :
    ∀ depth, (∀ time, actual time - correction depth time ∈ level (depth + 1)) ∧
      (level (depth + 1) = ⊥ → actual = correction depth) := by
  have error (depth time : ℕ) : actual time - correction depth time ∈ level (depth + 1) := by
    induction depth generalizing time with
    | zero =>
      induction time with
      | zero => simp [actual_initial, correction_initial]
      | succ time ih =>
        rw [actual_step, zero_step, add_sub_right_comm, ← map_sub]
        exact (level 1).add_mem (linear_preserves 1 _ ih) (small _ _)
    | succ depth lower =>
      induction time with
      | zero => simp [actual_initial, correction_initial]
      | succ time ih =>
        rw [actual_step, correction_step, add_sub_add_comm, ← map_sub]
        exact (level (depth + 1 + 1)).add_mem (linear_preserves _ _ ih)
          (improves time (depth + 1) _ _ (lower time))
  intro depth
  refine ⟨error depth, ?_⟩
  intro terminal
  funext time
  have h := error depth time
  rw [terminal, AddSubgroup.mem_bot] at h
  exact sub_eq_zero.mp h
