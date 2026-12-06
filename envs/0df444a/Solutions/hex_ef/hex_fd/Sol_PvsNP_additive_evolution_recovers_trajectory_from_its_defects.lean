-- Prove2me | solution 1 for PvsNP.additive_evolution_recovers_trajectory_from_its_defects
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:21:20.840638+00:00
-- url     : https://prove2.me/submissions/6ee181eb-b2c0-400e-923a-5a73375434b8

import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace PvsNP.LinearDefectResponse

variable {V : Type*} [AddCommMonoid V]

/-- The source at time zero is the initial datum. Subsequent sources
are additive deviations from the fixed linear evolution. -/
def forcedRun (A : V →+ V) (source : ℕ → V) : ℕ → V
  | 0 => source 0
  | t + 1 => A (forcedRun A source t) + source (t + 1)

theorem response_sum (A : V →+ V) (source : ℕ → V) (time : ℕ) :
    forcedRun A source time =
      ∑ s ∈ Finset.range (time + 1), (A^[time - s]) (source s) := by
  induction time with
  | zero => simp [forcedRun]
  | succ time ih =>
      rw [forcedRun, ih, map_sum]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Function.iterate_zero_apply]
      apply congrArg (fun w => w + source (time + 1))
      apply Finset.sum_congr rfl
      intro s mem
      have bound := Finset.mem_range.mp mem
      have eq : time + 1 - s = (time - s) + 1 := by omega
      rw [eq, Function.iterate_succ_apply']

theorem response_unique (A : V →+ V) (source actual : ℕ → V)
    (initial : actual 0 = source 0)
    (recurrence : ∀ t, actual (t + 1) = A (actual t) + source (t + 1)) :
    actual = forcedRun A source := by
  funext t
  induction t with
  | zero => exact initial
  | succ t ih => rw [recurrence, ih, forcedRun]

theorem defect_reconstruct {U : Type*} [AddCommGroup U]
    (A : U →+ U) (actual : ℕ → U) (time : ℕ) :
    let source := fun
      | 0 => actual 0
      | t + 1 => actual (t + 1) - A (actual t)
    actual time = ∑ s ∈ Finset.range (time + 1), (A^[time - s]) (source s) := by
  dsimp only
  let source : ℕ → U := fun
    | 0 => actual 0
    | t + 1 => actual (t + 1) - A (actual t)
  have recurrence : ∀ t, actual (t + 1) = A (actual t) + source (t + 1) := by
    intro t
    simp only [source]
    abel
  calc
    actual time = forcedRun A source time := congrFun (response_unique A source actual rfl recurrence) time
    _ = _ := response_sum A source time

end PvsNP.LinearDefectResponse

theorem solution {U : Type} [AddCommGroup U] (A : U →+ U) (actual : ℕ → U) (time : ℕ) :
    let source := fun
      | 0 => actual 0
      | t + 1 => actual (t + 1) - A (actual t)
    actual time = ∑ s ∈ Finset.range (time + 1), (A^[time - s]) (source s) := by
  exact PvsNP.LinearDefectResponse.defect_reconstruct A actual time
