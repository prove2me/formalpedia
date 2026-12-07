-- Prove2me | solution 1 for PvsNP.CommutingModeDefectLedger.injections_from_mode_counts
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T10:32:43.148701+00:00
-- url     : https://prove2.me/submissions/2cf76bc6-1ab8-4a47-800c-78adda883890

import Mathlib

set_option autoImplicit false

namespace PvsNP.CommutingModeDefectLedger

/-- A family of additive operators indexed by the number of uses of each
mode. The two action identities hold for products of commuting operators. -/
structure ModeAction (M V : Type) [AddCommMonoid V] where
  apply : (M → ℕ) → V →+ V
  apply_zero : ∀ value, apply 0 value = value
  apply_add : ∀ first second value, apply (first+second) value = apply second (apply first value)

variable {M V : Type} [DecidableEq M] [AddCommMonoid V]

def unitCount (selected : M) : M → ℕ := fun mode => if mode = selected then 1 else 0

def cumulative (schedule : ℕ → M) : ℕ → M → ℕ
  | 0 => 0
  | t+1 => cumulative schedule t + unitCount (schedule t)

private theorem cumulative_mono (schedule : ℕ → M) (mode : M) :
    Monotone (fun t => cumulative schedule t mode) := by
  apply monotone_nat_of_le_succ
  intro t
  change cumulative schedule t mode ≤ cumulative schedule t mode + unitCount (schedule t) mode
  omega

def run (action : ModeAction M V) (schedule : ℕ → M) (source : ℕ → V) : ℕ → V
  | 0 => source 0
  | t+1 => action.apply (unitCount (schedule t)) (run action schedule source t) + source (t+1)

/-- It suffices to retain the injection and its mode counts. The order of
earlier mode switches does not occur in a contribution. -/
theorem response_from_counts (action : ModeAction M V) (schedule : ℕ → M)
    (source : ℕ → V) (t : ℕ) :
    run action schedule source t =
      ∑ s ∈ Finset.range (t+1),
        action.apply (cumulative schedule t - cumulative schedule s) (source s) := by
  induction t with
  | zero => simp [run, action.apply_zero]
  | succ t ih =>
    rw [run, ih, map_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    have self : cumulative schedule (t+1) - cumulative schedule (t+1) = 0 := by
      funext mode
      exact Nat.sub_self _
    rw [self, action.apply_zero]
    apply congrArg (fun v => v + source (t+1))
    apply Finset.sum_congr rfl
    intro s hs
    have before : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have delta : cumulative schedule (t+1) - cumulative schedule s =
        (cumulative schedule t - cumulative schedule s) + unitCount (schedule t) := by
      funext mode
      change cumulative schedule t mode + unitCount (schedule t) mode -
          cumulative schedule s mode =
        cumulative schedule t mode - cumulative schedule s mode + unitCount (schedule t) mode
      have order : cumulative schedule s mode ≤ cumulative schedule t mode :=
        cumulative_mono schedule mode before
      omega
    rw [delta, action.apply_add]

#print axioms response_from_counts

end PvsNP.CommutingModeDefectLedger

open PvsNP.CommutingModeDefectLedger

theorem solution {M V : Type} [DecidableEq M] [AddCommMonoid V]
    (action : (M → ℕ) → V →+ V)
    (zero_action : ∀ value, action 0 value = value)
    (add_action : ∀ first second value,
      action (first+second) value = action second (action first value))
    (mode : ℕ → M) (counts : ℕ → M → ℕ) (source value : ℕ → V)
    (initialCounts : counts 0 = 0)
    (countStep : ∀ j, counts (j+1) = counts j + (fun i => if i = mode j then 1 else 0))
    (initialValue : value 0 = source 0)
    (valueStep : ∀ j, value (j+1) =
      action (fun i => if i = mode j then 1 else 0) (value j) + source (j+1))
    (t : ℕ) :
    value t = ∑ s ∈ Finset.range (t+1), action (counts t - counts s) (source s) := by
  let ops : ModeAction M V := ⟨action, zero_action, add_action⟩
  have recorded (j : ℕ) : counts j = cumulative mode j := by
    induction j with
    | zero => exact initialCounts
    | succ j ih => rw [countStep, cumulative, ih]; rfl
  have actual (j : ℕ) : value j = run ops mode source j := by
    induction j with
    | zero => exact initialValue
    | succ j ih => rw [valueStep, run, ih]; rfl
  simpa only [recorded] using (actual t).trans (response_from_counts ops mode source t)
