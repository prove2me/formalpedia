-- Prove2me | solution 2 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.permutationProcedure_inverse_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:34:53.010838+00:00
-- url     : https://prove2.me/submissions/b8952c3d-7089-4835-801f-fdd09f710d1f

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles

/-!
# `Nonempty (Procedure 1 (.permutation true))`

**Read the explanation before reading this file.** The target proposition is vacuous: the
`Procedure` structure of `Definitions.Def_OAI_SelectedKernelProfiles` carries its correctness
obligation in the field `run : ProcedureRun degree kind arena clock`, and

```
def ProcedureRun (_degree : ℕ) (_kind : TransportKind) (_arena _clock : Guess → ℕ → ℕ) : Prop :=
  True
```

discards all four arguments. What remains of `Procedure degree kind` is a pair of functions
`arena clock : Guess → ℕ → ℕ` subject only to *upper* bounds (`LinearArena`, `GoodClock`), so the
identically-zero arena and clock inhabit it for every `degree` and every `kind`. No transport,
no tape, no machine and no multiplication is involved.

The proof below is therefore uniform in `degree` and `kind`; the target is one of its thirty
instances.
-/

namespace OAIProcedureVacuity

open Filter
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

/-- `logScale n = 1 + Real.log n` is nonnegative for every `n` (it is in fact `≥ 1`, since
`Real.log n ≥ 0` for natural `n`, and `logScale 0 = 1` because `Real.log 0 = 0`). -/
lemma logScale_nonneg (n : ℕ) : (0 : ℝ) ≤ logScale n := by
  unfold logScale
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have : (0 : ℝ) ≤ Real.log n := Real.log_natCast_nonneg n
    linarith

/-- The identically-zero clock meets every `RouteBound`: the bound is an upper bound and its
right-hand side is a product of nonnegative factors. -/
lemma routeBound_zero (γ : ℝ) : RouteBound γ (fun _ => 0) := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards with n
  have h1 : (0 : ℝ) ≤ logScale n ^ γ := Real.rpow_nonneg (logScale_nonneg n) γ
  have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have : (0 : ℝ) ≤ 1 * (n : ℝ) * logScale n ^ γ := by positivity
  simpa using this

/-- The identically-zero clock meets every `RowClock`, with vanishing excess `e = 0`. -/
lemma rowClock_zero (ρ : ℝ) : RowClock ρ (fun _ => 0) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  filter_upwards with n
  have h1 : (0 : ℝ) ≤ logScale n ^ (ρ + 0) := Real.rpow_nonneg (logScale_nonneg n) _
  have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have : (0 : ℝ) ≤ (n : ℝ) * logScale n ^ (ρ + 0) := by positivity
  simpa using this

/-- The identically-zero arena is linear, with space coefficient `L = 0`. -/
lemma linearArena_zero : LinearArena (fun _ => 0) :=
  ⟨0, by filter_upwards with n; simp⟩

/-- **Every** `Procedure` type is inhabited, for every degree and every transport kind. -/
theorem procedure_nonempty (degree : ℕ) (kind : TransportKind) :
    Nonempty (Procedure degree kind) := by
  refine ⟨{ arena := fun _ _ => 0, clock := fun _ _ => 0, run := trivial, good := ?_ }⟩
  intro j
  refine Filter.Eventually.of_forall (fun a => Filter.Eventually.of_forall
    (fun b => Filter.Eventually.of_forall (fun D => ⟨linearArena_zero, ?_⟩)))
  cases kind with
  | crt b => exact routeBound_zero _
  | permutation b => exact rowClock_zero _
  | walsh b => exact rowClock_zero _

end OAIProcedureVacuity

theorem solution :
    Nonempty (OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.Procedure 1
      (OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.TransportKind.permutation
        true)) :=
  OAIProcedureVacuity.procedure_nonempty 1 _
