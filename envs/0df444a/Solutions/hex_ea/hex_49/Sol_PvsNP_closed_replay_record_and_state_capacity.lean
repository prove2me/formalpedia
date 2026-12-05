-- Prove2me | solution 1 for PvsNP.closed_replay_record_and_state_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:21:00.177178+00:00
-- url     : https://prove2.me/submissions/eeb9ecc9-0a91-4cae-b737-19b0da9088ee

import Mathlib

set_option autoImplicit false

namespace PvsNP.ClosedReplayCheckpointCount

/-- On a deterministic run, equality of states would identify the suffixes.
Before the first halt that would produce a premature halt. -/
theorem first_halt_prefix_injective {Config : Type} (step : Config → Config)
    (initial : Config) (halted : Config → Prop) (haltTime : ℕ)
    (halts : halted (step^[haltTime] initial))
    (first : ∀ t < haltTime, ¬ halted (step^[t] initial)) :
    Set.InjOn (fun t => step^[t] initial) (Set.Iic haltTime) := by
  have unequal (earlier later : ℕ) (order : earlier < later) (valid : later ≤ haltTime) :
      step^[earlier] initial ≠ step^[later] initial := by
    intro equal
    have earlyHalt : halted (step^[haltTime - later + earlier] initial) := by
      rw [Function.iterate_add_apply, equal, ← Function.iterate_add_apply]
      simpa only [Nat.sub_add_cancel valid] using halts
    exact first _ (by omega) earlyHalt
  intro left leftBound right rightBound equal
  rcases lt_trichotomy left right with less | same | greater
  · exact False.elim (unequal _ _ less rightBound equal)
  · exact same
  · exact False.elim (unequal _ _ greater leftBound equal.symm)

/-- The total progress of chronological replay leaves is at most their
count times the maximum permitted native replay length. -/
theorem horizon_le_replay_count_mul {count limit horizon : ℕ}
    (cuts : Fin (count + 1) → ℕ) (start : cuts 0 = 0)
    (finish : cuts (Fin.last count) = horizon)
    (span : ∀ i : Fin count, cuts i.succ ≤ cuts i.castSucc + limit) :
    horizon ≤ count * limit := by
  have reaches (t : ℕ) (valid : t ≤ count) :
      cuts ⟨t, by omega⟩ ≤ t * limit := by
    induction t with
    | zero => simpa [Nat.zero_mul] using le_of_eq start
    | succ t ih =>
      have bound := span ⟨t, by omega⟩
      simp only [Nat.succ_mul]
      exact bound.trans (Nat.add_le_add_right (ih (by omega)) _)
  rw [← finish]
  exact reaches count le_rfl

/-- Each unfolded leaf needs a distinct closed record. Each cut needs a
distinct exact checkpoint, even when a state table deduplicates all values. -/
theorem closed_replay_record_and_state_capacity {Config Record StateId : Type}
    [Fintype Record] [Fintype StateId]
    (step : Config → Config) (initial : Config) (halted : Config → Prop)
    (haltTime horizon count limit : ℕ)
    (halts : halted (step^[haltTime] initial))
    (first : ∀ t < haltTime, ¬ halted (step^[t] initial))
    (horizonBound : horizon ≤ haltTime)
    (cuts : Fin (count + 1) → ℕ) (ordered : StrictMono cuts)
    (start : cuts 0 = 0) (finish : cuts (Fin.last count) = horizon)
    (span : ∀ i : Fin count, cuts i.succ ≤ cuts i.castSucc + limit)
    (record : Fin count → Record) (recordStart : Record → Config)
    (recordCorrect : ∀ i, recordStart (record i) = step^[cuts i.castSucc] initial)
    (stateId : Fin (count + 1) → StateId) (decode : StateId → Config)
    (stateCorrect : ∀ i, decode (stateId i) = step^[cuts i] initial) :
    horizon ≤ Fintype.card Record * limit ∧
    horizon ≤ (Fintype.card StateId - 1) * limit := by
  have valid (i : Fin (count + 1)) : cuts i ∈ Set.Iic haltTime := by
    change cuts i ≤ haltTime
    calc
      cuts i ≤ cuts (Fin.last count) := ordered.monotone (Fin.le_last i)
      _ = horizon := finish
      _ ≤ haltTime := horizonBound
  have unique := first_halt_prefix_injective step initial halted haltTime halts first
  have recordUnique : Function.Injective record := by
    intro i j same
    have equal : step^[cuts i.castSucc] initial = step^[cuts j.castSucc] initial := by
      rw [← recordCorrect i, ← recordCorrect j, same]
    have sameCut := unique (valid i.castSucc) (valid j.castSucc) equal
    have castEqual : i.castSucc = j.castSucc := ordered.injective sameCut
    exact Fin.ext (congrArg (fun k : Fin (count + 1) => k.val) castEqual)
  have stateUnique : Function.Injective stateId := by
    intro i j same
    have equal : step^[cuts i] initial = step^[cuts j] initial := by
      rw [← stateCorrect i, ← stateCorrect j, same]
    exact ordered.injective (unique (valid i) (valid j) equal)
  have records := Fintype.card_le_of_injective _ recordUnique
  have states := Fintype.card_le_of_injective _ stateUnique
  have elapsed := horizon_le_replay_count_mul cuts start finish span
  simp only [Fintype.card_fin] at records states
  exact ⟨elapsed.trans (Nat.mul_le_mul_right _ records),
    elapsed.trans (Nat.mul_le_mul_right _ (by omega))⟩

inductive Countdown where
  | live (remaining : ℕ)
  | halted

def countdownStep : Countdown → Countdown
  | .live (next + 1) => .live next
  | .live 0 | .halted => .halted

/-- One uniform state relation certifies every nonhalting piece of the
countdown, with the duration supplied in binary. -/
theorem countdown_exact_prefix (remaining duration : ℕ) :
    countdownStep^[duration] (.live (remaining + duration)) = .live remaining := by
  induction duration with
  | zero => rfl
  | succ duration ih =>
    rw [Function.iterate_succ_apply]
    exact ih

theorem countdown_first_halt (n : ℕ) :
    countdownStep^[n + 1] (.live n) = .halted ∧
    ∀ t ≤ n, countdownStep^[t] (.live n) ≠ .halted := by
  constructor
  · have atZero : countdownStep^[n] (.live n) = .live 0 := by
      simpa only [Nat.zero_add] using countdown_exact_prefix 0 n
    rw [Function.iterate_succ_apply', atZero]
    rfl
  · intro t valid
    rw [← Nat.sub_add_cancel valid, countdown_exact_prefix]
    exact Countdown.noConfusion

end PvsNP.ClosedReplayCheckpointCount

theorem solution {Config Record StateId : Type}
    [Fintype Record] [Fintype StateId]
    (step : Config → Config) (initial : Config) (halted : Config → Prop)
    (haltTime horizon count limit : ℕ)
    (halts : halted (step^[haltTime] initial))
    (first : ∀ t < haltTime, ¬ halted (step^[t] initial))
    (horizonBound : horizon ≤ haltTime)
    (cuts : Fin (count + 1) → ℕ) (ordered : StrictMono cuts)
    (start : cuts 0 = 0) (finish : cuts (Fin.last count) = horizon)
    (span : ∀ i : Fin count, cuts i.succ ≤ cuts i.castSucc + limit)
    (record : Fin count → Record) (recordStart : Record → Config)
    (recordCorrect : ∀ i, recordStart (record i) = step^[cuts i.castSucc] initial)
    (stateId : Fin (count + 1) → StateId) (decode : StateId → Config)
    (stateCorrect : ∀ i, decode (stateId i) = step^[cuts i] initial) :
    horizon ≤ Fintype.card Record * limit ∧
    horizon ≤ (Fintype.card StateId - 1) * limit := by
  exact PvsNP.ClosedReplayCheckpointCount.closed_replay_record_and_state_capacity step initial halted haltTime horizon count limit halts first horizonBound cuts ordered start finish span record recordStart recordCorrect stateId decode stateCorrect
