-- Prove2me | solution 1 for PvsNP.WriteHistory.folded_read_iff_later_overwrite
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T04:54:58.382478+00:00
-- url     : https://prove2.me/submissions/4e4db115-d9c0-4ca8-83b8-48a91843dc83

import Mathlib

set_option autoImplicit false


/-- Cell contents after the first `t` slots. A none event leaves the
cell unchanged. The address test can be folded into the event function. -/
def valueAfter {Symbol : Type*} (initial : Symbol) (event : ℕ → Option Symbol) : ℕ → Symbol
  | 0 => initial
  | t + 1 => (event t).getD (valueAfter initial event t)

/-- An exact read can be authenticated with response times to proposed
bad writes. No claimed latest-write time is needed in the stored trace. -/
theorem valueAfter_eq_iff_later_overwrite {Symbol : Type*} (initial value : Symbol)
    (event : ℕ → Option Symbol) (t : ℕ) :
    valueAfter initial event t = value ↔
      (initial ≠ value → ∃ u < t, (event u).isSome = true) ∧
      ∀ u < t, ∀ a : Symbol, event u = some a → a ≠ value →
        ∃ v, u < v ∧ v < t ∧ (event v).isSome = true := by
  induction t with
  | zero =>
    change initial = value ↔ _
    constructor
    · intro correct
      refine ⟨fun wrong => (wrong correct).elim, ?_⟩
      intro u before
      omega
    · rintro ⟨initialCheck, _⟩
      by_contra wrong
      obtain ⟨u, before, _⟩ := initialCheck wrong
      omega
  | succ t induction =>
    cases last : event t with
    | none =>
      have oldBound {u : ℕ} (within : u < t + 1) (wrote : (event u).isSome = true) :
          u < t := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp within with before | atLast
        · exact before
        · simp [atLast, last] at wrote
      simp only [valueAfter, last, Option.getD_none]
      rw [induction]
      constructor
      · rintro ⟨initialCheck, laterCheck⟩
        refine ⟨?_, ?_⟩
        · intro wrong
          obtain ⟨u, before, wrote⟩ := initialCheck wrong
          exact ⟨u, by omega, wrote⟩
        · intro u within a write wrong
          have before := oldBound within (by simp [write])
          obtain ⟨v, later, vBefore, vWrite⟩ := laterCheck u before a write wrong
          exact ⟨v, later, by omega, vWrite⟩
      · rintro ⟨initialCheck, laterCheck⟩
        refine ⟨?_, ?_⟩
        · intro wrong
          obtain ⟨u, within, wrote⟩ := initialCheck wrong
          exact ⟨u, oldBound within wrote, wrote⟩
        · intro u before a write wrong
          obtain ⟨v, later, within, wrote⟩ := laterCheck u (by omega) a write wrong
          exact ⟨v, later, oldBound within wrote, wrote⟩
    | some a =>
      simp only [valueAfter, last, Option.getD_some]
      constructor
      · intro correct
        refine ⟨fun _ => ⟨t, by omega, by simp [last]⟩, ?_⟩
        intro u within symbol write wrong
        have before : u < t := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp within with before | atLast
          · exact before
          · rw [atLast, last] at write
            exact (wrong ((Option.some.inj write).symm.trans correct)).elim
        exact ⟨t, before, by omega, by simp [last]⟩
      · rintro ⟨_, laterCheck⟩
        by_contra wrong
        obtain ⟨v, later, within, _⟩ := laterCheck t (by omega) a last wrong
        omega

theorem foldl_eq_valueAfter {Symbol : Type*} (initial : Symbol)
    (event : ℕ → Option Symbol) (t : ℕ) :
    (List.range t).foldl (fun current u => (event u).getD current) initial =
      valueAfter initial event t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, valueAfter]

/-- The check refers only to writes in the addressed finite prefix. -/
theorem solution {Symbol : Type*} (initial value : Symbol)
    (event : ℕ → Option Symbol) (t : ℕ) :
    (List.range t).foldl (fun current u => (event u).getD current) initial = value ↔
      (initial ≠ value → ∃ u < t, (event u).isSome = true) ∧
      ∀ u < t, ∀ a : Symbol, event u = some a → a ≠ value →
        ∃ v, u < v ∧ v < t ∧ (event v).isSome = true := by
  rw [foldl_eq_valueAfter, valueAfter_eq_iff_later_overwrite]

#print axioms solution
