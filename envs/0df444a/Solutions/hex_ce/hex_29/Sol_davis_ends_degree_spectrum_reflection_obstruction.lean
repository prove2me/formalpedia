-- Prove2me | solution 1 for davis_ends_degree_spectrum_reflection_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @ashivkum
-- created : 2026-12-11T21:10:59.190452+00:00
-- url     : https://prove2.me/submissions/83bbcf90-dfbe-47f3-8071-8372ac07cef3

import Std

theorem solution
    (finiteDegrees : Nat → Int → Prop)
    (summands : Nat → Nat) (markedX markedY : Int → Prop)
    (emptySum : ∀ d, finiteDegrees 0 d ↔ d = 0)
    (addSummand : ∀ n d, finiteDegrees (n + 1) d ↔
      ∃ a b : Int, finiteDegrees n a ∧ (b = 0 ∨ b = 1) ∧ d = a + b)
    (unbounded : ∀ k, ∃ i, k ≤ summands i)
    (atInfinity : ∀ d, markedX d ↔ ∃ i, finiteDegrees (summands i) d)
    (reflection : ∀ d, markedY d → markedY (-d)) :
    (∀ d, markedX d ↔ 0 ≤ d) ∧
    ¬ ∃ f g : Int → Int,
      (∀ d, markedX d → markedY (f d)) ∧
      (∀ d, markedY d → markedX (g d)) ∧
      (∀ a b, g (a + b) = g a + g b) ∧
      (∀ d, g (f d) = d) := by
  have finiteRange (n : Nat) (d : Int) :
      finiteDegrees n d ↔ 0 ≤ d ∧ d ≤ (n : Int) := by
    induction n generalizing d with
    | zero =>
      rw [emptySum]
      omega
    | succ n ih =>
      rw [addSummand]
      constructor
      · rintro ⟨a, b, ha, hb, hd⟩
        have bounds := (ih a).1 ha
        rcases hb with zero | one <;> omega
      · intro bounds
        by_cases h : d = 0
        · exact ⟨0, 0, (ih 0).2 (by omega), Or.inl rfl, by omega⟩
        · exact ⟨d - 1, 1, (ih (d - 1)).2 (by omega), Or.inr rfl, by omega⟩
  have positive (d : Int) : markedX d ↔ 0 ≤ d := by
    rw [atInfinity]
    constructor
    · rintro ⟨i, hi⟩
      exact ((finiteRange _ _).1 hi).1
    · intro hd
      obtain ⟨i, hi⟩ := unbounded d.toNat
      exact ⟨i, (finiteRange _ _).2 ⟨hd, by omega⟩⟩
  refine ⟨positive, ?_⟩
  rintro ⟨f, g, forward, backward, additive, cancel⟩
  have one := (positive 1).2 (by decide)
  have negative := backward _ (reflection _ (forward _ one))
  have gZero : g 0 = 0 := by
    have h := additive 0 0
    simp only [Int.add_zero] at h
    omega
  have sumZero : f 1 + -(f 1) = 0 := by omega
  have hAdd := additive (f 1) (-(f 1))
  rw [sumZero, gZero, cancel] at hAdd
  have hNonneg := (positive _).1 negative
  omega
