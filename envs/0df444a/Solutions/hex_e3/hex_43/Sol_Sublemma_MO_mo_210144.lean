-- Prove2me | solution 1 for Sublemma.MO.mo_210144
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:47:03.1505+00:00
-- url     : https://prove2.me/submissions/1f59cd74-420d-4ad3-89d4-de9e400ae9ee

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

theorem solution : {q : ℕ | q.Prime ∧ ∃ d : ℕ, d ∣ (Finset.Icc 1 4).lcm id ∧ q = 1 + d} =
    ({2, 3, 5, 7, 13} : Finset ℕ) := by
  have hl : (Finset.Icc 1 4).lcm id = 12 := by decide
  ext q
  simp only [Set.mem_ofPred_eq, hl, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq, d, hd, rfl⟩
    have hd12 : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> first | omega | (exfalso; revert hq hd; decide)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, 1, by norm_num, rfl⟩
    · exact ⟨by norm_num, 2, by norm_num, rfl⟩
    · exact ⟨by norm_num, 4, by norm_num, rfl⟩
    · exact ⟨by norm_num, 6, by norm_num, rfl⟩
    · exact ⟨by norm_num, 12, by norm_num, rfl⟩
