-- Prove2me | solution 1 for ImmanantMatching.two_m_mul_two_b2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:52:57.226991+00:00
-- url     : https://prove2.me/submissions/5a30a460-7b6d-4cc5-93fd-a972a5883277

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.IntervalCases
import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (n : Nat) (hn : n ≥ 1) :
    (2 * (n / 2)) * (2 * n - 1 - 2 * (n / 2)) = n * (n - 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : 2 * k / 2 = k := by omega
    have h2 : 2 * (2 * k) - 1 - 2 * k = 2 * k - 1 := by omega
    rw [h1, h2]
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : 2 * (2 * k + 1) - 1 - 2 * k = 2 * k + 1 := by omega
    rw [h1, h2]; simp; ring
