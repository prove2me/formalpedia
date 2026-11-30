-- Prove2me | solution 1 for Formalism.MainNotions.DIV.sq_ranges
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T14:03:02.093157+00:00
-- url     : https://prove2.me/submissions/2ab65832-8b8f-43df-a1dc-64172b269446

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (m t s n j e : ℕ) (h1 : 4 * m + 2 < t + s) (h2 : 2 * m + 1 < n) (he : t + s = 2 * e) :
    2 * ((m - j - 1) / 2 + (m - j) / 2) + 1 < e ∧ 2 * ((m - j - 1) / 2 + (m - j) / 2) + 1 < n := by
  have hsum : (m - j - 1) / 2 + (m - j) / 2 ≤ m := by
    have ha := Nat.sub_le (m - j) 1
    have hb := Nat.sub_le m j
    omega
  rw [he] at h1
  constructor <;> omega
