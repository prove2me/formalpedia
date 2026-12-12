-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T08_family_B_unconditional_z_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:44:20.414132+00:00
-- url     : https://prove2.me/submissions/4654db00-d32f-4179-9dc9-5f0c1ac6c1cf

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w ell : Nat) (hw : 5 ≤ w) (hl1 : 1 ≤ ell) (hl3 : 3 * ell ≤ w - 2) :
    zClosedForm w (ell * w) = ell := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 5 := ⟨w - 5, by omega⟩
  have h1 : m + 5 - 1 = m + 4 := by omega
  have h2 : m + 5 - 2 = m + 3 := by omega
  rw [h2] at hl3
  unfold zClosedForm
  simp only [h1, h2]
  have hp : ell * (m + 5) / (m + 4) = ell := by
    apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith
  rw [hp]
  have e1 : ell * (m + 5) - ell * (m + 4) = ell := by
    rw [← Nat.mul_sub]; simp
  have e2 : (ell + 1) * (m + 3) - ell * (m + 5) = m + 3 - 2 * ell := by
    have : ell * (m + 5) ≤ (ell + 1) * (m + 3) := by nlinarith
    zify [this]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1, e2]; omega
