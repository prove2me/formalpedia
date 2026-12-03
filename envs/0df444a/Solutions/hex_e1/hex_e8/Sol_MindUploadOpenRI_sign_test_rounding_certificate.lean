-- Prove2me | solution 1 for MindUploadOpenRI.sign_test_rounding_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:49.75616+00:00
-- url     : https://prove2.me/submissions/4f27000f-d2d5-4ec4-8abf-a8a8a5242c32

import Mathlib.Data.Nat.Basic

set_option autoImplicit false

theorem solution (p d scale : ℕ) (hd : 0 < d) (hp : p ≤ d) :
    let r := (2 * scale * p + d) / (2 * d)
    2 * d * r ≤ 2 * scale * p + d ∧
      2 * scale * p < 2 * d * r + d ∧ r ≤ scale := by
  dsimp
  have hden : 0 < 2 * d := Nat.mul_pos (by decide) hd
  refine ⟨Nat.mul_div_le _ _, ?_, ?_⟩
  · have hr := Nat.mod_lt (2 * scale * p + d) hden
    have he := Nat.mod_add_div (2 * scale * p + d) (2 * d)
    omega
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hden).2
    calc
      2 * scale * p + d ≤ 2 * scale * d + d :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (2 * scale) hp) d
      _ < 2 * scale * d + 2 * d := Nat.add_lt_add_left (by omega) _
      _ = (scale + 1) * (2 * d) := by
        rw [Nat.add_mul, Nat.one_mul]
        congr 1
        ac_rfl
