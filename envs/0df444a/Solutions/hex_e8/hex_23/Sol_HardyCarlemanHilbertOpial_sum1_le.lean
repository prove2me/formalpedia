-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:40:40.355607+00:00
-- url     : https://prove2.me/submissions/23305c19-4dbc-4659-a2d6-251c33a0765e

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) → sum1 f n ≤ sum1 g n := by
  intro n
  induction n with
  | zero => intro _; simp [sum1]
  | succ n ih =>
    intro h
    have h1 := ih (fun k hk hkn => h k hk (by omega))
    have h2 := h (n+1) (by omega) (Nat.le_refl _)
    simp only [sum1]
    omega
