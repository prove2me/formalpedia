-- Prove2me | solution 1 for Width3Beyond3Tenths.thm31_concave_quad_endpoint_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:26:20.147949+00:00
-- url     : https://prove2.me/submissions/ede94f99-c9df-448f-a45a-1c12ad087d7c

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Mathlib.Tactic

open Width3Beyond3Tenths
theorem solution
    (A B C wlo w whi T : Int)
    (hC : 0 ≤ C) (h1 : wlo ≤ w) (h2 : w ≤ whi)
    (hlo : T < (A - wlo) * (B + C * wlo))
    (hhi : T < (A - whi) * (B + C * whi)) :
    T < (A - w) * (B + C * w) := by
  rcases eq_or_lt_of_le h1 with h | h
  · subst h; exact hlo
  rcases eq_or_lt_of_le h2 with h' | h'
  · subst h'; exact hhi
  have key : (whi - wlo) * ((A - w) * (B + C * w)) =
      (whi - w) * ((A - wlo) * (B + C * wlo)) + (w - wlo) * ((A - whi) * (B + C * whi))
      + (whi - wlo) * (C * ((w - wlo) * (whi - w))) := by ring
  have hp : 0 ≤ (whi - wlo) * (C * ((w - wlo) * (whi - w))) := by
    have : 0 < whi - wlo := by linarith
    have : 0 ≤ (w - wlo) * (whi - w) := mul_nonneg (by linarith) (by linarith)
    positivity
  have a1 : (whi - w) * T < (whi - w) * ((A - wlo) * (B + C * wlo)) := mul_lt_mul_of_pos_left hlo (by linarith)
  have a2 : (w - wlo) * T < (w - wlo) * ((A - whi) * (B + C * whi)) := mul_lt_mul_of_pos_left hhi (by linarith)
  have : (whi - wlo) * T < (whi - wlo) * ((A - w) * (B + C * w)) := by nlinarith
  exact lt_of_mul_lt_mul_left this (by linarith)
