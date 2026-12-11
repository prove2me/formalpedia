-- Prove2me | solution 1 for OV96.lagrange_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:15:11.72707+00:00
-- url     : https://prove2.me/submissions/e3141b27-132a-4a06-8339-c0f243bd6780

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (u v A B C : Int) (hAB : C * C ≤ A * B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (u * v + C) * (u * v + C) ≤ (u * u + A) * (v * v + B) := by
  have sq : ∀ a : Int, 0 ≤ a * a := fun a => by
    rcases Int.le_total 0 a with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
      grind
  have hP : 0 ≤ u * u * B := Int.mul_nonneg (sq u) hB
  have hQ : 0 ≤ A * (v * v) := Int.mul_nonneg hA (sq v)
  have hm : (u*v*C) * (u*v*C) ≤ (u*u*B) * (A*(v*v)) := by
    have := Int.mul_le_mul_of_nonneg_left hAB (sq (u*v))
    grind
  have key : 2 * (u*v*C) ≤ u*u*B + A*(v*v) := by
    refine Int.not_lt.mp ?_
    intro hc2
    have s0 : 0 ≤ u*u*B + A*(v*v) := by omega
    have ha := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hc2) s0
    have hb := Int.mul_lt_mul_of_pos_right hc2 (show 0 < 2 * (u*v*C) by omega)
    have hs := sq (u*u*B - A*(v*v))
    grind
  grind
