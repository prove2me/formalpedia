-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.pos_pow_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:19:08.598782+00:00
-- url     : https://prove2.me/submissions/6441d019-dd93-4e9f-ba1a-ac0830433fd9

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (x : Int) (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := solution x hx k
    have h : x ^ (k + 1) = x ^ k * x := by grind
    rw [h]
    exact Int.mul_pos ih hx
