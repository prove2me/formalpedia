-- Prove2me | solution 1 for CovariantQECGeometry.dicke_half_filled_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:54:23.989874+00:00
-- url     : https://prove2.me/submissions/8a17ed2f-2ea7-4b08-a530-82dc7296ebd3

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (k m : Int) :
    let n := 2 * k + m
    let a := (n - k) * (n - (k + m))
    let b := k * (k + m)
    a = b ∧ 4 * (a + b) = 2 * (n ^ 2 - m ^ 2) ∧ 16 * a * b = (n ^ 2 - m ^ 2) ^ 2 := by
  grind
