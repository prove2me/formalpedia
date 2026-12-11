-- Prove2me | solution 1 for YM190.add_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:48:33.138225+00:00
-- url     : https://prove2.me/submissions/9787f795-5cae-4723-bb45-6c1eec96acde

import Mathlib

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := Nat.add_mul a b c
