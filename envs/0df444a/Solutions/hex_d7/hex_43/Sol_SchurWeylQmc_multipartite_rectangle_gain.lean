-- Prove2me | solution 1 for SchurWeylQmc.multipartite_rectangle_gain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:07:20.718108+00:00
-- url     : https://prove2.me/submissions/e4387e35-9685-4ea2-9bfc-2ea203977da0

import Mathlib.Tactic

theorem solution (a r : Int) :
    r * (a * (a - 1)) - (r * (a * (a - 1)) - a * (r * (r - 1))) = a * r * (r - 1) := by ring
