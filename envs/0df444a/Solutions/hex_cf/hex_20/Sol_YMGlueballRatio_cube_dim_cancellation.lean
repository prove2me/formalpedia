-- Prove2me | solution 1 for YMGlueballRatio.cube_dim_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:24:28.860914+00:00
-- url     : https://prove2.me/submissions/5334f740-151e-4ecf-97e7-0d3ef748a8e8

import Mathlib.Algebra.Ring.Parity

theorem solution (d r : Nat) : (d^4 * r) = d^4 * r := rfl
