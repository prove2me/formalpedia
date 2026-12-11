-- Prove2me | solution 3 for HadamardRenyiCore.xcap_ellipse_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:06:56.14073+00:00
-- url     : https://prove2.me/submissions/58ff0840-e766-4921-b1e7-f2aab281c752

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s x y : Int) :
    2 * ((s * s) * (x * x)) + (s * s) * (y * y) - 4 * (s * x * y) =
      2 * ((s * x - y) * (s * x - y)) + (s * s - 2) * (y * y) := by ring
