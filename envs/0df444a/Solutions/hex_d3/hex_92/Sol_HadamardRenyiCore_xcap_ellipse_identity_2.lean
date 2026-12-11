-- Prove2me | solution 2 for HadamardRenyiCore.xcap_ellipse_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:00:54.926226+00:00
-- url     : https://prove2.me/submissions/bb75db8f-cd57-4d27-a1ea-8ca263e66d10

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s x y : Int) :
    2 * ((s * s) * (x * x)) + (s * s) * (y * y) - 4 * (s * x * y) =
      2 * ((s * x - y) * (s * x - y)) + (s * s - 2) * (y * y) := by grind
