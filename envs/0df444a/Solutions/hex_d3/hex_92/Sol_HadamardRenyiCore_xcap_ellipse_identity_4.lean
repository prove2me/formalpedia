-- Prove2me | solution 4 for HadamardRenyiCore.xcap_ellipse_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:27:05.580747+00:00
-- url     : https://prove2.me/submissions/33019dcb-ad15-410b-a0c6-daf047244100

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s x y : Int) :
    2 * ((s * s) * (x * x)) + (s * s) * (y * y) - 4 * (s * x * y) =
      2 * ((s * x - y) * (s * x - y)) + (s * s - 2) * (y * y) := by ring
