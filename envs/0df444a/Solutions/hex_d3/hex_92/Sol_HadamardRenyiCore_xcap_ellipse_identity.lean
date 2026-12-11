-- Prove2me | solution 1 for HadamardRenyiCore.xcap_ellipse_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:56:52.914934+00:00
-- url     : https://prove2.me/submissions/22b40635-bb63-4676-be63-fa32404a6b57

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s x y : Int) :
    2 * ((s * s) * (x * x)) + (s * s) * (y * y) - 4 * (s * x * y) =
      2 * ((s * x - y) * (s * x - y)) + (s * s - 2) * (y * y) := by ring
