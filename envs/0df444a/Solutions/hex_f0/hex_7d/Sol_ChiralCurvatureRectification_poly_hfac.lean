-- Prove2me | solution 1 for ChiralCurvatureRectification.poly_hfac
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:17:06.60827+00:00
-- url     : https://prove2.me/submissions/c47e0d26-9812-4d25-8f7c-8f29d8fd3c2e

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega
theorem solution (N D : Int) :
    2 * (N + D) ^ 3 - 27 * N ^ 2 * D =
    (D - 2 * N) * (-N * N + 10 * N * D + 2 * D * D) := by ring
