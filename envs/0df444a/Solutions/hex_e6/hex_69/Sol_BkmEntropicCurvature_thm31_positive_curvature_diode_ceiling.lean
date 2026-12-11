-- Prove2me | solution 1 for BkmEntropicCurvature.thm31_positive_curvature_diode_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:20:33.07551+00:00
-- url     : https://prove2.me/submissions/9ae0ea0f-0f0f-4c94-b3f8-391423524bd0

import Mathlib

theorem solution (N : Int) (hN : N >= 3) :
    (N * N - 2) - N * (N - 1) = N - 2 /\ N - 2 >= 1 := by
  constructor <;> nlinarith
