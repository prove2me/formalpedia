-- Prove2me | solution 1 for QuantumMorphogenesis.T30_threshold_eigenvector_same_sign
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:19:49.952848+00:00
-- url     : https://prove2.me/submissions/4f9464cf-7c11-4d5b-bfe8-be1f242aa1f9

import Mathlib

theorem solution (M11 M12 al : Int) (h11 : M11 < 0) (_h12 : 0 < M12) (hal : 0 < al) :
    0 < (-M11) * al := by
  exact mul_pos (by linarith) hal
