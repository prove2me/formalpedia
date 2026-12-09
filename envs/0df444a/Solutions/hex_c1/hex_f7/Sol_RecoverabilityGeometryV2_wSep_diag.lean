-- Prove2me | solution 1 for RecoverabilityGeometryV2.wSep_diag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:48:22.195776+00:00
-- url     : https://prove2.me/submissions/b86f5157-fa6c-481a-8525-6b49bbf61c83

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (i : Nat) : wSep i i = 0 := by
  simp [wSep]
