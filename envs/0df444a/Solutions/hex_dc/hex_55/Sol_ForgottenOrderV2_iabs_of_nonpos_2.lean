-- Prove2me | solution 2 for ForgottenOrderV2.iabs_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:30:41.149347+00:00
-- url     : https://prove2.me/submissions/fe454007-3385-4f1d-ba5d-cc18a2597d42

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution {x : Int} (h : x ≤ 0) : iabs x = -x := by
  unfold iabs
  split <;> omega
