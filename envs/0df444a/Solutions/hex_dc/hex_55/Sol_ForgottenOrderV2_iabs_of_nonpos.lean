-- Prove2me | solution 1 for ForgottenOrderV2.iabs_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:30:00.230545+00:00
-- url     : https://prove2.me/submissions/6cb0bfdc-7bb3-4e58-8951-49d1d887a5c8

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution {x : Int} (h : x ≤ 0) : iabs x = -x := by
  unfold iabs; repeat (split)
  all_goals omega
