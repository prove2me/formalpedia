-- Prove2me | solution 1 for ForgottenOrderV2.iabs_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:28:08.517711+00:00
-- url     : https://prove2.me/submissions/e50a633d-0890-41b9-b254-4466385972aa

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution {x : Int} (h : 0 ≤ x) : ForgottenOrderV2.iabs x = x := by
  unfold ForgottenOrderV2.iabs; split <;> omega
