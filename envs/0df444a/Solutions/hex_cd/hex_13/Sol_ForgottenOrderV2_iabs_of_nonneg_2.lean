-- Prove2me | solution 2 for ForgottenOrderV2.iabs_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:30:24.521237+00:00
-- url     : https://prove2.me/submissions/ee265707-64a8-4c29-ab3c-b0e78dd54d54

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution {x : Int} (h : 0 ≤ x) : iabs x = x := by
  unfold iabs
  split <;> omega
