-- Prove2me | solution 1 for ForgottenOrderV2.qutrit_gap_eq_trace_plus_mid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:29:59.636343+00:00
-- url     : https://prove2.me/submissions/3c53ef4d-8c29-4fd6-a421-f7f3d0808073

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    2 * imax (l1 - l2) (l2 - l3) = (iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2 := by
  unfold imax iabs; repeat (split)
  all_goals omega
