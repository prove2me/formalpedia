-- Prove2me | solution 2 for ForgottenOrderV2.qutrit_gap_eq_trace_plus_mid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:30:52.52382+00:00
-- url     : https://prove2.me/submissions/dbc4ad18-93b7-44ae-955b-a8ca8c905745

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    2 * imax (l1 - l2) (l2 - l3) = (iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2 := by
  unfold imax iabs
  split <;> split <;> split <;> split <;> omega
