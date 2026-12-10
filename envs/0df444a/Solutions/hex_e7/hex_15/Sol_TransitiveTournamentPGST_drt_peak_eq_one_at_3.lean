-- Prove2me | solution 1 for TransitiveTournamentPGST.drt_peak_eq_one_at_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:20:24.181191+00:00
-- url     : https://prove2.me/submissions/a2d344ac-f389-4fda-b11c-561ce03ddc5e

import Mathlib.Tactic

theorem solution :
    3 + 1 = (3 - 1) * (3 - 1) := by norm_num
