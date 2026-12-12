-- Prove2me | solution 2 for ForgottenOrderV2.qutrit_tax_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:31:32.040989+00:00
-- url     : https://prove2.me/submissions/b1a6ae10-fc41-4da0-a75c-0ed6f4bd781a

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    ((iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2 = (iabs l1 + iabs l2 + iabs l3)) ↔ l2 = 0 := by
  unfold iabs
  constructor <;> intro h
  · split at h <;> split at h <;> split at h <;> omega
  · subst h; split <;> split <;> split <;> omega
