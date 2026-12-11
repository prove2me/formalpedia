-- Prove2me | solution 2 for YmCoexistence.le_add_right_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:16:51.360017+00:00
-- url     : https://prove2.me/submissions/94cf43b9-e3a0-4fb4-bfa4-edd163fbaa49

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le_trans ih (Nat.le_succ (a + k))
