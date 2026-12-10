-- Prove2me | solution 2 for YmActionUniversality.le_add_right_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:49:45.718762+00:00
-- url     : https://prove2.me/submissions/19d02c9c-8881-475f-9b7f-67e311c6787f

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le_trans ih (Nat.le_succ (a + k))
