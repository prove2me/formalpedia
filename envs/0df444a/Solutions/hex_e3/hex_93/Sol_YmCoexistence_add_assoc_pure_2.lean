-- Prove2me | solution 2 for YmCoexistence.add_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:23:57.000188+00:00
-- url     : https://prove2.me/submissions/f98c2fd1-6970-4b45-8814-1dccee38029b

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
