-- Prove2me | solution 1 for YmPotentialScreening.add_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:29:40.499075+00:00
-- url     : https://prove2.me/submissions/c10a43da-8202-467d-9090-533bc099c257

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
