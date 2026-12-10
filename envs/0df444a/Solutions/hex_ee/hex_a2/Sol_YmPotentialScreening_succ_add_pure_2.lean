-- Prove2me | solution 2 for YmPotentialScreening.succ_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:29:02.235545+00:00
-- url     : https://prove2.me/submissions/5bc83fa6-0dc5-45ba-802e-3bcb3e9c7ef7

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem solution (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
