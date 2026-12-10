-- Prove2me | solution 1 for YmBhanotCreutz.add_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:42:58.261195+00:00
-- url     : https://prove2.me/submissions/62764aa4-b543-48dc-b502-d6bf403e8a47

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
