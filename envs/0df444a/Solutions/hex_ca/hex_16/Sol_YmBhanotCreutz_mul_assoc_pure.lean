-- Prove2me | solution 1 for YmBhanotCreutz.mul_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:44:45.467806+00:00
-- url     : https://prove2.me/submissions/78218f60-d432-4284-a7b9-23a664d79cb1

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC
import Theorems.hex_53.hex_95.Thm_YmBhanotCreutz_mul_add_pure

open YmBhanotCreutz

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, mul_add_pure]
