-- Prove2me | solution 1 for ParityEntropyCodeV3.sumRange_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:54:55.177981+00:00
-- url     : https://prove2.me/submissions/7a2077bb-130e-4eab-adbe-7878f0d2a040

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (m : Nat) (f g : Nat -> Int) :
    sumRange m (fun x => f x + g x) = sumRange m f + sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]; omega
