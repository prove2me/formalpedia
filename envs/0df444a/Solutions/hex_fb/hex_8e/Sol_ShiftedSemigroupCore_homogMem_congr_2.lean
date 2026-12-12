-- Prove2me | solution 2 for ShiftedSemigroupCore.homogMem_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:59:03.628482+00:00
-- url     : https://prove2.me/submissions/185cfff6-e874-4c0c-9e93-243a420ce836

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {A B : Nat → Prop} {c p x : Nat}
    (heq : ∀ a, A a ↔ B a) (h : HomogMem A c p x) : HomogMem B c p x := by
  induction h with
  | zero => exact HomogMem.zero
  | step0 _ ih => exact HomogMem.step0 ih
  | stepA ha hac _ ih => exact HomogMem.stepA ((heq _).mp ha) hac ih
