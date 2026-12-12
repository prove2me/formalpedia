-- Prove2me | solution 1 for ShiftedSemigroupCore.homogMem_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:16:52.063582+00:00
-- url     : https://prove2.me/submissions/35694cbd-db12-4457-89d1-7552a3ac38ce

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {A B : Nat → Prop} {c p x : Nat}
    (heq : ∀ a, A a ↔ B a) (h : HomogMem A c p x) : HomogMem B c p x := by
  induction h with
  | zero => exact HomogMem.zero
  | step0 _ ih => exact HomogMem.step0 ih
  | stepA ha hac _ ih => exact HomogMem.stepA ((heq _).1 ha) hac ih
