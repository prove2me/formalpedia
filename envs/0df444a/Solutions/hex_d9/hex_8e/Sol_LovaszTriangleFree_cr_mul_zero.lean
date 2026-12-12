-- Prove2me | solution 1 for LovaszTriangleFree.cr_mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:43:57.517148+00:00
-- url     : https://prove2.me/submissions/22442686-9d01-486b-8708-b1e8a1513421

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution {R : Type} (C : CommRingLite R) (a : R) :
    C.mul a C.zero = C.zero := by
  have h : C.mul a C.zero = C.add (C.mul a C.zero) (C.mul a C.zero) := by
    rw [← C.left_distrib, C.zero_add]
  have h2 := C.add_left_neg (C.mul a C.zero)
  calc C.mul a C.zero = C.add C.zero (C.mul a C.zero) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.mul a C.zero)) (C.mul a C.zero)) (C.mul a C.zero) := by rw [h2]
    _ = C.add (C.neg (C.mul a C.zero)) (C.add (C.mul a C.zero) (C.mul a C.zero)) := C.add_assoc _ _ _
    _ = C.add (C.neg (C.mul a C.zero)) (C.mul a C.zero) := by rw [← h]
    _ = C.zero := h2
