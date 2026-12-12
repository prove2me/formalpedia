-- Prove2me | solution 2 for LovaszTriangleFree.cr_mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:44:52.650121+00:00
-- url     : https://prove2.me/submissions/f8719d7a-c645-4709-94e5-b39ba2e862b8

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
import Theorems.hex_f4.hex_10.Thm_LovaszTriangleFree_cr_add_left_cancel
import Theorems.hex_f9.hex_39.Thm_LovaszTriangleFree_cr_add_zero

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution {R : Type} (C : CommRingLite R) (a : R) :
    C.mul a C.zero = C.zero := by
  have h : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add (C.mul a C.zero) C.zero := by
    rw [← C.left_distrib, C.zero_add, cr_add_zero]
  exact cr_add_left_cancel C h
