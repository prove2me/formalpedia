-- Prove2me | solution 1 for LovaszTriangleFree.cr_add_left_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:41:42.721967+00:00
-- url     : https://prove2.me/submissions/dea95813-ca4b-4981-b9f3-bce0202be7e7

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution {R : Type} (C : CommRingLite R) {a b c : R}
    (h : C.add a b = C.add a c) : b = c := by
  have h2 := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h2
  exact h2