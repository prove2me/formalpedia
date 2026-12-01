-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshFiniteTruncationSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:54:58.676772+00:00
-- url     : https://prove2.me/submissions/0fbbb0cd-bc29-46e2-9eb4-c5fe84497970

import Mathlib
import Theorems.hex_fe.hex_40.Thm_Kyprianou_Ch06_WorkerC1_tsumTruncationSplitV3
open Filter Topology
set_option autoImplicit false

theorem solution (D : Nat → Real) (c : Real) (k : Nat)
    (hsumm : Summable D) :
    (c * ∑' i, D i) = (c * ∑' i, if i ≤ k then D i else 0) + (c * ∑' i, if i ≤ k then (0:Real) else D i) := by
  have h := Kyprianou.Ch06.WorkerC1.tsumTruncationSplitV3 D c (fun i => i ≤ k) hsumm
  simpa using h
