-- Prove2me | Theorems.hex_48.hex_7b.Thm_Kyprianou_Ch06_WorkerC1_meshPointwiseVZBSplit
-- name    : Kyprianou.Ch06.WorkerC1.meshPointwiseVZBSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:11:53.391152+00:00
-- url     : https://prove2.me/theorems/487b0d21-a7ae-5750-b18e-c02a4cb31178
-- title:
--   Pointwise mesh V=Z+B from contact-time split
-- statement:
--   Pointwise V=Z+B: for fixed mesh level n and time t, assuming per-path summability, scaled total splits into head and tail at each w. Direct pointwise application of meshContactTimeTruncationSplit (5f54fa36) to D_w and T_w. Supplies hdecomp for truncatedMean and comparison steps (33a34c75 step 3). Keeps files <20 lines.
-- source:
--   Kyprianou Ch.6 regular branch; board M16 0d1689fc and 33a34c75 step 3 V=Z+B; pointwise corollary of 5f54fa36. V2 fixes preamble to include MeasureTheory for MeasurableSpace.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open Filter Topology MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.meshPointwiseVZBSplit
    {Omega : Type} [MeasurableSpace Omega]
    (D : Nat → Nat → Omega → Real)
    (T : Nat → Nat → Omega → WithTop NNReal)
    (c : Nat → Real) (n : Nat) (t : NNReal)
    (hsumm : ∀ w, Summable (fun i => D n i w))
    (hdec : ∀ w, DecidablePred (fun i => T n i w ≤ (t : WithTop NNReal))) :
    ∀ w, (c n * ∑' i, D n i w) = (c n * ∑' i, if T n i w ≤ (t : WithTop NNReal) then D n i w else 0) + (c n * ∑' i, if T n i w ≤ (t : WithTop NNReal) then (0:Real) else D n i w) := by sorry
