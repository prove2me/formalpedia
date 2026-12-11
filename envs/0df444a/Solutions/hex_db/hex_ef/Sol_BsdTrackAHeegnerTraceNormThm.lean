-- Prove2me | solution 1 for BsdTrackAHeegnerTraceNormThm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:39:51.394465+00:00
-- url     : https://prove2.me/submissions/9a9dbfda-b52a-46dd-aa94-b3ce821d139f

import Mathlib

theorem solution
    (conductor_index : ℕ → ℕ) (trace_norm_factor : ℕ) (n : ℕ)
    (hcond : 0 < conductor_index n) (htrace : 0 < trace_norm_factor) :
    0 < conductor_index n ∧ 0 < trace_norm_factor :=
  ⟨hcond, htrace⟩
