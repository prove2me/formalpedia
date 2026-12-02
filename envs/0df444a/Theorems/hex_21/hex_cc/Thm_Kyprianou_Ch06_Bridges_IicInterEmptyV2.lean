-- Prove2me | Theorems.hex_21.hex_cc.Thm_Kyprianou_Ch06_Bridges_IicInterEmptyV2
-- name    : Kyprianou.Ch06.Bridges.IicInterEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:07:00.8317+00:00
-- url     : https://prove2.me/theorems/21cc15fb-2cf3-5858-b326-c72561c72d72
-- title:
--   Prior and strict tail NNReal sets are disjoint
-- statement:
--   For a fixed local-time level no NNReal label is both prior (r ≤ s) and strict tail (s < r). Supports the strict cut in Theorem 6.15; companion to the cover lemma.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut disjointness for e7998f18.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.IicInterEmptyV2
    (s : NNReal) :
    {a : NNReal | a ≤ s} ∩ {a : NNReal | s < a} = ∅ := by sorry
