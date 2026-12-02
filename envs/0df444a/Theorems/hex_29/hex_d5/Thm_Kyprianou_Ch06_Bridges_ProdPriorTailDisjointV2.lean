-- Prove2me | Theorems.hex_29.hex_d5.Thm_Kyprianou_Ch06_Bridges_ProdPriorTailDisjointV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorTailDisjointV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:18:44.218152+00:00
-- url     : https://prove2.me/theorems/29d5fcaa-4760-5138-9a75-c3a7f2a75d9a
-- title:
--   Prior and tail marked sets are disjoint
-- statement:
--   The prior and strict-tail marked sets are disjoint. Supplies the Disjoint hypothesis for restrict-sum splitting in e7998f18.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; prior-tail disjointness.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorTailDisjointV2
    (E : Type) (s : NNReal) :
    Disjoint {a : NNReal × E | a.1 ≤ s} {a : NNReal × E | s < a.1} := by sorry
