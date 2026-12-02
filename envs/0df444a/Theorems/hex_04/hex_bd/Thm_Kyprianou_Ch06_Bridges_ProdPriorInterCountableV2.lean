-- Prove2me | Theorems.hex_04.hex_bd.Thm_Kyprianou_Ch06_Bridges_ProdPriorInterCountableV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorInterCountableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:49:03.561497+00:00
-- url     : https://prove2.me/theorems/04bd8603-1370-5a84-a80d-eb86fc5395d8
-- title:
--   Prior intersection preserves countability
-- statement:
--   Intersecting a countable marked set with the prior labels preserves countability; supports prior configuration counting for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: prior intersection countability.

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorInterCountableV2
    (E : Type) (s : NNReal) (A : Set (NNReal × E)) (hA : A.Countable) :
    (A ∩ {a : NNReal × E | a.1 ≤ s}).Countable := by sorry
