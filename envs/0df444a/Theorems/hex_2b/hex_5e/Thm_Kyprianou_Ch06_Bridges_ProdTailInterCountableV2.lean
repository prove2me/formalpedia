-- Prove2me | Theorems.hex_2b.hex_5e.Thm_Kyprianou_Ch06_Bridges_ProdTailInterCountableV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailInterCountableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:47:07.595223+00:00
-- url     : https://prove2.me/theorems/2b5e430b-aba7-588b-a089-80307ca92989
-- title:
--   Strict tail intersection preserves countability
-- statement:
--   Intersecting a countable marked set with the strict tail preserves countability; supports finite-long-mark counting for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: tail intersection countability.

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailInterCountableV2
    (E : Type) (s : NNReal) (A : Set (NNReal × E)) (hA : A.Countable) :
    (A ∩ {a | s < a.1}).Countable := by sorry
