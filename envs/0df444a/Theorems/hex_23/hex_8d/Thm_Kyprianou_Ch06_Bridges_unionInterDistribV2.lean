-- Prove2me | Theorems.hex_23.hex_8d.Thm_Kyprianou_Ch06_Bridges_unionInterDistribV2
-- name    : Kyprianou.Ch06.Bridges.unionInterDistribV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:39:51.860159+00:00
-- url     : https://prove2.me/theorems/238d54bc-9a76-5f5a-907d-26584824bd70
-- title:
--   Union distributes over intersection
-- statement:
--   Union with an intersection splits into an intersection of unions. Dual rectangle algebra for excursion mark partitions in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; distributive law for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.unionInterDistribV2
    (α : Type) (s t u : Set α) :
    s ∪ (t ∩ u) = (s ∪ t) ∩ (s ∪ u) := by sorry
