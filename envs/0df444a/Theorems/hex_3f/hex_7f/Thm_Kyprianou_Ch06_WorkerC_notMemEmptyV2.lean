-- Prove2me | Theorems.hex_3f.hex_7f.Thm_Kyprianou_Ch06_WorkerC_notMemEmptyV2
-- name    : Kyprianou.Ch06.WorkerC.notMemEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:04:24.732295+00:00
-- url     : https://prove2.me/theorems/3f7f2a1b-8889-5eaa-ba9f-5bb93c93d265
-- title:
--   Nothing in empty set
-- statement:
--   No element lies in the empty set; for contact-count empty strata.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; empty stratum.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.notMemEmptyV2
    {alpha : Type} (a : alpha) : a ∉ (∅ : Set alpha) := by sorry
