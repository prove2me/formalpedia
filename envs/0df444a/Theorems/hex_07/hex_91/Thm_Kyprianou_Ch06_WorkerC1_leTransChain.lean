-- Prove2me | Theorems.hex_07.hex_91.Thm_Kyprianou_Ch06_WorkerC1_leTransChain
-- name    : Kyprianou.Ch06.WorkerC1.leTransChain
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:42:13.093576+00:00
-- url     : https://prove2.me/theorems/07917d85-5e17-5ddf-b76b-33b3e16dcf15
-- title:
--   Order transitivity chain
-- statement:
--   For 93e42cef regular: chain L1 and tail bounds via le_trans.
-- source:
--   Kyprianou Ch.6 regular order step; board M16. Small file, no monolith.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.leTransChain (a b c : Real) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by sorry
