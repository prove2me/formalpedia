-- Prove2me | Theorems.hex_1b.hex_8c.Thm_RecoverabilityGeometryV2_int_sq_nonneg
-- name    : RecoverabilityGeometryV2.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:44:23.65365+00:00
-- url     : https://prove2.me/theorems/1b8cdee4-f7ab-5bf5-b156-5e8d2026c474
-- title:
--   Int sq nonneg (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.int_sq_nonneg` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L39-L46

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.int_sq_nonneg (x : Int) : 0 <= x * x := by sorry
