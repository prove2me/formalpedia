-- Prove2me | Theorems.hex_1c.hex_99.Thm_RecoverabilityGeometryV2_int_sub_sq
-- name    : RecoverabilityGeometryV2.int_sub_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:44:34.366448+00:00
-- url     : https://prove2.me/theorems/1c994419-158f-50ef-86b9-1d3a02caee64
-- title:
--   Int sub sq (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.int_sub_sq` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L48-L51

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.int_sub_sq (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by sorry
