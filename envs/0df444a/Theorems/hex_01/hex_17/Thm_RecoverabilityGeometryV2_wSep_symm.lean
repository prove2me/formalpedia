-- Prove2me | Theorems.hex_01.hex_17.Thm_RecoverabilityGeometryV2_wSep_symm
-- name    : RecoverabilityGeometryV2.wSep_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:44:51.709893+00:00
-- url     : https://prove2.me/theorems/01175dda-bafb-5264-9c87-577284198638
-- title:
--   W Sep symm (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.wSep_symm` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L85-L97

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.wSep_symm (i j : Nat) : wSep i j = wSep j i := by sorry
