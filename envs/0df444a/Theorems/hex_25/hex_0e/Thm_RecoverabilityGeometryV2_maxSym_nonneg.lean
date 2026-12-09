-- Prove2me | Theorems.hex_25.hex_0e.Thm_RecoverabilityGeometryV2_maxSym_nonneg
-- name    : RecoverabilityGeometryV2.maxSym_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:45:28.765688+00:00
-- url     : https://prove2.me/theorems/250eb93f-273d-5f8f-b86d-b35ebd004a82
-- title:
--   Max Sym nonneg (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.maxSym_nonneg` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L121-L126

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.maxSym_nonneg (d : Nat -> Nat -> Int) (hnn : ∀ u v, d u v >= 0) (i j : Nat) :
    maxSym d i j >= 0 := by sorry
