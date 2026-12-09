-- Prove2me | Theorems.hex_2d.hex_70.Thm_RecoverabilityGeometryV2_maxSym_symm
-- name    : RecoverabilityGeometryV2.maxSym_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:45:18.857237+00:00
-- url     : https://prove2.me/theorems/2d70e924-7afa-58e6-8ed5-5b94aa962536
-- title:
--   Max Sym symm (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.maxSym_symm` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L116-L119

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.maxSym_symm (d : Nat -> Nat -> Int) (i j : Nat) :
    maxSym d i j = maxSym d j i := by sorry
