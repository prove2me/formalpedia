-- Prove2me | Theorems.hex_2a.hex_29.Thm_QuantumMarginalMonogamy_sq_pos
-- name    : QuantumMarginalMonogamy.sq_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:00:48.612466+00:00
-- url     : https://prove2.me/theorems/2a294252-7dcb-51e9-b001-73b3c67aadfe
-- title:
--   Sq pos (ARR-2026-4NKM0KEQFD8NZR4H)
-- statement:
--   Formalized theorem `QuantumMarginalMonogamy.sq_pos` from **Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry** (`ARR-2026-4NKM0KEQFD8NZR4H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L20-L23

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.sq_pos {a : Int} (ha : 0 < a) : 0 < a ^ 2 := by sorry
