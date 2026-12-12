-- Prove2me | Theorems.hex_30.hex_fe.Thm_QuantumMarginalMonogamy_universal_i_concurrence_polygon_all_n_d
-- name    : QuantumMarginalMonogamy.universal_i_concurrence_polygon_all_n_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:03:52.21364+00:00
-- url     : https://prove2.me/theorems/30fead93-6f7b-53c4-856e-e0a97b82c1c1
-- title:
--   Universal i concurrence polygon all n d (ARR-2026-4NKM0KEQFD8NZR4H)
-- statement:
--   Formalized theorem `QuantumMarginalMonogamy.universal_i_concurrence_polygon_all_n_d` from **Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry** (`ARR-2026-4NKM0KEQFD8NZR4H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L496-L512

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.universal_i_concurrence_polygon_all_n_d {α : Type}
    (S : List α → Int) (k : α) (rest : List α)
    (h_nil : S [] = 0)
    (h_pair : ∀ (x : α) (xs : List α), S (x :: xs) ≤ S [x] + S xs)
    (h_pure : S [k] = S rest) :
    2 * S [k] ≤ sumList (rest.map (fun x => 2 * S [x])) := by sorry
