-- Prove2me | Theorems.hex_01.hex_be.Thm_QuantumWassersteinQEC_telescoping_even_distance_bound
-- name    : QuantumWassersteinQEC.telescoping_even_distance_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:45:37.027825+00:00
-- url     : https://prove2.me/theorems/01be4581-e56f-53b2-a6a5-b546ec0bdfba
-- title:
--   Telescoping even distance bound: Exact telescoping operator-order sum for even Knill-Laflamme distance `δ = 2t` (`t ≥ 1`):
-- statement:
--   Exact telescoping operator-order sum for even Knill-Laflamme distance `δ = 2t` (`t ≥ 1`):
--       for `q 0 ≤ a 0 ≤ … ≤ q (t-1) ≤ a (t-1)`, the centered difference
--       `2 * (∑_{r<t} q r - ∑_{r<t-1} a r) - a (t-1)` lies in `[-a (t-1), +a (t-1)]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.telescoping_even_distance_bound` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L84-L132

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.telescoping_even_distance_bound (t : Nat) (ht : 1 ≤ t) (q a : Nat → Int)
    (h_qa : ∀ r, r < t → q r ≤ a r)
    (h_aq : ∀ r, r + 1 < t → a r ≤ q (r + 1))
    (hq0 : 0 ≤ q 0) :
    let sumQ := (List.range t).foldl (fun acc r => acc + q r) 0;
    let sumA := (List.range (t - 1)).foldl (fun acc r => acc + a r) 0;
    -a (t - 1) ≤ 2 * (sumQ - sumA) - a (t - 1) ∧
    2 * (sumQ - sumA) - a (t - 1) ≤ a (t - 1) := by sorry
