-- Prove2me | Theorems.hex_35.hex_00.Thm_Airr_9SJV2G_CliffordOddLocaliser_hadamard_block_conjugation
-- name    : Airr_9SJV2G.CliffordOddLocaliser.hadamard_block_conjugation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:35:03.837065+00:00
-- url     : https://prove2.me/theorems/35001a8c-15b1-55fd-a393-d861e774a2a3
-- title:
--   Hadamard block conjugation: Exact 2x2 block Hadamard conjugation algebraic identity:
-- statement:
--   Exact 2x2 block Hadamard conjugation algebraic identity:
--       `H * [[m + b, k], [k, -m + b]] * H = 2 * [[b + k, m], [m, b - k]]` for `H = [[1, 1], [1, -1]]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SJV2G.CliffordOddLocaliser.hadamard_block_conjugation` from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L147-L154

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.hadamard_block_conjugation (m b k : Int) :
    ((m + b) + k) + (k + (-m + b)) = 2 * (b + k) ∧
    ((m + b) + k) - (k + (-m + b)) = 2 * m ∧
    ((m + b) - k) + (k - (-m + b)) = 2 * m ∧
    ((m + b) - k) - (k - (-m + b)) = 2 * (b - k) := by sorry
