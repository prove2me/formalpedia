-- Prove2me | Theorems.hex_1d.hex_7e.Thm_Airr_9SJV2G_CliffordOddLocaliser_clifford_d3_capacity_bound
-- name    : Airr_9SJV2G.CliffordOddLocaliser.clifford_d3_capacity_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:33:48.487789+00:00
-- url     : https://prove2.me/theorems/1d7eb5ec-e3c4-5afa-b2e7-5e504a873de9
-- title:
--   Clifford d3 capacity bound: Conditional integer kernel-counting capacity bridge for the 3-matrix Clifford localiser (Theorem 2.1):
-- statement:
--   Conditional integer kernel-counting capacity bridge for the 3-matrix Clifford localiser (Theorem 2.1):
--       given `np + nn + kd = 2*n` and `kd + 4*nn >= 2*n`, concludes `np - nn <= 2 * floor(n / 2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SJV2G.CliffordOddLocaliser.clifford_d3_capacity_bound` from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L41-L47

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.clifford_d3_capacity_bound (n np nn kd : Nat)
    (htot : np + nn + kd = 2 * n)
    (hker : kd + 4 * nn ≥ 2 * n) :
    (np : Int) - (nn : Int) ≤ 2 * ((n / 2 : Nat) : Int) := by sorry
