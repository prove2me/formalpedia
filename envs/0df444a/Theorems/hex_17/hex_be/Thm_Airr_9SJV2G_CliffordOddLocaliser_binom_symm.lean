-- Prove2me | Theorems.hex_17.hex_be.Thm_Airr_9SJV2G_CliffordOddLocaliser_binom_symm
-- name    : Airr_9SJV2G.CliffordOddLocaliser.binom_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:36:37.670127+00:00
-- url     : https://prove2.me/theorems/17bef0d9-6668-5685-8f0a-d50f1e715450
-- title:
--   Binom symm (ARR-2026-0T8VR98ND49SJV2G)
-- statement:
--   Formalized theorem `Airr_9SJV2G.CliffordOddLocaliser.binom_symm` from **Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers** (`ARR-2026-0T8VR98ND49SJV2G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L250-L270

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.binom_symm (n k : Nat) (hk : k ≤ n) : binom n (n - k) = binom n k := by sorry
