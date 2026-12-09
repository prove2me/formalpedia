-- Prove2me | Theorems.hex_1f.hex_30.Thm_QuantumInertia_thm2_connected_family_separation_and_schur
-- name    : QuantumInertia.thm2_connected_family_separation_and_schur
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T21:32:41.762563+00:00
-- url     : https://prove2.me/theorems/1f30b4dc-bbb7-578b-b382-0c32722ecb64
-- title:
--   Thm2 connected family separation and schur: Theorem 2: Connected family `G_m = K_1 join m*(K_3 x K_2)` exact linear Cvetkovic gaps
-- statement:
--   Theorem 2: Connected family `G_m = K_1 join m*(K_3 x K_2)` exact linear Cvetkovic gaps
--       (`4m - 3m = m`, `3m - 2m = m`), Elphick-Wocjan 4-chromaticity threshold separation for all
--       `m >= 1` (`3m + 1 <= 2*(2m)`, strict for `m >= 2`, and `2*(2m) < 4m + 1`), and positive
--       definiteness of the `K_t` Schur complement `I_t + (2m - 1) J_t` for `m >= 1, t >= 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumInertia.thm2_connected_family_separation_and_schur` from `src/lean/QuantumInertiaCore.lean` (`ARR-2026-243KKQHSJC9XBB64`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Persistence and Connected Linear Separation of Spectral Inertia Bounds Across Real, Complex, and Quaternionic Connections", AIRR.SCIENCE record ARR-2026-243KKQHSJC9XBB64, https://airr.science/papers/ARR-2026-243KKQHSJC9XBB64/ â€” src/lean/QuantumInertiaCore.lean#L73-L91

import Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64

open QuantumInertia QuantumInertia.ZG

theorem QuantumInertia.thm2_connected_family_separation_and_schur (m t : Int) :
    (4 * m - 3 * m = m) ∧
    (3 * m - 2 * m = m) ∧
    (m ≥ 1 → 3 * m + 1 ≤ 2 * (2 * m)) ∧
    (m ≥ 2 → 3 * m + 1 < 2 * (2 * m)) ∧
    (m ≥ 1 → 2 * (2 * m) < 4 * m + 1) ∧
    (m ≥ 1 → t ≥ 1 → 0 < 1 + t * (2 * m - 1)) := by sorry
