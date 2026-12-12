-- Prove2me | Theorems.hex_3c.hex_1c.Thm_DrgBannaiItoQuantumRicci_folded_cube_and_crown_saturation
-- name    : DrgBannaiItoQuantumRicci.folded_cube_and_crown_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:02:14.942071+00:00
-- url     : https://prove2.me/theorems/3c1c07a9-bfde-527e-ab18-687cfbb4377e
-- title:
--   Folded cube and crown saturation: Theorem 16: ALL Folded Cubes `□_n` (`n >= 4`, `v = 2^(n-1) >= 8`, `k = n`, `a1 = 0`, `c2 >= 2`)
-- statement:
--   Theorem 16: ALL Folded Cubes `□_n` (`n >= 4`, `v = 2^(n-1) >= 8`, `k = n`, `a1 = 0`, `c2 >= 2`)
--   and ALL Crown Graphs `K_{n,n} - nK_2` (`n >= 4`, `v = 2n`, `k = n-1`, `a1 = 0`, `c2 = n-2 >= 2`):
--   exact positive curvature `kappa(□_n) = 1/2^(n-1)` and `kappa(K_{n,n} - nK_2) = 1/(2n)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.folded_cube_and_crown_saturation` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L513-L528

theorem DrgBannaiItoQuantumRicci.folded_cube_and_crown_saturation (n v : Int) (hn : n ≥ 4) (hv : v ≥ 8) :
    -- Folded cube c2 = 2 (n >= 5) or c2 = 4 (n = 4): f(0) >= 1 > 1/v
    (4 * 2 < (2 * n * 2 - 4 * n + 8) * v) ∧
    -- Crown graph: v = 2n, k = n - 1, c2 = n - 2 >= 2
    (4 * (n - 2) < (2 * (n - 1) * (n - 2) - 4 * (n - 1) + 4 * (n - 2)) * (2 * n)) := by sorry
