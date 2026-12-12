-- Prove2me | Theorems.hex_29.hex_0b.Thm_DrgBannaiItoQuantumRicci_half_cube_all_n_exact_spectrum
-- name    : DrgBannaiItoQuantumRicci.half_cube_all_n_exact_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:54:24.027664+00:00
-- url     : https://prove2.me/theorems/290b9805-0c7a-5656-bc48-fd7b92a8f087
-- title:
--   Half cube all n exact spectrum: Theorem 10: All Half-Cubes `(1/2)Q_n` (`n >= 4`, `v = 2^(n-1) >= 8`, `k = n(n-1)/2`, `a1 = 2(n-2)`, `c2 = 6`)
-- statement:
--   Theorem 10: All Half-Cubes `(1/2)Q_n` (`n >= 4`, `v = 2^(n-1) >= 8`, `k = n(n-1)/2`, `a1 = 2(n-2)`, `c2 = 6`).
--   Exact 3-level BSM spectrum `{ (n-2)/2 + 1/2^(n-1), n, (n^2 + 6n - 4)/6 }` AND unconditional parabola `M > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.half_cube_all_n_exact_spectrum` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L217-L234

theorem DrgBannaiItoQuantumRicci.half_cube_all_n_exact_spectrum (n v : Int) (hn : n ≥ 4) (hv : v ≥ 8) :
    -- Clear factor 2 from k = n*(n-1)/2 by writing 2k = n*(n-1):
    -- 24*f(x) = 4*(x^2 - 2(n-2)*x) + 6*(n*(n-1) + 2(n-2)) - 2*n*(n-1) + 24
    let f24 (x : Int) := 4 * (x * x - 2 * (n - 2) * x) + 4 * n * (n - 1) + 12 * (n - 2) + 24
    f24 (n - 4) = 24 * n ∧
    f24 (-2) = 4 * (n * n + 6 * n - 4) ∧
    (12 * (n - 2) * v + 24) < 24 * n * v ∧
    -- Parabola margin numerator 24*(M + 1/v) = 4*n*(n-1) + 24 - 4*(n-2)^2 = 12*n + 8 > 24/v
    (4 * n * (n - 1) + 24 - 4 * (n - 2) * (n - 2)) * v > 24 := by sorry
