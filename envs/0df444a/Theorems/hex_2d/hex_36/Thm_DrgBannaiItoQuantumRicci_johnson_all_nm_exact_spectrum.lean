-- Prove2me | Theorems.hex_2d.hex_36.Thm_DrgBannaiItoQuantumRicci_johnson_all_nm_exact_spectrum
-- name    : DrgBannaiItoQuantumRicci.johnson_all_nm_exact_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:54:09.36038+00:00
-- url     : https://prove2.me/theorems/2d36cff9-3606-5003-993a-5562129c37ec
-- title:
--   Johnson all nm exact spectrum: Theorem 9: All Johnson graphs `J(n, m)` (`m >= 2`, `r = n - m >= 2`, `k = m*r`, `a1 = m + r - 2`, `c2 = 4`)
-- statement:
--   Theorem 9: All Johnson graphs `J(n, m)` (`m >= 2`, `r = n - m >= 2`, `k = m*r`, `a1 = m + r - 2`, `c2 = 4`).
--   With `N(w) ≅ K_m □ K_r`, `spec(A|_{1^perp}) = {m-2, r-2, -2}`. Every excited eigenvalue strictly exceeds
--   `a1/4 + 1 > a1/4 + 1/v`, proving exact `kappa(J(n, m)) = (n-2)/4 + 1/C(n, m)` for ALL `2 <= m <= n-2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.johnson_all_nm_exact_spectrum` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L185-L215

theorem DrgBannaiItoQuantumRicci.johnson_all_nm_exact_spectrum (m r v : Int) (hm : m ≥ 2) (hr : r ≥ 2) (hv : v ≥ 6) :
    let k := m * r
    let a1 := m + r - 2
    let c2 := (4 : Int)
    let f16 (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f16 (m - 2) = 4 * a1 + 8 * r + 16 ∧
    f16 (r - 2) = 4 * a1 + 8 * m + 16 ∧
    f16 (-2)    = 4 * a1 + 4 * m * r + 8 * (m + r) + 16 ∧
    (a1 * v + 4) * c2 < f16 (m - 2) * v ∧
    (a1 * v + 4) * c2 < f16 (r - 2) * v ∧
    (a1 * v + 4) * c2 < f16 (-2) * v := by sorry
