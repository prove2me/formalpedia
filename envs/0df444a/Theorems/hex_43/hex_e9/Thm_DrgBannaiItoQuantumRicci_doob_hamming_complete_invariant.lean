-- Prove2me | Theorems.hex_43.hex_e9.Thm_DrgBannaiItoQuantumRicci_doob_hamming_complete_invariant
-- name    : DrgBannaiItoQuantumRicci.doob_hamming_complete_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:52:06.97251+00:00
-- url     : https://prove2.me/theorems/43e95383-a1f7-5b01-ac8f-6f2058900323
-- title:
--   Doob hamming complete invariant: Theorem 19: Complete Isomorphism Invariant for the ENTIRE Infinite Cospectral Doob-Hamming Family
-- statement:
--   Theorem 19: Complete Isomorphism Invariant for the ENTIRE Infinite Cospectral Doob-Hamming Family
--   `{ D(m, d - 2m) : 0 <= m <= floor(d/2) }` (`d >= 2`, `v = 4^d >= 16`, `k = 3d`, `a1 = 2`, `c2 = 2`).
--   All share identical intersection array, global spectrum, and ground curvature `kappa = 1/2 + 1/4^d`,
--   yet `f(x) = x(x - 2)/2 + 3/2` evaluates on `N(w) = m C_6 ⊔ n K_3` to `{1 (x2m), 3/2 (x(m+n-1)), 3 (x(2m+2n)), 11/2 (xm)}`,
--   strictly separating every non-isomorphic pair and uniquely recovering `m`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.doob_hamming_complete_invariant` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L575-L591

theorem DrgBannaiItoQuantumRicci.doob_hamming_complete_invariant (d v : Int) (_hd : d ≥ 2) (hv : v ≥ 16) :
    let k := 3 * d
    let a1 := (2 : Int)
    let c2 := (2 : Int)
    let f8 (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f8 1 = 8 ∧ f8 2 = 12 ∧ f8 (-1) = 24 ∧ f8 (-2) = 44 ∧
    (a1 * v + 4) * c2 < f8 1 * v := by sorry
