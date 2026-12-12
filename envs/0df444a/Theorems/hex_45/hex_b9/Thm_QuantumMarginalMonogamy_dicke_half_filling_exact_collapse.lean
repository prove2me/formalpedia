-- Prove2me | Theorems.hex_45.hex_b9.Thm_QuantumMarginalMonogamy_dicke_half_filling_exact_collapse
-- name    : QuantumMarginalMonogamy.dicke_half_filling_exact_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:01:57.969676+00:00
-- url     : https://prove2.me/theorems/45b928f1-920f-50fb-ae7e-1231e3efd1f9
-- title:
--   Dicke half filling exact collapse: Theorem 3.1(e): Exact half-filling collapse of even-n Dicke state D_{2m}^m:
-- statement:
--   Theorem 3.1(e): Exact half-filling collapse of even-n Dicke state D_{2m}^m:
--       rational concurrence C = 1/(n-1), Q_MW = 1, and residual tangle fraction (n-2)/(n-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.dicke_half_filling_exact_collapse` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L324-L341

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.dicke_half_filling_exact_collapse (m : Int) (hm : 2 ≤ m) :
    let n := 2 * m
    let u := m * (n - m)
    let r := m * (m - 1)
    r ^ 2 = u * (u - (n - 1)) ∧
    u + r = m * (n - 1) ∧
    (2 * u) = n * (u + r) / (n - 1) ∧
    (n - 1) ^ 2 - (n - 1) = (n - 1) * (n - 2) := by sorry
