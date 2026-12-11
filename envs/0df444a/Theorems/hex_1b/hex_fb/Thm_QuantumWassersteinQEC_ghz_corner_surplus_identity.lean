-- Prove2me | Theorems.hex_1b.hex_fb.Thm_QuantumWassersteinQEC_ghz_corner_surplus_identity
-- name    : QuantumWassersteinQEC.ghz_corner_surplus_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:47:07.996026+00:00
-- url     : https://prove2.me/theorems/1bfb8dca-ef8f-58bf-953b-918f37e97b71
-- title:
--   Ghz corner surplus identity: Exact all-`n`, all-`d` algebraic certificate for the `GHZ_{n,d}` corner-block trace-norm
-- statement:
--   Exact all-`n`, all-`d` algebraic certificate for the `GHZ_{n,d}` corner-block trace-norm
--       surplus: for `d ≥ 2` and `N = d^n ≥ d`, combining `X_cl^{(i)}|_𝒮` and `(1/n) X_coh`
--       shifts `‖·‖₁` from `(N - d)/(n N)` to `((N - 1) + (d - 1))/(n N) = (N + d - 2)/(n N)`,
--       yielding an exact positive corner weight `N - d ≥ 0` and surplus difference `2(d - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.ghz_corner_surplus_identity` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L280-L289

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.ghz_corner_surplus_identity (d N : Int) (hd : 2 ≤ d) (hN : d ≤ N) :
    0 < d - 1 ∧
    0 ≤ N - d ∧
    (N - 1) + (d - 1) = N + (d - 2) ∧
    (N + (d - 2)) - (N - d) = 2 * (d - 1) := by sorry
