-- Prove2me | Theorems.hex_3e.hex_a7.Thm_ApproxNashCore_best_response_domination
-- name    : ApproxNashCore.best_response_domination
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:11:13.708079+00:00
-- url     : https://prove2.me/theorems/3ea74d91-6376-5459-941d-5fc26db1ac12
-- title:
--   Best response domination: Theorem 1 (Universal Best-Response Domination over Arbitrary Strategy Count n):
-- statement:
--   Theorem 1 (Universal Best-Response Domination over Arbitrary Strategy Count n):
--       For any n in Nat, integer weights x : Fin n -> Int with x i >= 0 and sum x = D,
--       and payoff vector u : Fin n -> Int bounded above by M (u i <= M for all i):
--         sum_i x_i * u_i <= D * M!
--       (In particular, if u_{i*} = max_i u_i, no mixed strategy can beat pure best response i*.)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApproxNashCore.best_response_domination` from `lean/ApproxNashCore.lean` (`ARR-2026-5N6JS427YN8X7R1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria", AIRR.SCIENCE record ARR-2026-5N6JS427YN8X7R1F, https://airr.science/papers/ARR-2026-5N6JS427YN8X7R1F/ (DOI: 10.5281/zenodo.24645669) â€” lean/ApproxNashCore.lean#L34-L47

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem ApproxNashCore.best_response_domination {n : Nat} (x u : Fin n → Int) (D M : Int)
    (hx : ∀ i, 0 ≤ x i) (hsum : sumFin x = D) (hmax : ∀ i, u i ≤ M) :
    sumFin (fun i => x i * u i) ≤ D * M := by sorry
