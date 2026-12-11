-- Prove2me | Theorems.hex_11.hex_45.Thm_SchurWeylQmc_qmc3_pieri_attainment_balanced
-- name    : SchurWeylQmc.qmc3_pieri_attainment_balanced
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:05:12.766801+00:00
-- url     : https://prove2.me/theorems/1145b6e1-95e7-5103-bc9d-076735c5f56a
-- title:
--   Qmc3 pieri attainment balanced: Exact Pieri attainment for `a <= 2*b`: `mu = (b, a-b, 0)`, `nu = (b, 0, 0)`, `lam = (b, b, a-b)`
-- statement:
--   Exact Pieri attainment for `a <= 2*b`: `mu = (b, a-b, 0)`, `nu = (b, 0, 0)`, `lam = (b, b, a-b)`
--       achieves `2 * (c(mu) + c(nu) - c(lam)) = 2 * a`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.qmc3_pieri_attainment_balanced` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L337-L341

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.qmc3_pieri_attainment_balanced (a b : Int) :
    qmc3Gain2 b (a - b) 0 b 0 0 b b (a - b) = 2 * a := by sorry
