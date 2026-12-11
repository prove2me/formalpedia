-- Prove2me | Theorems.hex_37.hex_c2.Thm_SchurWeylQmc_qmc3_pieri_attainment_unbalanced
-- name    : SchurWeylQmc.qmc3_pieri_attainment_unbalanced
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:05:24.941794+00:00
-- url     : https://prove2.me/theorems/37c291f2-d672-5b47-aca0-9083b7993bce
-- title:
--   Qmc3 pieri attainment unbalanced: Exact Pieri attainment for `a >= 2*b`: `mu = (a-b, b, 0)`, `nu = (b, 0, 0)`, `lam = (a-b, b, b)`
-- statement:
--   Exact Pieri attainment for `a >= 2*b`: `mu = (a-b, b, 0)`, `nu = (b, 0, 0)`, `lam = (a-b, b, b)`
--       achieves `2 * (c(mu) + c(nu) - c(lam)) = 4 * b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.qmc3_pieri_attainment_unbalanced` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L343-L347

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.qmc3_pieri_attainment_unbalanced (a b : Int) :
    qmc3Gain2 (a - b) b 0 b 0 0 (a - b) b b = 4 * b := by sorry
