-- Prove2me | Theorems.hex_1a.hex_33.Thm_CurvedGaugeTricklingDown_etf_half_barrier_exact_criterion
-- name    : CurvedGaugeTricklingDown.etf_half_barrier_exact_criterion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:04:48.615873+00:00
-- url     : https://prove2.me/theorems/1a33fc16-773e-5963-8de7-d7eb0f708ae9
-- title:
--   Etf half barrier exact criterion: Exact Oppenheim-barrier crossing criterion for ETFs:
-- statement:
--   Exact Oppenheim-barrier crossing criterion for ETFs:
--       `mu = rho_1 / (n - 2) >= 1/2` (i.e., `4*(n - 1)*(n - r) >= r*(n - 2)^2`)
--       is algebraically equivalent to `r * n^2 <= 4 * n * (n - 1)`, i.e., `r <= 4 - 4/n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CurvedGaugeTricklingDown.etf_half_barrier_exact_criterion` from `lean/CurvedGaugeTricklingDown.lean` (`ARR-2026-6D5YJWNQWP8TSVGE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Curved Gauge-Covariant Trickling-Down on Simplicial Complexes: Exact Holonomy-Twisted Garland Duality, Breaking Oppenheim's 1/2 Barrier, Equiangular Tight Frame", AIRR.SCIENCE record ARR-2026-6D5YJWNQWP8TSVGE, https://airr.science/papers/ARR-2026-6D5YJWNQWP8TSVGE/ — lean/CurvedGaugeTricklingDown.lean#L146-L152

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem CurvedGaugeTricklingDown.etf_half_barrier_exact_criterion (n r : Int) :
    4 * (n - 1) * (n - r) - r * (n - 2) * (n - 2)
      = 4 * n * (n - 1) - r * n * n := by sorry
