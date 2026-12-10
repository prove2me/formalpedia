-- Prove2me | Theorems.hex_26.hex_c4.Thm_ZNReflectionPositivity_sumFin_const
-- name    : ZNReflectionPositivity.sumFin_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:19:13.6295+00:00
-- url     : https://prove2.me/theorems/26c4e38a-9961-57d5-9186-3c1deb406866
-- title:
--   Sum Fin const: Theorem 6 (Exact Finite Chebyshev Covariance Identity):
-- statement:
--   Theorem 6 (Exact Finite Chebyshev Covariance Identity):
--       For any finite vector of real/integer values (w_k, c_k) of length N,
--       N * sum_k w_k c_k - (sum_k w_k)(sum_k c_k) = (1/2) sum_{j,k} (w_j - w_k)(c_j - c_k)
--       (stated scaled by 2 without fractions).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ZNReflectionPositivity.sumFin_const` from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L231-L241

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.sumFin_const (N : Nat) (a : Int) : sumFin N (fun _ => a) = (N : Int) * a := by sorry
