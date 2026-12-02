-- Prove2me | Theorems.hex_07.hex_e7.Thm_LangTrotter_local_densities_exist_shared
-- name    : LangTrotter.local_densities_exist_shared
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-01T21:17:41.374839+00:00
-- url     : https://prove2.me/theorems/07e764f9-2ad3-5cb3-9476-1dc408c32e83
-- title:
--   Chebotarev infrastructure: the congruence densities exist (shared-definition version)
-- statement:
--   For a nonsingular integral short Weierstrass model $E:y^2=x^3+Ax+B$, a fixed integer $a$, and a positive modulus $m$, the proportion of good-reduction primes $p\le N$ whose trace is congruent to $a$ modulo $m$ converges as $N\to\infty$. The limit is the congruence density $D_{E,a}(m)$. This is Chebotarev applied to the $m$-division field; the Lean definition totalizes the limit, and this statement asserts that the limit exists on the intended domain.
-- source:
--   S. Lang and H. Trotter, Frobenius distributions in GL2-extensions, LNM 504 (1976); S. Baier and M. Jones, IMRN 2009, 433–461, Conjecture 1 and Remark 1.

import Mathlib
import Definitions.hex_d7.hex_cf.Def_LangTrotter
open LangTrotter

namespace LangTrotter
theorem local_densities_exist_shared (A B a : ℤ)
    (hΔ : discriminant A B ≠ 0) (m : ℕ) (hm : 0 < m) :
    Filter.Tendsto (residueRatio A B a m) Filter.atTop
      (nhds (residueDensity A B a m)) := by sorry
end LangTrotter
