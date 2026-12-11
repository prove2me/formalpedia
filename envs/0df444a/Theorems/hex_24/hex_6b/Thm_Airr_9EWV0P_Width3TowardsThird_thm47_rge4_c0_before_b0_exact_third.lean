-- Prove2me | Theorems.hex_24.hex_6b.Thm_Airr_9EWV0P_Width3TowardsThird_thm47_rge4_c0_before_b0_exact_third
-- name    : Airr_9EWV0P.Width3TowardsThird.thm47_rge4_c0_before_b0_exact_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:25:54.57913+00:00
-- url     : https://prove2.me/theorems/246b436c-0b80-5f8a-b05a-8f93f12bafb6
-- title:
--   Thm47 rge4 c0 before b0 exact third: Theorem 47 (Exact 1/3 Closure for r >= 4 and r' >= 4 in the c0 <_pi b0 Branch):
-- statement:
--   Theorem 47 (Exact 1/3 Closure for r >= 4 and r' >= 4 in the c0 <_pi b0 Branch):
--       For any q = n/D in [0, 1/3] (0 <= n, 3*n <= D, D > 0), the cleared numerator of
--       1 - (1/3)/(1-q) - (5/4)*(1/3-q)/(1-q) - (1/3)/(1 + (5/4)*(1/3-q))
--       equals D^2 + 18*D*n - 15*n^2 > 0 strictly on the entire closed interval [0, 1/3]!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm47_rge4_c0_before_b0_exact_third` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L979-L1009

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm47_rge4_c0_before_b0_exact_third (n D : Int)
    (hD : 0 < D) (hn0 : 0 ≤ n) (hn3 : 3 * n ≤ D) :
    (D + n) * (17 * D - 15 * n) - 16 * D * (D - n) = D * D + 18 * D * n - 15 * n * n ∧
    0 < D * D + 18 * D * n - 15 * n * n := by sorry
