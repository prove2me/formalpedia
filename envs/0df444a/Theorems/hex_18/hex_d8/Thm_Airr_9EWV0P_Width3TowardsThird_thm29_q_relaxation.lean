-- Prove2me | Theorems.hex_18.hex_d8.Thm_Airr_9EWV0P_Width3TowardsThird_thm29_q_relaxation
-- name    : Airr_9EWV0P.Width3TowardsThird.thm29_q_relaxation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:24:17.474935+00:00
-- url     : https://prove2.me/theorems/18d83e5b-3791-5d6c-bdf2-ffe1cac60232
-- title:
--   Thm29 q relaxation: Theorem 29 (S5-1 q <= d0 Relaxation):
-- statement:
--   Theorem 29 (S5-1 q <= d0 Relaxation):
--       For 0 <= q <= d0 < S and A >= 0, (S - d0)*A <= (S - q)*A.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm29_q_relaxation` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L537-L541

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm29_q_relaxation (S q d0 A : Int) (hq : q ≤ d0) (hA : 0 ≤ A) :
    (S - d0) * A ≤ (S - q) * A := by sorry
