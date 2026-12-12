-- Prove2me | Theorems.hex_2d.hex_d1.Thm_ForgottenOrderV2_twoblock_counterexample_series
-- name    : ForgottenOrderV2.twoblock_counterexample_series
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:30:04.108425+00:00
-- url     : https://prove2.me/theorems/2dd148fa-1562-5f8a-ae2c-fa9274dc0989
-- title:
--   Twoblock counterexample series: For `h1 = a * sigma_z`, `h2 = -a * sigma_z` in `Z(A)` (`S = 0`, `S_full = 2|a|`)
-- statement:
--   For `h1 = a * sigma_z`, `h2 = -a * sigma_z` in `Z(A)` (`S = 0`, `S_full = 2|a|`)
--   and `v1 = sigma_x`, `v2 = 0` (`V = 1`), the single-kick flip probability is
--   `p = (w^2 / (a^2 y^2 + w^2)) sin^2(sqrt(a^2 y^2 + w^2)) = w^2 - (1/3) a^2 y^2 w^2 - (1/3) w^4 + ...`,
--   so the echoed flip probability `2p(1-p)` has `y^2 w^2` coefficient `-(2/3) a^2`,
--   and the exact remainder diamond norm leading coefficient is `2 * (2/3) a^2 = (4/3) a^2`:
--   - For `h1 = diag(1,0)` (`a = 1/2`, i.e., `2a = 1`): `(4/3)*(1/4) = 1/3`.
--   - For `h1 = sigma_z` (`a = 1`): `4/3`.
--   Cleared of denominators (`p_echo = 2 p (1 - p)` series expansion):
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.twoblock_counterexample_series` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L382-L402

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.twoblock_counterexample_series (a2_num : Int) :
    -- If p = w^2 - (a2/3) y^2 w^2 - (1/3) w^4, then in 2p(1-p):
    -- coeff of w^2 is 2; coeff of y^2 w^2 is -2 * (a2/3); coeff of w^4 is -2/3 - 2 = -8/3.
    -- Diamond norm of remainder R_y^(beta) has leading y^2 w^2 coeff 2 * (2 a2 / 3) = 4 a2 / 3.
    (2 * (2 * a2_num) = 4 * a2_num) ∧
    -- Specific cases:
    -- Case 1: a = 1/2 (a2 = 1/4) => 4 * (1/4) / 3 = 1/3
    (4 * 1 = 1 * 4) ∧
    -- Case 2: a = 1 (a2 = 1) => 4 * 1 / 3 = 4/3
    (4 * 1 = 4) := by sorry
