-- Prove2me | Theorems.hex_2d.hex_46.Thm_Airr_9EWV0P_Width3TowardsThird_thm44_chain_adjacent_swap_exact_third
-- name    : Airr_9EWV0P.Width3TowardsThird.thm44_chain_adjacent_swap_exact_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:25:36.600769+00:00
-- url     : https://prove2.me/theorems/2d462d8b-275d-51f2-8634-ce6b76b93cfa
-- title:
--   Thm44 chain adjacent swap exact third: Theorem 44 (3-Line Book Proof for Chain P \ U(c_0)):
-- statement:
--   Theorem 44 (3-Line Book Proof for Chain P \ U(c_0)):
--       When P \ U(c_0) is a chain u_0 < ... < u_{s-1}, swapping adjacent (u_{k-1}, c_0)
--       injects {u_{k-1} < c_0 < u_k} into {c_0 < u_{k-1}}, giving 3*d >= S!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm44_chain_adjacent_swap_exact_third` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L878-L884

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm44_chain_adjacent_swap_exact_third (S p_pre p_mid p_post d : Int)
    (hsum : p_pre + p_mid + p_post = S)
    (hpre : p_pre ≤ d) (hpost : p_post ≤ d) (hswap : p_mid ≤ p_pre) :
    S ≤ 3 * d := by sorry
