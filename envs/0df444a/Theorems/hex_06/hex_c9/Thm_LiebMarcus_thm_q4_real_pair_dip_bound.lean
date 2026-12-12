-- Prove2me | Theorems.hex_06.hex_c9.Thm_LiebMarcus_thm_q4_real_pair_dip_bound
-- name    : LiebMarcus.thm_q4_real_pair_dip_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:38:34.648589+00:00
-- url     : https://prove2.me/theorems/06c94f89-ecf7-5dd7-aed9-863435f2e348
-- title:
--   Thm q4 real pair dip bound: Exact q = 4 real two-orthogonal-pair finite-t dip:
-- statement:
--   Exact q = 4 real two-orthogonal-pair finite-t dip:
--       7 * ((D - t)^2 + 6 * t^2) = 6 * D^2 + (7*t - D)^2 >= 6 * D^2,
--       attaining exact equality 6/7 at D = 7, t = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_q4_real_pair_dip_bound` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L918-L933

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_q4_real_pair_dip_bound (D t : Int) :
    6 * (D * D) ≤ 7 * ((D - t) * (D - t) + 6 * (t * t)) := by sorry
