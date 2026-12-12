-- Prove2me | Theorems.hex_11.hex_e7.Thm_LiebMarcus_int_le_of_sq_le
-- name    : LiebMarcus.int_le_of_sq_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:35:52.626719+00:00
-- url     : https://prove2.me/theorems/11e78908-2915-56b7-a3b7-353c165ba3d8
-- title:
--   Int le of sq le: Helper: if a >= 0, b >= 0 and a^2 <= b^2 then a <= b
-- statement:
--   Helper: if a >= 0, b >= 0 and a^2 <= b^2 then a <= b.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.int_le_of_sq_le` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L51-L62

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.int_le_of_sq_le (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    a ≤ b := by sorry
