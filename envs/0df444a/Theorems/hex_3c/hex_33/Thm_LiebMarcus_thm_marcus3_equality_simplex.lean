-- Prove2me | Theorems.hex_3c.hex_33.Thm_LiebMarcus_thm_marcus3_equality_simplex
-- name    : LiebMarcus.thm_marcus3_equality_simplex
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:36:59.01409+00:00
-- url     : https://prove2.me/theorems/3c338cf4-5859-5a96-9f9b-51b7d305b46a
-- title:
--   Thm marcus3 equality simplex: Exact equality at the 3x3 negative simplex H_simp(3) (scaled by D = 2):
-- statement:
--   Exact equality at the 3x3 negative simplex H_simp(3) (scaled by D = 2):
--       per(H_simp) = 12, D^3 = 8, ||H - D*I||_F^2 = 6, 3*(12 - 8) = 12 = 2*2*3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_marcus3_equality_simplex` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L794-L799

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_marcus3_equality_simplex :
    let H : List (List Int) := [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]
    permInt H = 12 ∧ 3 * (permInt H - 8) = 2 * 2 * 3 := by sorry
