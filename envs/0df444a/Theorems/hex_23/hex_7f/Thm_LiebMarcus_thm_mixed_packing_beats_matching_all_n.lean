-- Prove2me | Theorems.hex_23.hex_7f.Thm_LiebMarcus_thm_mixed_packing_beats_matching_all_n
-- name    : LiebMarcus.thm_mixed_packing_beats_matching_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:37:05.277073+00:00
-- url     : https://prove2.me/theorems/237f7e20-f3ed-57b4-bfbc-82817b12c4eb
-- title:
--   Thm mixed packing beats matching all n: THEOREM (Universal Mixed (3,...,3,2)-Packing Beats 1-Factorization for ALL n >= 5):
-- statement:
--   THEOREM (Universal Mixed (3,...,3,2)-Packing Beats 1-Factorization for ALL n >= 5):
--       For ALL n >= 5, the mixed triangle-pair packing Marcus constant floor(2n/3)/(n*(n-1))
--       strictly exceeds the 1-factorization matching constant 1/(2*(2*ceil(n/2) - 1)),
--       i.e., cleared of denominators:
--         2 * ((2 * n) / 3) * (2 * ((n + 1) / 2) - 1) > n * (n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_mixed_packing_beats_matching_all_n` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L803-L909

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_mixed_packing_beats_matching_all_n (n : Nat) (hn : 5 ≤ n) :
    n * (n - 1) < 2 * ((2 * n) / 3) * (2 * ((n + 1) / 2) - 1) := by sorry
