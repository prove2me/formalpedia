-- Prove2me | Theorems.hex_1a.hex_04.Thm_LiebMarcus_thm_q3_complex_roots_raw_matrix_4x4
-- name    : LiebMarcus.thm_q3_complex_roots_raw_matrix_4x4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:37:22.845502+00:00
-- url     : https://prove2.me/theorems/1a0479af-72ed-5d9d-9e6e-081287885685
-- title:
--   Thm q3 complex roots raw matrix 4x4: Exact raw 4x4 matrix permanent verification of complex q = 3 roots of unity H_{zeta_3}(eps=1/2)
-- statement:
--   Exact raw 4x4 matrix permanent verification of complex q = 3 roots of unity H_{zeta_3}(eps=1/2)
--       over Z[omega] (scaled by D = 4): Delta_{1,3} = (3!/3^2) * ||b||_2^6 -> delta_int = 72.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_q3_complex_roots_raw_matrix_4x4` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L953-L977

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_q3_complex_roots_raw_matrix_4x4 :
    let e0 : EInt := ⟨4, 0⟩
    let b1 : EInt := ⟨2, 0⟩
    let b2 : EInt := ⟨0, 2⟩
    let b3 : EInt := ⟨-2, -2⟩
    let c1 : EInt := ⟨2, 0⟩
    let c2 : EInt := ⟨-2, -2⟩
    let c3 : EInt := ⟨0, 2⟩
    let w1 : EInt := ⟨3, 1⟩
    let w2 : EInt := ⟨2, -1⟩
    let H : List (List EInt) :=
      [ [e0, c1, c2, c3],
        [b1, e0, w2, w1],
        [b2, w1, e0, w2],
        [b3, w2, w1, e0] ]
    let C : List (List EInt) :=
      [ [e0, w2, w1],
        [w1, e0, w2],
        [w2, w1, e0] ]
    let pH := permEInt H
    let pC := permEInt C
    pH.b = 0 ∧ pC.b = 0 ∧ pH.a - 4 * pC.a = 72 := by sorry
