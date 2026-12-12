-- Prove2me | Theorems.hex_39.hex_00.Thm_LiebMarcus_thm_permGInt_3x3_lieb12_bridge
-- name    : LiebMarcus.thm_permGInt_3x3_lieb12_bridge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:36:47.391055+00:00
-- url     : https://prove2.me/theorems/39001284-eef6-544d-80b7-273546ed6cdc
-- title:
--   Thm perm GInt 3x3 lieb12 bridge: Exact definitional bridge from raw 3x3 recursive permGInt to expanded formula (Prop. 1):
-- statement:
--   Exact definitional bridge from raw 3x3 recursive permGInt to expanded formula (Prop. 1):
--       For H = [[D, b1*, b2*], [b1, D, c], [b2, c*, D]] over Z[i],
--       (permGInt H).re = D * (D^2 + |c|^2) + D * (|b1|^2 + |b2|^2) + 2 * Re(b1* * b2 * c).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_permGInt_3x3_lieb12_bridge` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L523-L559

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_permGInt_3x3_lieb12_bridge (D : Int) (b1 b2 c : GInt) :
    let zD : GInt := ⟨D, 0⟩
    let H : List (List GInt) :=
      [ [zD, GInt.conj b1, GInt.conj b2],
        [b1, zD, c],
        [b2, GInt.conj c, zD] ]
    let C : List (List GInt) :=
      [ [zD, c],
        [GInt.conj c, zD] ]
    (permGInt H).re - D * (permGInt C).re =
      D * (b1.normSq + b2.normSq) + 2 * (GInt.mul (GInt.mul (GInt.conj b1) b2) c).re := by sorry
