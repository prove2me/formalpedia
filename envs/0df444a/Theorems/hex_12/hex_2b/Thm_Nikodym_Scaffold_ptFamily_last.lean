-- Prove2me | Theorems.hex_12.hex_2b.Thm_Nikodym_Scaffold_ptFamily_last
-- name    : Nikodym.Scaffold.ptFamily_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:13:52.175129+00:00
-- url     : https://prove2.me/theorems/122b95d3-e827-5073-8780-c05792acb7d0
-- title:
--   Scaffold: pt Family last
-- statement:
--   Blueprint T01: the last factor of `ptFamily`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L102-L104
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L102-L104

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R F : Type*} [CommRing R] [Field F]
variable (φ : R →+* F) {n q k : ℕ}
variable [DecidableEq F]

theorem Nikodym.Scaffold.ptFamily_last (A : Finset R) (B : Finset (Fin k → R)) :
    ptFamily φ n q k A B (Fin.last k) = B.image (φ ∘ base n q k) := by sorry
