-- Prove2me | Theorems.hex_0d.hex_b0.Thm_Nikodym_Scaffold_pt_mem_ptSet
-- name    : Nikodym.Scaffold.pt_mem_ptSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:22.540724+00:00
-- url     : https://prove2.me/theorems/0db08879-4510-4b84-aa87-dec29e0cafd1
-- title:
--   Scaffold: pt mem pt Set
-- statement:
--   Blueprint T01: `p(a, w) ∈ P` for `a ∈ A ^ k` and `w ∈ B`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L115-L123
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L115-L123

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R F : Type*} [CommRing R] [Field F]
variable (φ : R →+* F) {n q k : ℕ}
variable [DecidableEq F]

theorem Nikodym.Scaffold.pt_mem_ptSet {A : Finset R} {B : Finset (Fin k → R)} {a w : Fin k → R}
    (ha : a ∈ Fintype.piFinset fun _ ↦ A) (hw : w ∈ B) : pt φ n q k a w ∈ ptSet φ n q k A B := by sorry
