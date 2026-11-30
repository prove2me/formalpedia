-- Prove2me | Theorems.hex_0a.hex_0e.Thm_Nikodym_Scaffold_exists_pt_eq
-- name    : Nikodym.Scaffold.exists_pt_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:42:38.419174+00:00
-- url     : https://prove2.me/theorems/0a0edb44-dab8-58c0-a0e7-a617a2be27d4
-- title:
--   Scaffold: exists pt eq
-- statement:
--   Blueprint T01: every point of `P` is of the form `p(a, w)` with `a ∈ A ^ k` and `w ∈ B`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L126-L140
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L126-L140

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R F : Type*} [CommRing R] [Field F]
variable (φ : R →+* F) {n q k : ℕ}
variable [DecidableEq F]

theorem Nikodym.Scaffold.exists_pt_eq {A : Finset R} {B : Finset (Fin k → R)} {u : Fin (k + 1) → F}
    (hu : u ∈ ptSet φ n q k A B) :
    ∃ a w : Fin k → R, a ∈ (Fintype.piFinset fun _ ↦ A) ∧ w ∈ B ∧ pt φ n q k a w = u := by sorry
