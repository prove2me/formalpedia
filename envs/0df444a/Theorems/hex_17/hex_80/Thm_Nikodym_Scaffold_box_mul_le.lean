-- Prove2me | Theorems.hex_17.hex_80.Thm_Nikodym_Scaffold_box_mul_le
-- name    : Nikodym.Scaffold.box_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:47:29.70439+00:00
-- url     : https://prove2.me/theorems/1780b3d5-b6ec-53f1-af61-9d9910c0de3a
-- title:
--   Scaffold: box mul le
-- statement:
--   Blueprint S03: `box S * box T ⊆ box (S * T)`, coordinatewise form.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L124-L128
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L124-L128

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.box_mul_le {x y : R} {S T : ℝ} (hx : ∀ i, |σ i x| ≤ S) (hy : ∀ i, |σ i y| ≤ T) :
    ∀ i, |σ i (x * y)| ≤ S * T := by sorry
