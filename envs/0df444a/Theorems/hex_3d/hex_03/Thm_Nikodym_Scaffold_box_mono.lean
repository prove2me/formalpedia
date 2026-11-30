-- Prove2me | Theorems.hex_3d.hex_03.Thm_Nikodym_Scaffold_box_mono
-- name    : Nikodym.Scaffold.box_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:35.912129+00:00
-- url     : https://prove2.me/theorems/3d03687d-867a-47ab-84ca-4b52190210a9
-- title:
--   Scaffold: box mono
-- statement:
--   Blueprint S03: boxes are monotone in the radius.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L98-L99
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L98-L99

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.box_mono {S T : ℝ} (hST : S ≤ T) : box σ S ⊆ box σ T := by sorry
