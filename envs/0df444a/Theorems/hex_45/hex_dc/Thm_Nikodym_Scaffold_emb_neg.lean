-- Prove2me | Theorems.hex_45.hex_dc.Thm_Nikodym_Scaffold_emb_neg
-- name    : Nikodym.Scaffold.emb_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:49.654931+00:00
-- url     : https://prove2.me/theorems/45dca2fd-3689-494e-a1bd-68d04116dc9b
-- title:
--   Scaffold: emb neg
-- statement:
--   Blueprint S02: `emb` respects negation.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L84-L84
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L84-L84

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.emb_neg (x : R) : emb σ (-x) = -emb σ x := by sorry
