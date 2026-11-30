-- Prove2me | Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
-- name    : Nikodym.Scaffold.emb_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:44:25.830703+00:00
-- url     : https://prove2.me/theorems/181038c4-f1cb-53e8-8413-df1e029a650b
-- title:
--   Scaffold: emb apply
-- statement:
--   Blueprint S01: coordinates of the Euclidean embedding.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L75-L75
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L75-L75

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.emb_apply (x : R) (i : ι) : emb σ x i = σ i x := by sorry

attribute [defeq] Nikodym.Scaffold.emb_apply
