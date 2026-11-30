-- Prove2me | Theorems.hex_0e.hex_fc.Thm_Nikodym_Scaffold_norm_emb_zsmul
-- name    : Nikodym.Scaffold.norm_emb_zsmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:22:38.170037+00:00
-- url     : https://prove2.me/theorems/0efc9c25-bd49-55a1-ac26-958b85737cab
-- title:
--   Scaffold: norm emb zsmul
-- statement:
--   Blueprint S02: `‖emb σ (z • x)‖ = |z| * ‖emb σ x‖` for `z : ℤ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L233-L234
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L233-L234

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.norm_emb_zsmul (z : ℤ) (x : R) : ‖emb σ (z • x)‖ = |z| * ‖emb σ x‖ := by sorry
