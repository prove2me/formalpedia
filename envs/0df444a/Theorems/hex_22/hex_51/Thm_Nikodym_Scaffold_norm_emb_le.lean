-- Prove2me | Theorems.hex_22.hex_51.Thm_Nikodym_Scaffold_norm_emb_le
-- name    : Nikodym.Scaffold.norm_emb_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:51:21.626368+00:00
-- url     : https://prove2.me/theorems/2251467f-4b70-500d-bfa0-751770635553
-- title:
--   Scaffold: norm emb le
-- statement:
--   Blueprint S02: on the box of radius `T`, `‖emb σ x‖ ≤ √n * T`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L249-L265
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L249-L265

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.norm_emb_le {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) :
    ‖emb σ x‖ ≤ Real.sqrt (Fintype.card ι) * T := by sorry
