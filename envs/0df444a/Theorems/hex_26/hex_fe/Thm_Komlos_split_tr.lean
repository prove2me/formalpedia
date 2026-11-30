-- Prove2me | Theorems.hex_26.hex_fe.Thm_Komlos_split_tr
-- name    : Komlos.split_tr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:23.985802+00:00
-- url     : https://prove2.me/theorems/26fe2587-b79b-4a4e-9d7c-2680891ae678
-- title:
--   Komlos: split tr
-- statement:
--   Splitting commutes with translation in the directions coming from `E`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L165-L174
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L165-L174

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
omit [Module ℝ E]

theorem Komlos.split_tr (v u : E) (P : E →₀ ℝ) : split v (tr u P) = tr ((u, 0) : E × ℝ) (split v P) := by sorry
