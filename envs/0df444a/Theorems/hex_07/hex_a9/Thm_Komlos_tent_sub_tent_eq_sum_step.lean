-- Prove2me | Theorems.hex_07.hex_a9.Thm_Komlos_tent_sub_tent_eq_sum_step
-- name    : Komlos.tent_sub_tent_eq_sum_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:13.850652+00:00
-- url     : https://prove2.me/theorems/07a943d3-2bdd-46ac-8fc5-6458a40da65c
-- title:
--   Komlos: tent sub tent eq sum step
-- statement:
--   The Komlos construction uses the tent sub tent eq sum step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L124-L126
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L124-L126

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.tent_sub_tent_eq_sum_step (M k : ℕ) (j : ℤ) :
    tent M j - tent M (j - k) = ∑ i ∈ range k, step M (j - i) := by sorry
