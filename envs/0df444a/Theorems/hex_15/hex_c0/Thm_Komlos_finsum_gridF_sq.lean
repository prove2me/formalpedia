-- Prove2me | Theorems.hex_15.hex_c0.Thm_Komlos_finsum_gridF_sq
-- name    : Komlos.finsum_gridF_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:51:54.101165+00:00
-- url     : https://prove2.me/theorems/15c03f9b-1940-46d5-a67c-669d0125b50e
-- title:
--   Komlos: finsum grid F sq
-- statement:
--   The Komlos construction uses the finsum grid F sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L57-L62
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L57-L62

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.finsum_gridF_sq {N : ℕ} (hN : 0 < N) : ∑ᶠ j, gridF N j ^ 2 = 1 := by sorry
