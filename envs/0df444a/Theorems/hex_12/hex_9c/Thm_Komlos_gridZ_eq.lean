-- Prove2me | Theorems.hex_12.hex_9c.Thm_Komlos_gridZ_eq
-- name    : Komlos.gridZ_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:50:44.443372+00:00
-- url     : https://prove2.me/theorems/129ce235-10c2-4a6f-b3eb-9ec8d7df11e9
-- title:
--   Komlos: grid Z eq
-- statement:
--   The Komlos construction uses the grid Z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L38-L41
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L38-L41

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.gridZ_eq (N : ℕ) : gridZ N = 144 * (N : ℝ) ^ 3 + 2 * N := by sorry
