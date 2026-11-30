-- Prove2me | Theorems.hex_29.hex_44.Thm_Komlos_gridEmb_injective
-- name    : Komlos.gridEmb_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:35:02.460751+00:00
-- url     : https://prove2.me/theorems/29449587-7fa1-4729-a910-b2fc24dfd085
-- title:
--   Komlos: grid Emb injective
-- statement:
--   The Komlos construction uses the grid Emb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean#L40-L43
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean#L40-L43

module
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.gridEmb_injective {d N : ℕ} (hN : 0 < N) : Function.Injective (gridEmb d N) := by sorry
