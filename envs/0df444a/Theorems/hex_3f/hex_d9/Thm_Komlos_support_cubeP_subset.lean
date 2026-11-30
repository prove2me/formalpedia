-- Prove2me | Theorems.hex_3f.hex_d9.Thm_Komlos_support_cubeP_subset
-- name    : Komlos.support_cubeP_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:11:15.951236+00:00
-- url     : https://prove2.me/theorems/3fd9cffb-1085-4236-9551-bf8cf62d38f4
-- title:
--   Komlos: support cube P subset
-- statement:
--   The Komlos construction uses the support cube P subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L58-L62
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L58-L62

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.support_cubeP_subset {d N : ℕ} {K : Finset ℤ} (hK : Function.support (gridF N) ⊆ K) :
    (cubeP d N).support ⊆ Fintype.piFinset fun _ ↦ K := by sorry
