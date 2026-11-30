-- Prove2me | Theorems.hex_46.hex_1a.Thm_Scott1980_Neighborhood_toSubsystemSys_mem_foldl_Uinter
-- name    : Scott1980.Neighborhood.toSubsystemSys_mem_foldl_Uinter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:06:58.556602+00:00
-- url     : https://prove2.me/theorems/461a8afa-7d28-5a98-b92f-eec26592d070
-- title:
--   Neighborhood: to Subsystem Sys mem foldl Uinter
-- statement:
--   **The safe-fold invariant.** Folding `Uinter` from a starting point already in `D'x.mem` along a
--   list all of whose `UX`-images are also in `D'x.mem` stays in `D'x.mem`: `x`'s own *unconditional*
--   filter closure (`Element.inter_mem`, via `nbhdGen_inter`) combines the two generators' witnessing
--   index-lists when `Uinter`'s fold genuinely computes an intersection (dichotomy's right disjunct,
--   using `interFrom_append_eq`), and `D'x.master_mem` handles the fallback (left disjunct).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L791-L811
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L791-L811

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.toSubsystemSys_mem_foldl_Uinter (x : (SubD UComputablePresentation).Element) (acc : ℕ)
    (L : List ℕ) (hacc : (toSubsystemSys UComputablePresentation x).mem (UX acc))
    (hL : ∀ i ∈ L, (toSubsystemSys UComputablePresentation x).mem (UX i)) :
    (toSubsystemSys UComputablePresentation x).mem
      (UX (L.foldl (fun a j => Uinter a j) acc)) := by sorry
