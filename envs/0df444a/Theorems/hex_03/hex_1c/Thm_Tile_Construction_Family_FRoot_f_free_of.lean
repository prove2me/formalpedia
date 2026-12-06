-- Prove2me | Theorems.hex_03.hex_1c.Thm_Tile_Construction_Family_FRoot_f_free_of
-- name    : Tile.Construction.Family.FRoot.f_free_of
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:14:56.904315+00:00
-- url     : https://prove2.me/theorems/031cec7a-d647-4f12-8c4c-2d20f379a890
-- title:
--   Lemma f_free_of (Family.FRootFree)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.FRoot.f_free_of` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.FRootFree`). Source docstring: **The v7g family `.f j` is free of every namespace whose heads separate from the six F roots.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FRootFree.lean#L67

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.FRoot

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.F0TaggedCore

open Tile.Construction.Family.OwnedCore

theorem f_free_of {H : List String} (hsep : ∀ p ∈ fRoots, Sep p H) (j : Fin 4) :
    Free (HeadIn H) (Inv.family (.f j)) := by sorry

end FRoot

end Family

end Construction

end Tile
