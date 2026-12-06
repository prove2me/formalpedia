-- Prove2me | Theorems.hex_19.hex_4d.Thm_Tile_Construction_Race_RetFibre_seam_mem
-- name    : Tile.Construction.Race.RetFibre.seam_mem
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:49:27.967949+00:00
-- url     : https://prove2.me/theorems/194dd094-120a-5a64-b659-60025315f17c
-- title:
--   Lemma seam_mem (Race.RetFibre)
-- statement:
--   Auxiliary lemma `Tile.Construction.Race.RetFibre.seam_mem` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Race.RetFibre`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Race/RetFibre.lean#L521

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_80.hex_a8.Def_Tile_Construction_Return_RetRows
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Race.RetFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (rotD fN sideName)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily sIn sOut sInLabel sOutLabel)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

set_option linter.constructorNameAsVariable false in
theorem seam_mem {t : Tile.Construction.Return.Generated.PhysicalTile}
    (h : t ∈ Tile.Construction.Return.Generated.receivers
        (inventoryTileAt (startRow ⟨91, by omega⟩))
      (sOut ⟨91, by omega⟩)) : t = inventoryTileAt 199 := by sorry

end RetFibre

end Race

end Construction

end Tile
