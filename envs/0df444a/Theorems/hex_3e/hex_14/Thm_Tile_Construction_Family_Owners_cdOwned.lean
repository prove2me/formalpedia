-- Prove2me | Theorems.hex_3e.hex_14.Thm_Tile_Construction_Family_Owners_cdOwned
-- name    : Tile.Construction.Family.Owners.cdOwned
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:35:42.355038+00:00
-- url     : https://prove2.me/theorems/3e14de71-b182-5e25-8759-88bca6a7d305
-- title:
--   Lemma cdOwned (Family.Owners)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.Owners.cdOwned` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.Owners`). Source docstring: **`CdOwned s` for the KONN-patched native C′/D′ map.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/Owners.lean#L458

import Definitions.hex_db.hex_eb.Def_Tile_Construction_Native_ExecutableCompiler_part2_grp
import Definitions.hex_6e.hex_11.Def_Tile_Construction_Native_GateFibre4
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.Owners

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN sideName)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem cdOwned (s : Fin 4) : Tile.Construction.Native.GateFibre4.CdOwned s
    (Tile.Construction.Native.BoardS.nativeCd s) := by sorry

end Owners

end Family

end Construction

end Tile
