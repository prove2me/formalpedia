-- Prove2me | Theorems.hex_01.hex_d4.Thm_Tile_Construction_Race_RetFibre_ret_face
-- name    : Tile.Construction.Race.RetFibre.ret_face
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:51:41.401811+00:00
-- url     : https://prove2.me/theorems/01d4693f-3de7-5de7-ba02-0eb147914442
-- title:
--   Lemma ret_face (Race.RetFibre)
-- statement:
--   Auxiliary lemma `Tile.Construction.Race.RetFibre.ret_face` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Race.RetFibre`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Race/RetFibre.lean#L552

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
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

open Tile.Construction.Race.Labels

open Tile.Construction.Race.Spell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem ret_face (j s : Fin 4) (t : Tile.Construction.Return.Generated.PhysicalTile)
    (e : Direction 3)
    {b : BaseLabel} (hb : RetKind b)
    (h : fN j s t (theta j s e) = some (raceLabel j s b)) : t e = some (code b) := by sorry

end RetFibre

end Race

end Construction

end Tile
