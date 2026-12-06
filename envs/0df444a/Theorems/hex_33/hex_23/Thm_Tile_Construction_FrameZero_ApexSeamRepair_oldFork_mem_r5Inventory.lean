-- Prove2me | Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory
-- name    : Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_r5Inventory
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-24T22:21:10.541867+00:00
-- url     : https://prove2.me/theorems/3323c282-5c24-45a7-a65f-ce043cbe3a7f
-- title:
--   Lemma oldFork_mem_r5Inventory (FrameZero.ApexSeamCatalogProduction)
-- statement:
--   Auxiliary lemma `Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_r5Inventory` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.FrameZero.ApexSeamCatalogProduction`). The formal statement is the source declaration verbatim. A definition of the construction and the solutions of several nodes use this lemma (through the production inventory), so it is a node and they import it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ApexSeamCatalogProduction.lean#L38

import Definitions.hex_54.hex_1f.Def_Tile_Construction_FrameZero_ApexSeamCatalogProduction
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

set_option backward.isDefEq.respectTransparency false in
theorem oldFork_mem_r5Inventory (j : Fin 4) (p : Bool) :
    oldFork j p ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by sorry

end ApexSeamRepair

end FrameZero

end Construction

end Tile
