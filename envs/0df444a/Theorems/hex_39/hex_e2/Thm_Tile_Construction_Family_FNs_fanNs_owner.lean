-- Prove2me | Theorems.hex_39.hex_e2.Thm_Tile_Construction_Family_FNs_fanNs_owner
-- name    : Tile.Construction.Family.FNs.fanNs_owner
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:31:29.866679+00:00
-- url     : https://prove2.me/theorems/39e28cb0-75d5-46f6-b4cb-4c3e5dd05410
-- title:
--   Lemma fanNs_owner (Family.FNs)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.FNs.fanNs_owner` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.FNs`). Source docstring: **Every U\* tile presenting a FAN-namespace label, on any face, is a FUP or a FAN tile.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FNs.lean#L452

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.FNs

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Delay.DepositRepairStock

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section Cbp

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative

end Cbp

section Star

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

end Star

attribute [local irreducible] E N starInventory Tile.Construction.Family.Inventory.stock

theorem fanNs_owner (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : HeadIn HA L) :
    (∃ s, B ∈ (Inv.family (.fup s)).stock) ∨ (∃ s, B ∈ (Inv.family (.fan s)).stock) := by sorry

end FNs

end Family

end Construction

end Tile
