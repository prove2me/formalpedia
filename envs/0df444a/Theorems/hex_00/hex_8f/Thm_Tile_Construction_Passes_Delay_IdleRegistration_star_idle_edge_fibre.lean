-- Prove2me | Theorems.hex_00.hex_8f.Thm_Tile_Construction_Passes_Delay_IdleRegistration_star_idle_edge_fibre
-- name    : Tile.Construction.Passes.Delay.IdleRegistration.star_idle_edge_fibre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:23:44.823876+00:00
-- url     : https://prove2.me/theorems/008f93cf-cb50-5dd8-abe3-59b21e978473
-- title:
--   Lemma star_idle_edge_fibre (Passes.Delay.IdleRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.IdleRegistration.star_idle_edge_fibre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.IdleRegistration`). Source docstring: Whole original stock receiver projection for an idle prefix edge. The native full tile and normalized physical frame are retained. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/IdleRegistration.lean#L490

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IdleRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem star_idle_edge_fibre (mu : Mode) (p : Parity) (phase n : Nat)
    (r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r)) ↔
    ∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some (edgeLabel mu p phase n)),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u=t := by sorry

end

end IdleRegistration

end Delay

end Passes

end Construction

end Tile
