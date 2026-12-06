-- Prove2me | Theorems.hex_26.hex_0a.Thm_Tile_Construction_Passes_Delay_TailRegistration_segment_edge_receiver_star
-- name    : Tile.Construction.Passes.Delay.TailRegistration.segment_edge_receiver_star
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:52:09.510244+00:00
-- url     : https://prove2.me/theorems/260a629f-ee12-5ea8-9e81-5a5200a0a398
-- title:
--   Lemma segment_edge_receiver_star (Passes.Delay.TailRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.TailRegistration.segment_edge_receiver_star` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.TailRegistration`). Source docstring: Whole-U* full-child receiver for every original segment ordinal, including its selected next-segment/head join. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/TailRegistration.lean#L2950

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

open Tile.Construction.Prefix.EvenSourceLabels

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem segment_edge_receiver_star (mu : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s)=true)
    (first final : Bool) (n : Nat) (hn : n<78) (r : Fin 4) :
    ∃g : Label,
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove mu p s first final n).2
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n)=some g ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r
          (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n).opposite)
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=
        {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
          (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove mu p s first
              final (n+1)).2} := by sorry

end

end TailRegistration

end Delay

end Passes

end Construction

end Tile
