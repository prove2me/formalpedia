-- Prove2me | Theorems.hex_27.hex_28.Thm_Tile_Construction_Chain_Registration_zero_contact
-- name    : Tile.Construction.Chain.Registration.zero_contact
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:02:01.258558+00:00
-- url     : https://prove2.me/theorems/2728bb65-c240-5d60-936c-a1b54e3956d0
-- title:
--   Lemma zero_contact (Chain.Registration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Chain.Registration.zero_contact` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Chain.Registration`). Source docstring: **Frame-zero contact of a non-terminal walk role on an output face.** The output face is blocked, or it is the step's exit face: the next walk cell, whose tile is the typed receiver. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Registration.lean#L228

import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Chain.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA WalkRel NodeRel EntryBlocked chainBlockers routeA pmA)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem zero_contact (n m i : ℕ) (hi : i + 1 < (walkA n m).length)
    (r : Tile.Construction.Passes.Lift.ChainStock.Role)
        (hr : ((walkA n m)[i]'(by omega)).node = .role r)
    (d : Direction 3) (w : W) (hprod : Tile.Construction.Passes.Lift.ChainStock.faces r d =
        some (spellW w))
    (q : Node) (hq : recv w = some q) (hqw : nodeInW q = w) (hqf : nodeInF q = d.opposite) :
    (nbr ((walkA n m)[i]'(by omega)).pos d ∈ chainBlockers n m ∨
      nbr ((walkA n m)[i]'(by omega)).pos d ∈ ((walkA n m).take i).map Ann.pos) ∨
    (nbr ((walkA n m)[i]'(by omega)).pos d = ((walkA n m)[i + 1]'hi).pos ∧
      nodeTile q = nodeTile ((walkA n m)[i + 1]'hi).node) := by sorry

end

end Registration

end Chain

end Construction

end Tile
