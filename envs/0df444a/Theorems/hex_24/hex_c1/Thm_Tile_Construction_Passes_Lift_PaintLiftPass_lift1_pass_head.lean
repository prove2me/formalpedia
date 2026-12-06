-- Prove2me | Theorems.hex_24.hex_c1.Thm_Tile_Construction_Passes_Lift_PaintLiftPass_lift1_pass_head
-- name    : Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_head
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:54:03.00984+00:00
-- url     : https://prove2.me/theorems/24c18e5d-8765-41f2-b81d-39e73e0f6c98
-- title:
--   Lemma lift1_pass_head (Passes.Lift.PaintLiftPass)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_head` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Lift.PaintLiftPass`). Source docstring: The pass starts with the reader LU at `(-1, 1, 1)`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/PaintLiftPass.lean#L70

import Definitions.hex_bb.hex_09.Def_Tile_Construction_Passes_Lift_Lift1RouteJ
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftPass

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag readerTileL liftDriver)

open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32)

noncomputable section

theorem lift1_pass_head (p : Parity) (k : RouteKey) (b : Bool) (w : List Bool) :
    (shearedPass p k (b :: w)).head? =
      some (P (-1, 1, 1), Tile.Construction.Passes.Lift.Lft1Reader.readerTile p initial b .lu) := by sorry

end

end PaintLiftPass

end Lift

end Passes

end Construction

end Tile
