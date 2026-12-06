-- Prove2me | Theorems.hex_03.hex_73.Thm_Tile_Construction_Passes_Lift_PaintLiftGeom_copy_pass_cells
-- name    : Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:06:55.754911+00:00
-- url     : https://prove2.me/theorems/03730b42-717e-52f2-aeee-7582a9468ce4
-- title:
--   Lemma copy_pass_cells (Passes.Lift.PaintLiftGeom)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Lift.PaintLiftGeom`). Source docstring: **The source copy pass sits on `liftPass` with the shapes `(b, b)`.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/PaintLiftGeom.lean#L222

import Definitions.hex_97.hex_83.Def_Tile_Construction_Chain_LiftOutBox
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftGeom

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearedPass)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL tx relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR)

open Tile.Construction.Chain.LiftOutBox (stations route sx liftSt liftPre liftSegE liftSegW liftHead liftPass)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt)

noncomputable section

theorem copy_pass_cells (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) (hb : bits ≠ []) :
    (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits).map cellOf =
      liftPass (tabOdd p) (bits.map fun b => (b, b)) := by sorry

end

end PaintLiftGeom

end Lift

end Passes

end Construction

end Tile
