-- Prove2me | Theorems.hex_13.hex_02.Thm_Tile_Construction_Passes_Tdm_RouteRegistration_gate_input
-- name    : Tile.Construction.Passes.Tdm.RouteRegistration.gate_input
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:46:41.442798+00:00
-- url     : https://prove2.me/theorems/1302a3df-9680-4f44-998b-5173a6086b57
-- title:
--   Lemma gate_input (Passes.Tdm.RouteRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.RouteRegistration.gate_input` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.RouteRegistration`). Source docstring: At the actual terminal source occurrence, the assigned face is zm. The launch on zp stays a producing port; no launch receiver is discarded. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/RouteRegistration.lean#L928

import Definitions.hex_25.hex_ea.Def_Tile_Construction_Tower_PredSeams_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp ym)

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

namespace ActualInput

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT afterBridgeT shearGoT shearMovesT)

open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood)

end ActualInput

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation

open Tile.Construction.Tower.History

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

attribute [local irreducible] SourcePiece.moves

theorem gate_input (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.inputFace=Tile.Checker.TreeStock.zm ∧
      nbr r.position Tile.Checker.TreeStock.zm=r.predecessorPosition := by sorry

end RouteRegistration

end Tdm

end Passes

end Construction

end Tile
