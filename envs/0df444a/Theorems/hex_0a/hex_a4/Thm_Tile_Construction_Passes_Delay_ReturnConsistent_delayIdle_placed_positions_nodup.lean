-- Prove2me | Theorems.hex_0a.hex_a4.Thm_Tile_Construction_Passes_Delay_ReturnConsistent_delayIdle_placed_positions_nodup
-- name    : Tile.Construction.Passes.Delay.ReturnConsistent.delayIdle_placed_positions_nodup
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:24:22.733798+00:00
-- url     : https://prove2.me/theorems/0aa4e220-7431-5e1d-8e5d-4bd257269114
-- title:
--   Lemma delayIdle_placed_positions_nodup (Passes.Delay.ReturnConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.ReturnConsistent.delayIdle_placed_positions_nodup` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.ReturnConsistent`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/ReturnConsistent.lean#L546

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece NativeFrame StringMove)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

theorem delayIdle_placed_positions_nodup (run : DelayRun)
    (phase : Nat) (hkey : run.key = .idle phase)
    (f : NativeFrame) :
    ((placed f ((SourcePiece.delayIdle run phase hkey).moves f.turn)).map
      Prod.fst).Nodup := by sorry

end ReturnConsistent

end Delay

end Passes

end Construction

end Tile
