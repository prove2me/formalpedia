-- Prove2me | Theorems.hex_38.hex_97.Thm_Tile_Construction_Passes_Delay_ReturnParents_delayTail_serial
-- name    : Tile.Construction.Passes.Delay.ReturnParents.delayTail_serial
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:23:28.914733+00:00
-- url     : https://prove2.me/theorems/3897b64b-c049-5b3d-8b0b-b240675dc804
-- title:
--   Lemma delayTail_serial (Passes.Delay.ReturnParents)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.ReturnParents.delayTail_serial` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.ReturnParents`). Source docstring: Real prefix deletion, not an assumption that the old source prefix remains in delayTail. No extension to following LU. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/ReturnParents.lean#L709

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece)

open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap)

noncomputable section

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

theorem delayTail_serial (run : DelayRun)
    (deposit : ∃ phase bit first final,
       run.key = .deposit phase bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (f : NativeFrame) :
    Tile.Construction.Intake.DeliveryLinks.Serial
      (Tile.Construction.Intake.DeliveryMoves.placed f
        ((SourcePiece.delayTail run deposit continuing).moves f.turn)) := by sorry

end

end ReturnParents

end Delay

end Passes

end Construction

end Tile
