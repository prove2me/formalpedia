-- Prove2me | Theorems.hex_44.hex_62.Thm_Tile_Construction_Passes_Delay_CrossConsistent_delay_at_positions_nodup
-- name    : Tile.Construction.Passes.Delay.CrossConsistent.delay_at_positions_nodup
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:39:17.480801+00:00
-- url     : https://prove2.me/theorems/44624222-7ed8-5afe-8776-f2d0b866288c
-- title:
--   Lemma delay_at_positions_nodup (Passes.Delay.CrossConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.CrossConsistent.delay_at_positions_nodup` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.CrossConsistent`). Source docstring: The complete original scheduled DELAY pass, for every actual branch. At supplies length positivity; all physical lists and native frames remain those of passPieces. No cross-piece separation hypothesis is exposed. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/CrossConsistent.lean#L802

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.CrossConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Out.OutgoingSource

namespace RepairedLeft

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment)

open Tile.Construction.Passes.Delay.Control (DState keyOf)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned)

end RepairedLeft

theorem delay_at_positions_nodup
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f) :
    (((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by sorry

end CrossConsistent

end Delay

end Passes

end Construction

end Tile
