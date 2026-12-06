-- Prove2me | Theorems.hex_30.hex_29.Thm_Tile_Construction_Arm_Serial_armMoves_serial
-- name    : Tile.Construction.Arm.Serial.armMoves_serial
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:43:26.742977+00:00
-- url     : https://prove2.me/theorems/3029f9cd-4bb5-4fbe-9cbc-54dd48d52caf
-- title:
--   Lemma armMoves_serial (Arm.Serial)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.Serial.armMoves_serial` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.Serial`). Source docstring: The complete actual outgoing arm is serial for its anchored canonical root. A nonproductive initial OUT emits no arm; no exit premise is added. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/Serial.lean#L444

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.Serial

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion NativeFrame RunContext RunKind SourcePiece HandoffTarget Engine)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Passes.Fup.Links (Seam)

open Tile.Construction.Intake.DeliveryLinks (Serial)

noncomputable section

theorem armMoves_serial
    {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {root : Root}
    (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed root)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (bay : Fin 3) (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    Serial (Tile.Construction.Arm.Passes.armMoves root bay fork) := by sorry

end

end Serial

end Arm

end Construction

end Tile
