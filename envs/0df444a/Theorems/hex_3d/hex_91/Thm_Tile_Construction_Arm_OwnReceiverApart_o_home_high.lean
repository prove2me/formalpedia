-- Prove2me | Theorems.hex_3d.hex_91.Thm_Tile_Construction_Arm_OwnReceiverApart_o_home_high
-- name    : Tile.Construction.Arm.OwnReceiverApart.o_home_high
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:04:04.582709+00:00
-- url     : https://prove2.me/theorems/3d91af82-83e5-5445-a9d6-91d0d9596f6c
-- title:
--   Lemma o_home_high (Arm.OwnReceiverApart)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.OwnReceiverApart.o_home_high` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.OwnReceiverApart`). Source docstring: **An arm occurrence in the sender cube has height `≥ 13` there.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/OwnReceiverApart.lean#L64

import Definitions.hex_c7.hex_85.Def_Tile_Construction_Intake_DeliveryOwnReceiverApart
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.OwnReceiverApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide opp rotSide gX gY)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame ptOf)

open Tile.Construction.Intake.DeliveryOwnReceiverApart (RoleLane)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem o_home_high {ρ : Root} {bay : Fin 3} {x : Occurrence} (h : O_at code hcode hseed ρ bay x)
    (hin : Tile.Construction.Progress.FiniteEnvelope.InCube code ρ.word.sender x.position) :
    ∃ w : Tile.Construction.Model.Scale.Pt, 13 ≤ w.2.2 ∧
      x.position = Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) w := by sorry

end

end OwnReceiverApart

end Arm

end Construction

end Tile
