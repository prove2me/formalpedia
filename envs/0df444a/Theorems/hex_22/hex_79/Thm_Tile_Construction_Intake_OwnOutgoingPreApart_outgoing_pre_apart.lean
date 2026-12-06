-- Prove2me | Theorems.hex_22.hex_79.Thm_Tile_Construction_Intake_OwnOutgoingPreApart_outgoing_pre_apart
-- name    : Tile.Construction.Intake.OwnOutgoingPreApart.outgoing_pre_apart
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:26:00.867082+00:00
-- url     : https://prove2.me/theorems/22799073-ab62-4df7-85d5-df7ece50ee1c
-- title:
--   Lemma outgoing_pre_apart (Intake.OwnOutgoingPreApart)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.OwnOutgoingPreApart.outgoing_pre_apart` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.OwnOutgoingPreApart`). Source docstring: **AMB-O, outgoing sources on another bay.** No old occurrence registered as an outgoing occurrence of the source block on a bay `b ≠ bay` sits on a site of the delivery prefix `pre sel bay fork`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/OwnOutgoingPreApart.lean#L73

import Definitions.hex_8c.hex_dc.Def_Tile_Construction_Dispatch_RootPhysicalFields_grp
import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnOutgoingPreApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef Occurrence NativeFrame SourcePiece StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At O_at)

open Tile.Construction.Dispatch.RootPhysicalFields (PhysicalProgramEq)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem outgoing_pre_apart (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, ∀ o :
        cert.history.NonseedOccurrence,
      ∀ z : Occurrence, (cert.ancestry.registration o).source = .outgoing z →
      (cert.ancestry.registration o).source.owner = sel.root.word.sender →
      ∀ (src : cert.history.NonseedOccurrence)
          (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
        (b : Fin 3), (cert.ancestry.registration src).source = .dispatch d →
      O_at code hcode hseed d.source.root b z → b ≠ bay →
      (cert.history.placement o).position = a.1 → False := by sorry

end OwnOutgoingPreApart

end Intake

end Construction

end Tile
