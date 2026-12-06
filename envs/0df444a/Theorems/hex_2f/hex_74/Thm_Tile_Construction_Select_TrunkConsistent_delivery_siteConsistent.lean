-- Prove2me | Theorems.hex_2f.hex_74.Thm_Tile_Construction_Select_TrunkConsistent_delivery_siteConsistent
-- name    : Tile.Construction.Select.TrunkConsistent.delivery_siteConsistent
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:34:48.718649+00:00
-- url     : https://prove2.me/theorems/2f744e56-f1d2-4889-87cc-e7fddb772925
-- title:
--   Lemma delivery_siteConsistent (Select.TrunkConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.TrunkConsistent.delivery_siteConsistent` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.TrunkConsistent`). Source docstring: Intrinsic full-tile consistency of the entire original SELECT/dispatch delivery. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/TrunkConsistent.lean#L726

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.TrunkConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Intake.DeliveryMoves

noncomputable section

open Tile.Construction.Intake.SourceSelection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
      {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
      {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem delivery_siteConsistent (sel : SourceSelection cert x u) (bay : Fin 3) :
    Tile.Construction.Progress.ColoredOneStep.SiteConsistent (delivery sel bay) := by sorry

end

end TrunkConsistent

end Select

end Construction

end Tile
