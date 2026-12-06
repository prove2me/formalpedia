-- Prove2me | Theorems.hex_1e.hex_d8.Thm_Tile_Construction_Passes_Cbp_FiniteEnvelopeMove_caseNoHead_of_delivery
-- name    : Tile.Construction.Passes.Cbp.FiniteEnvelopeMove.caseNoHead_of_delivery
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:42:04.097214+00:00
-- url     : https://prove2.me/theorems/1ed8de6d-b0c5-5079-bd94-fb4f17fb4105
-- title:
--   Lemma caseNoHead_of_delivery (Passes.Cbp.FiniteEnvelopeMove)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Cbp.FiniteEnvelopeMove.caseNoHead_of_delivery` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Cbp.FiniteEnvelopeMove`). Source docstring: CaseNoHead with every input except the delivery prefix supplied. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/FiniteEnvelopeMove.lean#L31

import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FiniteEnvelopeMove

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Progress.FiniteEnvelope

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem caseNoHead_of_delivery {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (h1 : code.temperature = 1)
    (clean : CleanAndRootOwnership code hcode hseed)
    (commit : RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed) (code.system hcode))
    (delivery : Tile.Construction.Progress.CaseNoHead.DeliveryScriptLocal code hcode hseed) :
    CaseNoHead code hcode hseed := by sorry

end FiniteEnvelopeMove

end Cbp

end Passes

end Construction

end Tile
