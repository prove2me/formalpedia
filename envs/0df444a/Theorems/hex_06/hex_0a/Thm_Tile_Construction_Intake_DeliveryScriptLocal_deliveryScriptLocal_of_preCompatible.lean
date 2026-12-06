-- Prove2me | Theorems.hex_06.hex_0a.Thm_Tile_Construction_Intake_DeliveryScriptLocal_deliveryScriptLocal_of_preCompatible
-- name    : Tile.Construction.Intake.DeliveryScriptLocal.deliveryScriptLocal_of_preCompatible
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:29:19.849854+00:00
-- url     : https://prove2.me/theorems/060ab8b3-5ed7-4a7f-bda0-32b35fb575ad
-- title:
--   Lemma deliveryScriptLocal_of_preCompatible (Intake.DeliveryScriptLocal)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryScriptLocal.deliveryScriptLocal_of_preCompatible` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryScriptLocal`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryScriptLocal.lean#L67

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryScriptLocal

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
    Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem deliveryScriptLocal_of_preCompatible (hpre : PreCompatible code hcode hseed) :
    Tile.Construction.Progress.CaseNoHead.DeliveryScriptLocal code hcode hseed := by sorry

end DeliveryScriptLocal

end Intake

end Construction

end Tile
