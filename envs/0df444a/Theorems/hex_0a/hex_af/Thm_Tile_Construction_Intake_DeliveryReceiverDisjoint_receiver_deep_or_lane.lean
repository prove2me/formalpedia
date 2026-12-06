-- Prove2me | Theorems.hex_0a.hex_af.Thm_Tile_Construction_Intake_DeliveryReceiverDisjoint_receiver_deep_or_lane
-- name    : Tile.Construction.Intake.DeliveryReceiverDisjoint.receiver_deep_or_lane
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:47:02.507423+00:00
-- url     : https://prove2.me/theorems/0aafe9ea-e8fb-5535-8509-a3c3adb53605
-- title:
--   Lemma receiver_deep_or_lane (Intake.DeliveryReceiverDisjoint)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryReceiverDisjoint.receiver_deep_or_lane` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryReceiverDisjoint`). Source docstring: The only receiver roles outside the strict deep region are Q6 and CHAIN. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryReceiverDisjoint.lean#L285

import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryReceiverDisjoint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Progress.FiniteEnvelope (InCube)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem receiver_deep_or_lane (c : ReceiverContext code) (r : ReceiverRole hcode hseed c) :
    (∃ column index,r=.q6 column index) ∨ (∃ index,r=.chain index) ∨
      Tile.Construction.Seed.Interior.Deep code.tiles.length r.move.1 := by sorry

end

end DeliveryReceiverDisjoint

end Intake

end Construction

end Tile
