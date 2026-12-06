-- Prove2me | Theorems.hex_2e.hex_2c.Thm_Tile_Construction_Progress_LosingIntake_losingIntakeClear
-- name    : Tile.Construction.Progress.LosingIntake.losingIntakeClear
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:56:57.813861+00:00
-- url     : https://prove2.me/theorems/2e2c01ec-9507-53de-a70c-193cd3d980a6
-- title:
--   Lemma losingIntakeClear (Progress.LosingIntake)
-- statement:
--   Auxiliary lemma `Tile.Construction.Progress.LosingIntake.losingIntakeClear` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Progress.LosingIntake`). Source docstring: **`LosingIntakeClear`**: a non-claim intake role of another side of the same receiver misses every RET/CD site and the LU site of the claimed context. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/LosingIntake.lean#L140

import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Progress.LosingIntake

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (Band)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Ret

theorem losingIntakeClear : LosingIntakeClear code hcode hseed := by sorry

end

end LosingIntake

end Progress

end Construction

end Tile
