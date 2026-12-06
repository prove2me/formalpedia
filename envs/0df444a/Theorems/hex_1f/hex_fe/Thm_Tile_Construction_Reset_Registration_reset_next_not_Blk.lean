-- Prove2me | Theorems.hex_1f.hex_fe.Thm_Tile_Construction_Reset_Registration_reset_next_not_Blk
-- name    : Tile.Construction.Reset.Registration.reset_next_not_Blk
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:02:28.781538+00:00
-- url     : https://prove2.me/theorems/1ffedad9-681a-5d19-9a8d-b54a583b5abd
-- title:
--   Lemma reset_next_not_Blk (Reset.Registration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Reset.Registration.reset_next_not_Blk` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Reset.Registration`). Source docstring: Static separation of original source positions. No future birth or ambient vacancy is assumed. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/Registration.lean#L682

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Reset.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Passes.Driver

open Tile.Construction.FrameZero.Probe (keepReset)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell rawTile)

open Tile.Construction.Prefix.ProbeResetLN (Role Port typedFaces faces spell)

open Tile.Construction.Probe.Receivers (stile rtile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.PredCell Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

theorem reset_next_not_Blk (c : ReceiverContext code)
    (row : Fin c.height) (i : Fin (c.resetMoves hcode hseed row).length)
    (hn : i.val + 1 < (c.resetMoves hcode hseed row).length) :
    ((c.resetMoves hcode hseed row).get ⟨i.val+1, hn⟩).1 ∉
      (.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by sorry

end

end Registration

end Reset

end Construction

end Tile
