-- Prove2me | Theorems.hex_3d.hex_63.Thm_Tile_Construction_Tower_Sites_TowerData_regL_occL
-- name    : Tile.Construction.Tower.Sites.TowerData.regL_occL
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:14:45.363277+00:00
-- url     : https://prove2.me/theorems/3d63138e-37fb-46ea-9d64-2b8a4ef8466f
-- title:
--   Lemma regL_occL (Tower.Records)
-- statement:
--   Auxiliary lemma `Tile.Construction.Tower.Sites.TowerData.regL_occL` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Tower.Records`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Records.lean#L285

import Definitions.hex_0b.hex_e4.Def_Tile_Construction_Tower_Records
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.AuthEdgeReindex

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

namespace TowerData

variable (T : TowerData code hcode hseed)

section Good

variable {p : Position 3} (hp : T.Present p)

end Good

theorem regL_occL {n : ℕ} (p : T.Occ n) (hle : T.snap (T.pos n p) ≤ n)
    (hb : ¬ Unbound (T.reg n p) ∨ T.snap (T.pos n p) = n) :
    (T.regL (T.occL n p)).source = AuthSource.reindex (T.g n) (T.reg n p) := by sorry

end TowerData

end

end Sites

end Tower

end Construction

end Tile
