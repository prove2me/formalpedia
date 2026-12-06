-- Prove2me | Theorems.hex_1e.hex_95.Thm_Tile_Construction_Passes_Fan_HeadRegistration_raw_fan_head_admitted
-- name    : Tile.Construction.Passes.Fan.HeadRegistration.raw_fan_head_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:30:31.151012+00:00
-- url     : https://prove2.me/theorems/1e9551b8-060b-44b9-a651-eae535a50f5e
-- title:
--   Lemma raw_fan_head_admitted (Passes.Fan.HeadRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.HeadRegistration.raw_fan_head_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.HeadRegistration`). Source docstring: Complete original FAN head-parent source group, including all three fork branches, with no caller receiver or geometry hypotheses. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/HeadRegistration.lean#L363

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.HeadSegments Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadLocal

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

theorem raw_fan_head_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanHead root live) : Admitted raw c (prevOf T c hc) := by sorry

end

end HeadRegistration

end Fan

end Passes

end Construction

end Tile
