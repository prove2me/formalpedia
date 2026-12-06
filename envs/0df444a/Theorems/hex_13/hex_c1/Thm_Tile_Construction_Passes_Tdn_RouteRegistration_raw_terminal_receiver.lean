-- Prove2me | Theorems.hex_13.hex_c1.Thm_Tile_Construction_Passes_Tdn_RouteRegistration_raw_terminal_receiver
-- name    : Tile.Construction.Passes.Tdn.RouteRegistration.raw_terminal_receiver
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:18:00.636493+00:00
-- url     : https://prove2.me/theorems/13c14649-4cf3-511e-b404-59b45172d1d5
-- title:
--   Lemma raw_terminal_receiver (Passes.Tdn.RouteRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdn.RouteRegistration.raw_terminal_receiver` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdn.RouteRegistration`). Source docstring: The raw nonfinal terminal birth supplies exactly the original next station LO3 query. Full-stock identification is consumed separately. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/RouteRegistration.lean#L786

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_d8.hex_76.Def_Tile_Construction_Tower_OwnerStable_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp ym)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Tdm.RouteRegistration (previous)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

attribute [local irreducible] SourcePiece.moves

theorem raw_terminal_receiver {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool) (source : r.source=.tdnRoute word j p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) (early : j.val<11) :
    ∃ (after : Occurrence) (nextPass : Pass),SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      (history.placement c).position=after.position ∧
      after.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn (stationLU nextPass (!p)) ∧
      (history.placement
          c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      (history.placement c).tile Tile.Checker.TreeStock.zm=some
        (Tile.Construction.Frames.Frozen.label r.frame.turn
            (Tile.Construction.Passes.Tdn.Core.lo nextPass (!p) 3)) := by sorry

end RouteRegistration

end Tdn

end Passes

end Construction

end Tile
