-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.travel_tdn_bits_local_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:30:40.076663+00:00
-- url     : https://prove2.me/submissions/9a81307b-2c00-457c-a5a6-cb5c96565f5c

import Definitions.hex_81.hex_13.Def_Tile_Construction_Passes_Delay_LegCrossConsistent_grp
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Definitions.hex_2d.hex_36.Def_Tile_Construction_Transport_PieceBoxStations
import Theorems.hex_79.hex_05.Thm_Tile_Construction_Travel_AdjacentConsistent_travel_RS

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

theorem tail_geom : tailC.Nodup ∧ (∀ c ∈ tailC, 0 ≤ c.1 ∧ c.1 ≤ 1) ∧
    ((0, 2, 0) : Pt) ∉ tailC ∧ ((0, 8, 6) : Pt) ∉ tailC ∧ ∀ c ∈ segC .first, c ∉ tailC := by
  decide

theorem seg_geom (ph : Phase) : (segC ph).Nodup ∧
    (∀ c ∈ segC ph, -32 ≤ c.1 ∧ c.1 ≤ 1 ∧ (c.1 ≤ -30 → c.2 = (8, 5)) ∧
      (0 ≤ c.1 → c.2 ≠ (8, 5))) ∧
    ((0, 8, 6) : Pt) ∉ segC ph ∧ ((0, 2, 0) : Pt) ∉ segC ph := by
  cases ph <;> decide +kernel

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -2 ≤ c.1 ∧ c.1 ≤ 2 ∧ c.2 ≠ (8, 5)) ∧
    ((0, 8, 4) : Pt) ∉ headC := by
  decide

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

theorem readerTile_eqT (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Travel.TrvReader.readerTile p s b r =
      relabel (spellT p s b) (readerTileL b (roleL r)) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Travel.TrvReader.readerTile, readerTileL, relabel, roleL] <;>
    split_ifs <;> rfl

theorem readerPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvReader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellT p s b)) := by
  simp only [Tile.Construction.Travel.TrvReader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eqT]
  cases b <;> rfl

theorem relabel_tile2T (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) =
      Tile.Construction.Travel.TrvStore.tile2 d₁ (g g₁) d₂ (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Travel.TrvStore.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStore.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  cases p <;>
  simp [Tile.Construction.Travel.TrvStore.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Travel.TrvStore.startTile, startTileL,
    Tile.Construction.Travel.TrvStore.startSecondTile, startSecondTileL,
    Tile.Construction.Travel.TrvStore.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Travel.TrvStore.northCornerTile, northCornerTileL,
    Tile.Construction.Travel.TrvStore.northRunTile, northRunTileL,
    Tile.Construction.Travel.TrvStore.evenTerminal, evenTerminalL,
    Tile.Construction.Travel.TrvStore.oddTerminal, oddTerminalL,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX,
    relabel_tile2T, spellT, spellW, baseT, baseT.storeEdgeT, Function.comp_def]

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem northShift_eqT : Tile.Construction.Travel.TrvStation.northShift =
    Tile.Construction.Passes.Lift.Lft1Station.northShift := rfl

theorem sourceStoreY_eqT : Tile.Construction.Travel.TrvStore.sourceStoreY =
    Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY := rfl

theorem storeX_eqT : Tile.Construction.Travel.TrvStore.storeX =
    Tile.Construction.Passes.Lift.Lft1Store.storeX := rfl

theorem changedStoreTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Travel.TrvStation.changedStoreTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Travel.TrvStation.changedStoreTile,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX]
  split_ifs <;> rfl

theorem storeBridge_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.storeBridge p s b =
      relabelMove (spellT p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Travel.TrvStation.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2T, Tile.Construction.Travel.TrvStore.storeX,
    Tile.Construction.Passes.Lift.Lft1Store.storeX]
  rfl

theorem nativeStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeStorePiece, rawStorePiece_eqT, nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [relabelMove, storeX_eqT, sourceStoreY_eqT, northShift_eqT]
  split_ifs with h <;>
    simp_all [relabelMove, changedStoreTile_eqT, storeBridge_eqT]

/-- The TRAVEL return path, re-indexed over the LIFT_1 return geometry.  This
is a definitional restatement: the TRAVEL and LIFT_1 return helpers have the
same bodies over the same `Tile.Construction.Passes.Delay.Return` list. -/
theorem nativeReturnPath_liftForm (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (List.finRange
          (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length).flatMap
        fun i =>
          let q := Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i
          let translated :=
            (Tile.Construction.Travel.TrvStation.northShift
                (Tile.Construction.Travel.TrvStore.sourceStoreY (written s b))
                (pos q.1 q.2.1 q.2.2),
              trvChangedReturnTileL p s b i)
          if Tile.Construction.Passes.Lift.Lft1Station.crossesDown p (written s b) i then
            [translated, Tile.Construction.Travel.TrvStation.returnBridge p s b]
          else [translated] := rfl

theorem nativeReturnPath_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [nativeReturnPath_liftForm, nativeReturnPathL, List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellT p s b) (changedReturnTileL p (written s b) i) =
      trvChangedReturnTileL p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL, trvChangedReturnTileL]
    split_ifs <;> rfl
  simp only [northShift_eqT, sourceStoreY_eqT]
  split_ifs with h
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Travel.TrvStation.returnBridge, relabel_tile2T,
      spellT, spellW, baseT]
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedLoTileL q t) =
      Tile.Construction.Travel.TrvStation.changedLoTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Travel.TrvStation.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eqT (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Travel.TrvReturn.oddLoTail p s b
      else Tile.Construction.Travel.TrvReturn.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellT p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Travel.TrvReturn.oddLoTail, oddLoTailL,
      Tile.Construction.Travel.TrvReturn.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2T, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeReturnPiece, nativeReturnPieceL, List.map_append,
    nativeReturnPath_eqT, loTail_eqT, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eqT]

/-- **The source TRAVEL station is the unsheared LIFT_1 local station**:
`Tile.Construction.Travel.TrvStation.stationPiece p s b` is
`Tile.Construction.Passes.Lift.Lift1J.stationPieceL` of shape `(p, b, written s b)` spelled in the
TRAVEL context `(p, s, b)`. -/
theorem stationPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.stationPiece, stationPieceL,
    Tile.Construction.Travel.TrvStation.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eqT, nativeStorePiece_eqT, nativeReturnPiece_eqT]
  congr 1
  · congr 1
    simp only [Tile.Construction.Travel.TrvGuide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Travel.TrvGuide.guideTile]
    split_ifs <;> simp_all [spellT, spellW, baseT, baseT.guidePortT,
      Tile.Construction.Travel.TrvGuide.incoming, Tile.Construction.Travel.TrvGuide.outgoing,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming,
          Tile.Construction.Passes.Lift.Lft1Guide.outgoing] <;>
      split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Travel.TrvStation.forkTile]
    split_ifs <;> rfl

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem entsT_map (p : Parity) (b w : Bool) :
    (entsT p b w).map (fun en => (P en.c, en.t)) = stationPieceL p b w := annotate_map _ _

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem reader_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.reader j p b =
        (readerN b).map (relabelMove (spellN j p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdn.Station.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa] <;> rfl

theorem store_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.store j p b =
        (storeN p b).map (relabelMove (spellN j p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdn.Station.store, storeN, relabelMove, relabel_tile2N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.returning j p b =
        (returningN p b).map (relabelMove (spellN j p b)) := by
  simp only [Tile.Construction.Passes.Tdn.Station.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdn.Station.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellN j p b)]
  rfl

theorem loTail_eq (j : Pass) (p : Bool) :
    Tile.Construction.Passes.Tdn.Station.loTail j p = (loTailN p).map
        (relabelMove (spellN j p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdn.Station.loTail, loTailN, relabelMove,
      relabel_tile2N,
    spellN, spellBase] <;> rfl

/-- `lo` labels do not read the bit. -/
theorem loTail_eq' (j : Pass) (p b : Bool) :
    (loTailN p).map (relabelMove (spellN j p b)) =
      (loTailN p).map (relabelMove (spellN j p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellN, spellBase]

theorem rawNative_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.rawNative j p b =
        (rawNativeN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdn.Station.patchLo3 j p q (relabel (spellN j p b) t) =
      relabel (spellN j p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdn.Station.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

/-- A spelled north17 bridge face edit is the spelling of the local edit. -/
theorem withFace_bridge (j : Pass) (p b : Bool) (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellN j p b) t) d
        (some (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b k o)) =
      relabel (spellN j p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.nativeStation j p b =
      (nativeStationN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdn.Station.bridge0,
      Tile.Construction.Passes.Tdn.Station.bridge1, bridge0N, bridge1N, relabel_tile2N, spellN,
          spellBase] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b (relabelMove (spellN j p b) m) =
      relabelMove (spellN j p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdn.Station.outerBaseMove, outerBaseMoveN, relabelMove]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem bridgeTile_relabel (j : Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing)
    (k : Fin 7) :
    relabel (spellN j p b) (bridgeTileN p b c k) = Tile.Construction.Passes.Tdn.Station.bridgeTile j
        p b c k := by
  cases c <;>
    simp only [bridgeTileN, Tile.Construction.Passes.Tdn.Station.bridgeTile,
        Tile.Construction.Passes.Tdn.Station.crossed] <;>
    split_ifs <;>
    simp only [shearBridgeTileN, Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
        relabel_tile2N] <;> rfl

theorem orderedStation_eq (j : Pass) (p b : Bool) :
    srcOrderedStation j p b = (orderedStationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcOrderedStation, nativeStation_eq, orderedStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, outerBaseMove_relabel]
  have hpos : (relabelMove (spellN j p b) m).1 = m.1 := rfl
  rw [hpos]
  split_ifs <;>
    simp [srcNorthBridgeMoves, srcReturnBridgeMoves, northBridgeMovesN, returnBridgeMovesN,
      List.map_ofFn, Function.comp_def, relabelMove, bridgeTile_relabel]

theorem guide_eq (j : Pass) (p b : Bool) :
    srcGuide j p = guidePieceL.map (relabelMove (spellN j p b)) := by
  simp only [srcGuide, guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile, relabel,
      guideTileL]
  split_ifs
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem fork_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.GuideFork.forkTile j p = relabel (spellN j p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdn.GuideFork.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL]
  split_ifs <;> rfl

/-- **The positioned source station is the local station spelled**: for every
pass `j`, parity `p` and bit `b`. -/
theorem srcStation_eq (j : Pass) (p b : Bool) :
    srcStation j p b = (stationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcStation, stationN, orderedStation_eq, guide_eq j p b, fork_eq j p b]
  simp [List.map_append, relabelMove]

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

theorem routeM_fst {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n : ℕ) :
    (routeM M n).map Prod.fst = (cellsR n).map P := by
  simp [routeM, cellsR, segG, headM, cT, cS, cH, mvS, List.map_map, Function.comp_def,
    List.map_flatMap]

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

theorem routeM_split (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    routeM M n = routeBody M n ++ [mvS M (sh32 0) luE] := by
  simp [routeM, routeBody, headM, List.map_append, List.append_assoc]

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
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

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Passes.Delay.Generation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Out.OutgoingSource

theorem bitRun_length {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool), (bitRun delta s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp only [bitRun, List.length_cons, bitRun_length delta _ w]

theorem output_length (m : Engine) (w : List Bool) : (Engine.output m w).length = w.length :=
  bitRun_length _ _ _

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

theorem ptOf_translate (v p : Position 3) :
    ptOf (Position.translate v p) = (v 0 + p 0, v 1 + p 1, v 2 + p 2) := rfl

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Transport.PieceBoxRoutes
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Transport.PieceBoxRoutes

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Cube (InBox ptOf_translate)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece)

theorem ptOf_P (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt) :
    ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P c) = c := rfl

/-- A block cell with `x ∈ [lo, hi]` and the R1 `y, z` range, shifted along `x`. -/
theorem shift_box {c s : Tile.Construction.Passes.Out.BtermLiftJ.Pt} {lo hi X : ℤ}
    (hc : lo ≤ c.1 ∧ c.1 ≤ hi)
    (hyz : -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18) (hs : s.2 = (0, 0))
    (h1 : -3 ≤ lo + s.1) (h2 : hi + s.1 ≤ 32 * X) :
    StdBox X (c + s) := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨s1, s2, s3⟩ := s
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  simp only [StdBox, InBox, Prod.mk_add_mk] at *
  omega

/-- `shift_box` for a placed block cell `P (c + s)`. -/
theorem shift_boxP {c s : Tile.Construction.Passes.Out.BtermLiftJ.Pt} {lo hi X : ℤ}
    (hc : lo ≤ c.1 ∧ c.1 ≤ hi)
    (hyz : -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18) (hs : s.2 = (0, 0))
    (h1 : -3 ≤ lo + s.1) (h2 : hi + s.1 ≤ 32 * X) :
    StdBox X (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P (c + s))) := by
  rw [ptOf_P]; exact shift_box hc hyz hs h1 h2

section Bterm

open Tile.Construction.Passes.Out.BtermLiftJ

/-- The `y, z` extents of the four fixed blocks of the keyed return. -/
theorem bt_yz : ∀ c ∈ tailC ++ segC .first ++ segC .middle ++ headC,
    -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 := by
  decide +kernel

theorem mem_segsM {k : ℕ} {m} (hm : m ∈ segsM k) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ x ∈ segPiece .middle, m = toMove (sh j) x := by
  induction k with
  | zero => simp [segsM] at hm
  | succ k ih =>
    rw [segsM, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact ⟨k + 1, by omega, le_rfl, x, hx, rfl⟩
    · obtain ⟨j, h1, h2, x, hx, rfl⟩ := ih hm
      exact ⟨j, h1, by omega, x, hx, rfl⟩

theorem sh_snd (k : ℕ) : (sh k).2 = (0, 0) := rfl

theorem sh_fst (k : ℕ) : (sh k).1 = 32 * (k : ℤ) - 1 := rfl

/-- **The keyed OUT return over `k + 1` stations lies in the pass box of length `k + 1`.** -/
theorem bodyM_box (k : ℕ) {m} (hm : m ∈ bodyM k) :
    StdBox ((k : ℤ) + 1) (ptOf m.1) := by
  have hT : ∀ c ∈ tailC, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hF : ∀ c ∈ segC .first, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hM : ∀ c ∈ segC .middle, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hH : ∀ c ∈ headC, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  simp only [bodyM, List.mem_append] at hm
  rcases hm with hm | hm | hm | hm
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ tailC := List.mem_map_of_mem hx
    exact shift_boxP (tail_geom.2.1 _ hc) (hT _ hc) (sh_snd _) (by rw [sh_fst]; push_cast; omega)
      (by rw [sh_fst]; push_cast; omega)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ segC .first := List.mem_map_of_mem hx
    have hg := (seg_geom .first).2.1 _ hc
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hF _ hc) (sh_snd _) (by rw [sh_fst]; push_cast; omega)
      (by rw [sh_fst]; push_cast; omega)
  · obtain ⟨j, hj1, hjk, x, hx, rfl⟩ := mem_segsM hm
    have hc : x.1 ∈ segC .middle := List.mem_map_of_mem hx
    have hg := (seg_geom .middle).2.1 _ hc
    have hj1' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    have hjk' : (j : ℤ) ≤ k := by exact_mod_cast hjk
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hM _ hc) (sh_snd _) (by rw [sh_fst]; omega)
      (by rw [sh_fst]; omega)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ headC := by
      simp only [headC, List.map_append, List.mem_append]
      exact Or.inl (List.mem_map_of_mem hx)
    have hg := head_geom.2.1 _ hc
    have hk : (0 : ℤ) ≤ k := by positivity
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hH _ hc) (sh_snd _) (by rw [sh_fst]; omega)
      (by rw [sh_fst]; omega)

end Bterm

theorem travelRoute_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) word.bits) =
          some (.live key))
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelRoute word p mode key live).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  simp only [Tile.Construction.Travel.J.trvRoute, Tile.Construction.Travel.J.outRouteRL,
      List.map_cons, List.mem_cons,
    List.map_map] at hm'
  rcases hm' with rfl | hm'
  · show StdBox _ (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Out.BtermLiftJ.headCell _)))
    rw [ptOf_P]
    simp only [StdBox, InBox, Tile.Construction.Passes.Out.BtermLiftJ.headCell,
        Tile.Construction.Passes.Out.BtermLiftJ.sh, Prod.mk_add_mk]
    omega
  · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
    have h := bodyM_box _ hm0
    show StdBox _ (ptOf m0.1)
    simp only [StdBox, InBox] at h ⊢
    omega

section Tdn

open Tile.Construction.Passes.Tdn.RouteJ

end Tdn

end Tile.Construction.Transport.PieceBoxRoutes



end

end

-- source: Tile.Construction.Transport.PieceBoxStations
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Transport.PieceBoxStations

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Cube (InBox ptOf_translate)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Transport.PieceBoxRoutes (StdBox)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece)

section Shear

open Tile.Construction.Passes.Lift.Lft1Shear

end Shear

/-- The cells of the eight local stations (`Tile.Construction.Passes.Lift.Lift1J.stationPieceL`). -/
theorem stationL_box (p : Parity) (b w : Bool) :
    ∀ q ∈ (Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b w).map Prod.fst,
      -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 25 ∧ -1 ≤ q 2 ∧ q 2 ≤ 11 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem travel_station_cell (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) {m : SMove} (hm : m ∈ Tile.Construction.Travel.TrvStation.stationPiece p s b) :
    -1 ≤ m.1 0 ∧ m.1 0 ≤ 31 ∧ -1 ≤ m.1 1 ∧ m.1 1 ≤ 25 ∧ -1 ≤ m.1 2 ∧ m.1 2 ≤ 11 := by
  rw [Tile.Construction.Travel.J.stationPiece_eqT] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact stationL_box p b _ x.1 (List.mem_map_of_mem hx)

section Route

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

end Route

section Lift1

open Tile.Construction.Passes.Lift.Lft1Shear

end Lift1

section Copy

open Tile.Construction.Passes.Lift.CopyFamily

end Copy

theorem travelStation_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelStation word p mode c).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,
      List.map_map] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have h := travel_station_cell p _ _ hx
  have hc := c.isLt
  show StdBox _ (ptOf (Position.translate _ x.1))
  rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
  simp only [StdBox, InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

end Tile.Construction.Transport.PieceBoxStations



end

end

-- source: Tile.Construction.Travel.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame Engine)

noncomputable section

/-- Every source TRAVEL station retains exactly the annotated native cells. -/
theorem native_station_positions (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) :
    (Tile.Construction.Travel.TrvStation.stationPiece p s b).map Prod.fst =
    (Tile.Construction.Travel.J.entsT p b (Tile.Construction.Travel.TrvControl.written s b)).map
        (fun en => P en.c) := by
  rw [Tile.Construction.Travel.J.stationPiece_eqT,←Tile.Construction.Travel.J.entsT_map]
  simp only [List.map_map,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- The actual source station uses the positive column index, its actual prefix
control state and its actual read bit. -/
theorem station_positions (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (turn : Fin 4) :
    ((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst =
    (Tile.Construction.Travel.J.entsT p (w.bits[c.val])
      (Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
        (w.bits[c.val]))).map (fun en => P (sx (32*(c.val : Int)) en.c)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,List.map_map,
      Function.comp_def]
  change (Tile.Construction.Travel.TrvStation.stationPiece p
      (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val])).map
      (fun m => Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val) m.1) = _
  have h := congrArg (List.map (Position.translate
    (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val)))
    (native_station_positions p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]))
  simp only [List.map_map,Function.comp_def] at h
  rw [h]
  apply List.map_congr_left
  intro en hen
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt]
  funext q
  fin_cases q <;> simp [P,sx,Position.translate,add_comm]

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headC cellsM mem_segsC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

/-- Exact positions of the actually emitted return, retaining its reset
head and its original body and excluding the reference successor LU. -/
theorem route_positions (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (turn : Fin 4) :
    ((SourcePiece.travelRoute w p mode key live).moves turn).map Prod.fst =
      P (Tile.Construction.Passes.Out.BtermLiftJ.headCell (w.bits.length-1)) ::
        (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (w.bits.length-1)).map Prod.fst := by
  simp only [SourcePiece.moves,Tile.Construction.Travel.J.trvRoute,
      Tile.Construction.Travel.J.outRouteRL,
    List.map_map,List.map_cons,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove]

end

end Tile.Construction.Travel.Consistent



end

-- source: Tile.Construction.Passes.Tdm.TdnConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent LL)

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- The same full local station geometry is used in both families.
    Only position is projected; there is NO identification of tiles. -/
theorem relabelled_shape_positions (p b : Bool) (g : LL → String) :
    (((Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove g)).map Prod.fst) =
      (Tile.Construction.Passes.Tdn.StructJ.entsN p b).map (fun en => P en.c) := by
  rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map, Function.comp_def, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- The exact column shift, arbitrary source spelling and unchanged
    renderer yield the common shape positions. -/
theorem shifted_shape_positions (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) (g : LL → String) (turn : Fin 4) :
    (((Tile.Construction.Passes.Out.OutgoingSource.shiftMoves
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val)
      ((Tile.Construction.Passes.Tdn.StructJ.stationN p (w.bits[c.val]'c.isLt)).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove g))).map
      (fun m => (m.1,Tile.Construction.Passes.Out.OutgoingSource.plainTile turn m.2))).map
          Prod.fst) =
    (Tile.Construction.Passes.Tdn.StructJ.entsN p (w.bits[c.val]'c.isLt)).map
      (fun en => P (sx (32 * (c.val : Int)) en.c)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,List.map_map,Function.comp_def]
  have hp := congrArg (List.map
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length
          c.val)))
    (relabelled_shape_positions p (w.bits[c.val]'c.isLt) g)
  simp only [List.map_map,Function.comp_def] at hp
  rw [hp]
  apply List.map_congr_left
  intro en hen
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt]
  funext q
  fin_cases q <;> simp [P,sx,Position.translate,add_comm]

/-- TDN's original source, including bridges and full source spelling. -/
theorem tdnStation_positions (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool) (c : Fin w.bits.length) (turn : Fin 4) :
    (((SourcePiece.tdnStation w j p c).moves turn).map Prod.fst) =
      stationSites w p c := by
  simpa only [SourcePiece.moves,Tile.Construction.Passes.Tdn.StructJ.srcStation_eq,
    stationSites] using
    shifted_shape_positions w p c
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p (w.bits[c.val]'c.isLt)) turn

end

end Tile.Construction.Passes.Tdm.TdnConsistent



end

-- source: Tile.Construction.Passes.Out.LiftConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Chain.LiftOutBox

end Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headC cellsM mem_segsC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermStations

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.Construction.Passes.Out.BtermLiftJ

theorem P3_P (c : Pt) : Tile.Construction.Passes.Lift.Lift1J.P3 (P c) = c := rfl

theorem bodyM_positions (m : Nat) :
    (bodyM m).map (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = bodyCells m := by
  have h : ((bodyM m).map Prod.fst).map Tile.Construction.Passes.Lift.Lift1J.P3 = bodyCells m := by
    simp only [bodyM,bodyCells,List.map_append,map_fst_toMove,segsM_fst,
      List.map_map,Function.comp_def,P3_P,tailC,segC]
    simp only [toMove,P3_P]
    have hid : (segsC m).map (fun x => x) = segsC m := by
      change (segsC m).map id = segsC m
      exact List.map_id _
    rw [hid]
  simpa only [List.map_map,Function.comp_def] using h

end Tile.Construction.Passes.Out.LiftConsistent.BtermStations

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent



end

-- source: Tile.Construction.Travel.AdjacentConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.AdjacentConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine SourcePiece RunContext NativeFrame bitRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At cK mk0 wTrv)

open Tile.Construction.Travel.Word (stageVal stageWord)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent Pt)

/-- Every output bit is the transition output at the retained input prefix. -/
theorem bitRun_output_get? {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (word : List Bool) (st : State) (c : Nat),
      (bitRun delta st word).1[c]? =
        word[c]?.map (fun b => (delta (Tile.Construction.Passes.Out.OutgoingSource.controlAt delta
                                st word c) b).1) := by
  intro word
  induction word with
  | nil => intro st c; simp [bitRun]
  | cons b word ih =>
    intro st c
    cases c with
    | zero => simp [bitRun,Tile.Construction.Passes.Out.OutgoingSource.controlAt]
    | succ c =>
      simpa only
          [bitRun,List.getElem?_cons_succ,Tile.Construction.Passes.Out.OutgoingSource.controlAt,
          List.take_succ_cons] using
        ih (delta st b).2 c

/-- The read bit of the written word is exactly this station's written bit. -/
theorem travel_output_get (w : List Bool) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Nat) (hc : c < w.length) :
    (Engine.output (.travel mode) w)[c]'(by
        rw [Tile.Construction.Passes.Delay.Generation.output_length];exact hc) =
      Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w c) w[c] := by
  have h := bitRun_output_get? (Engine.delta (.travel mode)) w (Engine.initial (.travel mode)) c
  change (Engine.output (.travel mode) w)[c]? =
    w[c]?.map (fun b => Tile.Construction.Travel.TrvControl.written
        (Engine.stateAt (.travel mode) w c) b) at h
  have ho : c < (Engine.output (.travel mode) w).length := by
    rw [Tile.Construction.Passes.Delay.Generation.output_length]
    exact hc
  simpa only [List.getElem?_eq_getElem hc,List.getElem?_eq_getElem ho,
    Option.map_some,Option.some.injEq] using h

theorem station_bounds_checked (p : Parity) (b w : Bool) :
    station_bounds_check p b w = true := by
  cases p <;> cases b <;> cases w <;> decide

theorem station_pair_checked (p : Parity) (b w v : Bool) :
    station_pair_check p b w v = true := by
  cases p <;> cases b <;> cases w <;> cases v <;> decide

/-- The checked source bounds apply to every actual native station entry. -/
theorem station_bounds (p : Parity) (b w : Bool) (a : Ent)
    (ha : a ∈ Tile.Construction.Travel.J.entsT p b w) :
    -1 ≤ a.c.2.1 ∧ a.c.2.1 ≤ 20 ∧ (16 ≤ a.c.2.1 → a.c.1 ≤ 5) ∧
      a.c ≠ (-1,18,0) ∧ (a.c.1 = 31 → a.c.2.1 ≤ 3 → a.c = (31,1,0)) := by
  have h := List.all_eq_true.mp (station_bounds_checked p b w) a ha
  simpa only [decide_eq_true_eq] using h

/-- At the same column the actual written/read bit coupling excludes the
only possible upper-store versus lower-reader overlap. -/
theorem station_pair_same_column_ne (p : Parity) (b w v : Bool) (a z : Ent)
    (ha : a ∈ Tile.Construction.Travel.J.entsT p b w) (hz : z ∈
        Tile.Construction.Travel.J.entsT p.flip w v)
    (haY : 16 ≤ a.c.2.1) (hzY : z.c.2.1 ≤ 3) :
    a.c ≠ (z.c.1,17+z.c.2.1,z.c.2.2) := by
  have ha' : a ∈ (Tile.Construction.Travel.J.entsT p b w).filter
      (fun a => decide (16 ≤ a.c.2.1)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro ha haY
  have hz' : z ∈ (Tile.Construction.Travel.J.entsT p.flip w v).filter
      (fun z => decide (z.c.2.1 ≤ 3)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro hz hzY
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (station_pair_checked p b w v) a ha') z hz'
  simpa only [decide_eq_true_eq] using h

/-- Original adjacent station columns are disjoint once equal column
indices imply the actual read/write bit relation. Different-column
boundary exclusion requires no relation between their read bits. -/
theorem station_pair_positions_ne (p : Parity) (b w b' v : Bool)
    (a z : Ent) (ha : a ∈ Tile.Construction.Travel.J.entsT p b w)
    (hz : z ∈ Tile.Construction.Travel.J.entsT p.flip b' v) (c d : Nat)
    (hcouple : c = d → b' = w) :
    Tile.Construction.Chain.LiftOutBox.sx (32*(c:Int)) a.c ≠
      up17 (Tile.Construction.Chain.LiftOutBox.sx (32*(d:Int)) z.c) := by
  obtain ⟨hay0,hay1,hax,hanot,-⟩ := station_bounds p b w a ha
  obtain ⟨hzy0,hzy1,-,-,hzright⟩ := station_bounds p.flip b' v z hz
  obtain ⟨haxrange,-,-⟩ := (Tile.Construction.Travel.J.allShapesT p b w).slab a ha
  obtain ⟨hzxrange,-,-⟩ := (Tile.Construction.Travel.J.allShapesT p.flip b' v).slab z hz
  intro he
  have hx := congrArg (fun q : Pt => q.1) he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [Tile.Construction.Chain.LiftOutBox.sx,up17] at hx hy hh
  have haY : 16 ≤ a.c.2.1 := by omega
  have hzY : z.c.2.1 ≤ 3 := by omega
  have hax5 := hax haY
  by_cases hcd : c = d
  · have hread := hcouple hcd
    subst d
    subst b'
    apply station_pair_same_column_ne p b w v a z ha hz haY hzY
    apply Prod.ext
    · omega
    · apply Prod.ext <;> omega
  · have hnear : c = d+1 := by omega
    have hzX : z.c.1 = 31 := by omega
    have haX : a.c.1 = -1 := by omega
    have hfork := hzright hzX hzY
    have hzY1 : z.c.2.1 = 1 := congrArg (fun q : Pt => q.2.1) hfork
    have hzZ0 : z.c.2.2 = 0 := congrArg (fun q : Pt => q.2.2) hfork
    apply hanot
    exact Prod.ext haX (Prod.ext (by change a.c.2.1 = 18; omega)
      (by change a.c.2.2 = 0; omega))

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC mem_segsC)

open Tile.Construction.Family.SelectKeyedRoute (Phase)

open Tile.Construction.Chain.LiftOutBox (sx)

/-- Source-body decomposition, using the checked arbitrary-length mem_segsC. -/
theorem route_cases (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ trvCells (L - 1)) :
    q = headCell (L - 1) ∨
    (∃ t ∈ tailC, q = t + sh L) ∨
    (∃ a ∈ segC .first, q = a + sh L) ∨
    (∃ j : Nat, 1 ≤ j ∧ j < L ∧
      ∃ a ∈ segC .middle, q = a + sh j) ∨
    (∃ a ∈ headPiece.map Prod.fst, q = a + sh 0) := by
  have hsub : (L - 1) + 1 = L := by omega
  simp only [trvCells, Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,
    hsub, List.mem_cons, List.mem_append] at hq
  rcases hq with hhead | ht | hf | hm | hh
  · exact Or.inl hhead
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp ht
    exact Or.inr (Or.inl ⟨a, ha, he.symm⟩)
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hf
    exact Or.inr (Or.inr (Or.inl ⟨a, ha, he.symm⟩))
  · obtain ⟨j, hj1, hjm, a, ha, rfl⟩ := mem_segsC hm
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨j, hj1, by omega, a, ha, rfl⟩)))
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hh
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, he.symm⟩)))

theorem tail_y :
    ∀ a ∈ tailC, a.2.1 ≤ 8 := by decide

theorem seg_y (ph : Phase) :
    ∀ a ∈ segC ph,
      8 ≤ a.2.1 ∧ a.2.1 ≤ (if ph = .first then (18 : ℤ) else 19) := by
  cases ph <;> decide

theorem head_box :
    ∀ a ∈ headPiece.map Prod.fst,
      -2 ≤ a.1 ∧ a.1 ≤ 2 ∧ 8 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by
  decide

theorem rr_head_middle_check :
    ((headPiece.map Prod.fst).all fun a =>
      (segC .middle).all fun b =>
        decide (a + sh 0 ≠ up17 (b + sh 1))) = true := by
  decide

theorem rr_head_head_check :
    ((headPiece.map Prod.fst).all fun a =>
      (headPiece.map Prod.fst).all fun b =>
        decide (a + sh 0 ≠ up17 (b + sh 0))) = true := by
  decide

theorem rr_head_middle_ne (a b : Pt)
    (ha : a ∈ headPiece.map Prod.fst)
    (hb : b ∈ segC .middle) :
    a + sh 0 ≠ up17 (b + sh 1) :=
  of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      rr_head_middle_check) a ha)) b hb)

theorem rr_head_head_ne (a b : Pt)
    (ha : a ∈ headPiece.map Prod.fst)
    (hb : b ∈ headPiece.map Prod.fst) :
    a + sh 0 ≠ up17 (b + sh 0) :=
  of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      rr_head_head_check) a ha)) b hb)

theorem rr_high_before_tail (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1))
    (hy : 19 ≤ q.2.1) :
    q.1 < 32 * (L : ℤ) - 1 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
  · obtain ⟨a, ha, rfl⟩ := ht
    have hya := tail_y a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := hf
    have hya : a.2.1 ≤ 18 := by simpa using (seg_y .first a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hxa := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .middle).2.1 a ha
    have hj : (j : ℤ) < L := by exact_mod_cast hjL
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at *
    omega
  · obtain ⟨a, ha, rfl⟩ := hh
    have hxa := head_box a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add]
    omega

theorem rr_top_is_head (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1))
    (hy : 25 ≤ q.2.1) :
    ∃ a ∈ headPiece.map Prod.fst, q = a + sh 0 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
  · obtain ⟨a, ha, rfl⟩ := ht
    have hya := tail_y a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := hf
    have hya : a.2.1 ≤ 18 := by simpa using (seg_y .first a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hya := (seg_y .middle a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · exact hh

/-- OLD emitted route / NEXT emitted route, with exactly the same width.
    The native +17 shift acts on the entire next return, including its
    head, and neither route contains its prospective LU. -/
theorem travel_RR (L : Nat) (hL : 2 ≤ L)
    (q r : Pt) (hq : q ∈ trvCells (L - 1))
    (hr : r ∈ trvCells (L - 1)) :
    q ≠ up17 r := by
  intro heq
  rcases route_cases L hL r hr with rh | rt | rf | rm | rhd
  · subst r
    have hy : 19 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      simp [up17, headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    have hx := rr_high_before_tail L hL q hq hy
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    omega
  · obtain ⟨b, hb, rfl⟩ := rt
    have hy : 19 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby : 2 ≤ b.2.1 := by
        -- Original tail starts after (0,2,0), ending at the fork y=8.
        exact (show ∀ x ∈ tailC, 2 ≤ x.2.1 from by decide) b hb
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    have hx := rr_high_before_tail L hL q hq hy
    have hb0 : 0 ≤ b.1 := (Tile.Construction.Passes.Out.BtermLiftJ.tail_geom).2.1 b hb |>.1
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    omega
  · obtain ⟨b, hb, rfl⟩ := rf
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (seg_y .first b hb).1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    have hxa := (head_box a ha).2.1
    have hxb := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .first).2.1 b hb |>.1
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    have hcast : (2 : ℤ) ≤ L := by exact_mod_cast hL
    omega
  · obtain ⟨j, hj1, hjL, b, hb, rfl⟩ := rm
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (seg_y .middle b hb).1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    by_cases hj : j = 1
    · subst j
      exact rr_head_middle_ne a b ha hb heq
    · have hj2 : (2 : ℤ) ≤ j := by omega
      have hxa := (head_box a ha).2.1
      have hxb := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .middle).2.1 b hb |>.1
      have h := congrArg (fun x : Pt => x.1) heq
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
  · obtain ⟨b, hb, rfl⟩ := rhd
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (head_box b hb).2.2.1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    exact rr_head_head_ne a b ha hb heq

/-- OLD native station / NEXT emitted return. Only the next tail has
small enough y to meet the old station, and lies strictly beyond its
last possible high store column. -/
theorem travel_SR (L : Nat) (hL : 2 ≤ L) (p : Parity) (b v : Bool)
    (c : Nat) (hc : c < L) (a : Ent) (ha : a ∈ Tile.Construction.Travel.J.entsT p b v)
    (q : Pt) (hq : q ∈ trvCells (L-1)) :
    sx (32*(c:Int)) a.c ≠ up17 q := by
  obtain ⟨hay0,hay1,hax,-,-⟩ := station_bounds p b v a ha
  intro he
  have hx := congrArg (fun z : Pt => z.1) he
  have hy := congrArg (fun z : Pt => z.2.1) he
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [sx,up17,headCell,sh] at hx hy
    have hhigh : 16 ≤ a.c.2.1 := by omega
    have hax5 := hax hhigh
    omega
  · obtain ⟨t,ht,rfl⟩ := ht
    have hty : 2 ≤ t.2.1 := (show ∀ x ∈ tailC, 2 ≤ x.2.1 from by decide) t ht
    have htx := (Tile.Construction.Passes.Out.BtermLiftJ.tail_geom).2.1 t ht
    simp [sx,up17,sh] at hx hy
    have hhigh : 16 ≤ a.c.2.1 := by omega
    have hax5 := hax hhigh
    omega
  · obtain ⟨t,ht,rfl⟩ := hf
    have hty := (seg_y .first t ht).1
    simp [sx,up17,sh] at hy
    omega
  · obtain ⟨j,hj0,hjL,t,ht,rfl⟩ := hm
    have hty := (seg_y .middle t ht).1
    simp [sx,up17,sh] at hy
    omega
  · obtain ⟨t,ht,rfl⟩ := hh
    have hty := (head_box t ht).2.2.1
    simp [sx,up17,sh] at hy
    omega

/-- Exact source projection, retaining the reset-tail head and excluding
its prospective next LU. No parity, spelling or key is changed. -/
theorem travel_route_cells (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w.bits) =
        some (.live key))
    (turn : Fin 4) :
    ((SourcePiece.travelRoute w p mode key live).moves turn).map
      (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = trvCells (w.bits.length-1) := by
  have h := congrArg (List.map Tile.Construction.Passes.Lift.Lift1J.P3)
    (Tile.Construction.Travel.Consistent.route_positions w p mode key live turn)
  simp only [List.map_cons,List.map_map,Function.comp_def] at h
  change ((SourcePiece.travelRoute w p mode key live).moves turn).map
    (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = headCell (w.bits.length-1) ::
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (w.bits.length-1)).map
          (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) at h
  rw [Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyM_positions] at h
  exact h

end Tile.Construction.Travel.AdjacentConsistent



end

-- source: Tile.Construction.Passes.Tdm.ShearBoundaryConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ShearBoundaryConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

/-- Only the four original station shapes are compared, at their actual
low coordinates. Widths, columns, words and pass indices remain symbolic. -/
theorem station_low_checked (p b : Bool) :
    ((Tile.Construction.Passes.Tdn.StructJ.entsN p b).filter (fun e => decide (e.c.2.1 ≤ 8))).all
      (fun e => decide (e.c ∈ (Tile.Construction.Travel.J.entsT
          (Tile.Construction.Passes.Tdn.StructJ.par p) b b).map Ent.c)) = true := by
  cases p <;> cases b <;> decide

/-- The original negative station has an unchanged unsheared position
below the outer and north bridge bands. This identifies positions only. -/
theorem negative_station_low_unsheared (p b : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b) (hy : e.c.2.1 ≤ 8) :
    e.c ∈ (Tile.Construction.Travel.J.entsT (Tile.Construction.Passes.Tdn.StructJ.par p) b b).map
        Ent.c := by
  have hm : e ∈ (Tile.Construction.Passes.Tdn.StructJ.entsN p b).filter
      (fun e => decide (e.c.2.1 ≤ 8)) :=
    List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩
  exact of_decide_eq_true (List.all_eq_true.mp (station_low_checked p b) e hm)

/-- Original fixed tail block, including its retained reset head. -/
theorem tail_low_checked :
    (Tile.Construction.Passes.Tdn.RouteJ.cT.filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q + (-31,0,0) ∈ (0,2,0) :: tailC)) = true := by decide

/-- Original first/middle lower path, west chain and fork. No list over
word lengths or controller states is evaluated. -/
theorem segment_low_checked (first : Bool) :
    ((Tile.Construction.Passes.Tdn.RouteJ.cS first).filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q + (-31,0,0) ∈ segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- The reference LU has y=18 and contributes nothing to this low band. -/
theorem head_low_checked :
    (Tile.Construction.Passes.Tdn.RouteJ.cH.filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q + (1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide

theorem low_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (q.2.1 ≤ 8))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : q.2.1 ≤ 8) : F q :=
  of_decide_eq_true (List.all_eq_true.mp h q
    (List.mem_filter.mpr ⟨hq,by simpa only [decide_eq_true_eq] using hy⟩))

theorem offset_eq (q : Pt) (k : Nat) :
    q + Tile.Construction.Passes.Tdn.RouteJ.sh32 k = (q + (-31,0,0)) + sh (k+1) := by
  apply Prod.ext
  · simp only [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh,Prod.fst_add,Prod.fst,Nat.cast_add,
      Nat.cast_one]
    ring
  · apply Prod.ext <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]

theorem middle_mem (q : Pt) (hq : q ∈ segC .middle) (k m : Nat)
    (hk : 1 ≤ k) (hkm : k ≤ m) : q + sh k ∈ Tile.Construction.Passes.Out.BtermLiftJ.segsC m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,List.mem_append]
    by_cases he : k=m+1
    · left
      exact List.mem_map.mpr ⟨q,hq,by rw [he]⟩
    · exact Or.inr (ih (by omega))

/-- Symbolic repetition of the original fixed source blocks. The full
negative route's reference LU is harmless only because this is a low-band
projection: no LU is added to the target emitted TRAVEL body. -/
theorem negative_cells_low_unsheared (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ Tile.Construction.Passes.Tdn.RouteJ.cellsR L) (hy : q.2.1 ≤ 8) :
    q ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  unfold Tile.Construction.Passes.Tdn.RouteJ.cellsR at hq
  simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_reverse,List.mem_range] at hq
  change q ∈ headCell (L-1) :: Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells
      (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases hq with ⟨a,ha,rfl⟩ | ⟨i,hi,⟨a,ha,rfl⟩⟩ | ⟨a,ha,rfl⟩
  · have halow : a.2.1 ≤ 8 := by simpa [Tile.Construction.Passes.Tdn.RouteJ.sh32] using hy
    have hm := low_member tail_low_checked ha halow
    simp only [List.mem_cons] at hm
    have hoff : a + Tile.Construction.Passes.Tdn.RouteJ.sh32 ((L:Int)-1) =
        (a+(-31,0,0)) + sh L := by
      apply Prod.ext
      · simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]; ring
      · apply Prod.ext <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]
    rcases hm with he | hm
    · left
      simpa only [headCell,hlen,he] using hoff
    · exact Or.inr (Or.inl ⟨_,hm,hoff.symm⟩)
  · have halow : a.2.1 ≤ 8 := by simpa [Tile.Construction.Passes.Tdn.RouteJ.sh32] using hy
    have hm := low_member (segment_low_checked (decide (i+1=L))) ha halow
    have hoff := offset_eq a i
    by_cases he : i+1=L
    · simp only [he,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by simpa only [he] using hoff.symm⟩))
    · simp only [decide_eq_false_iff_not.mpr he,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (hoff ▸ middle_mem _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have halow : a.2.1 ≤ 8 := by simpa [Tile.Construction.Passes.Tdn.RouteJ.sh32] using hy
    have hm := low_member head_low_checked ha halow
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    apply Prod.ext
    · simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]
    · apply Prod.ext <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]

/-- Actual arbitrary-spelling routeBody membership, with every full tile
retained until projecting its position. No new source-key premise is used. -/
theorem negative_route_low_unsheared (L : Nat) (hL : 2 ≤ L)
    {Label : Type} [DecidableEq Label]
    (M : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
      Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 Label)
    (a : Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 Label)
    (ha : a ∈ Tile.Construction.Passes.Tdn.RouteJ.routeBody M L) (hy : a.1 1 ≤ 8) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ trvCells (L-1) := by
  have hp := List.mem_map_of_mem (f := Prod.fst) ha
  have hf := Tile.Construction.Passes.Tdn.RouteJ.routeM_fst M L
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,List.map_append] at hf
  have hc : a.1 ∈ (Tile.Construction.Passes.Tdn.RouteJ.cellsR L).map P := by
    rw [←hf]
    exact List.mem_append_left _ hp
  obtain ⟨q,hq,heq⟩ := List.mem_map.mp hc
  have he : Tile.Construction.Passes.Lift.Lift1J.P3 a.1=q := by rw [←heq]; rfl
  rw [he]
  apply negative_cells_low_unsheared L hL q hq
  change (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1 ≤ 8 at hy
  rwa [he] at hy

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion Engine StringMove)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (up17)

theorem station_low_geometry (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) (q : Position 3)
    (hq : q ∈ (Tile.Construction.Passes.Tdn.StructJ.entsN p w.bits[c.val]).map
      (fun e => P (sx (32*(c.val:Int)) e.c))) (hy : q 1 ≤ 8) :
    LowGeometry w p q := by
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hq
  have hey : e.c.2.1 ≤ 8 := by rw [←heq] at hy; exact hy
  obtain ⟨z,hz,hze⟩ := List.mem_map.mp (negative_station_low_unsheared p _ e he hey)
  exact Or.inl ⟨c,z,hz,by rw [←heq,←hze]; rfl⟩

theorem tdn_low_geometry (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool) (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).flatMap
      (fun P => P.moves turn)) (hy : a.1 1 ≤ 8) : LowGeometry w p a.1 := by
  obtain ⟨piece,hpiece,ham⟩ := List.mem_flatMap.mp ha
  simp only [Tile.Construction.Arm.Passes.passPieces,List.mem_append,List.mem_map,
      List.mem_singleton] at hpiece
  rcases hpiece with ⟨c,_,rfl⟩ | rfl
  · have hp := List.mem_map_of_mem (f := Prod.fst) ham
    rw [Tile.Construction.Passes.Tdm.TdnConsistent.tdnStation_positions] at hp
    exact station_low_geometry w p c a.1 hp hy
  · simp only [SourcePiece.moves,List.mem_map] at ham
    obtain ⟨m,hm,rfl⟩ := ham
    exact Or.inr (negative_route_low_unsheared _ hL _ m hm hy)

/-- Exact old emitted membership, using existing station and body source
projections and the existing whole-piece box producer. -/
theorem travel_geometry (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (a : StringMove) (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap
      (fun P => P.moves turn)) : TravelGeometry w p mode a.1 ∧ a.1 1 ≤ 25 := by
  classical
  obtain ⟨piece,hpiece,ham⟩ := List.mem_flatMap.mp ha
  simp only [Tile.Construction.Arm.Passes.travelPieces,List.mem_append,List.mem_map] at hpiece
  rcases hpiece with ⟨c,_,rfl⟩ | hpiece
  · have hp := List.mem_map_of_mem (f := Prod.fst) ham
    rw [Tile.Construction.Travel.Consistent.station_positions] at hp
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hp
    exact ⟨Or.inl ⟨c,e,he,by rw [←heq]; rfl⟩,
      (Tile.Construction.Transport.PieceBoxStations.travelStation_box w p mode c turn ham).2.2.2.1⟩
  · by_cases hex : ∃ key, Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) w.bits) =
        some (.live key)
    · rw [dif_pos hex] at hpiece
      have hpiece' := List.mem_singleton.mp hpiece
      subst piece
      refine ⟨Or.inr ?_,?_⟩
      · rw [←Tile.Construction.Travel.AdjacentConsistent.travel_route_cells w p mode hex.choose
          hex.choose_spec turn]
        exact List.mem_map_of_mem ham
      · exact (Tile.Construction.Transport.PieceBoxRoutes.travelRoute_box w p mode hex.choose
          hex.choose_spec
          (by omega) turn ham).2.2.2.1
    · rw [dif_neg hex] at hpiece
      cases hpiece

theorem par_toBool (p : Parity) : Tile.Construction.Passes.Tdn.StructJ.par p.toBool=p := by
  cases p <;> rfl

/-- The four old/new source comparisons use the checked unsheared
SS/SR/RS/RR lemmas only after the actual new source has entered its low band. -/
theorem travel_negative_local_ne (w w' : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (hbits : w'.bits=Engine.output (.travel mode) w.bits)
    (a b : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap (fun P => P.moves turn))
    (hb : b.1 1 ≤ 8 → LowGeometry w' p.flip.toBool b.1) :
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 := by
  obtain ⟨hga,hay⟩ := travel_geometry w p mode turn hL a ha
  have hlen : w'.bits.length=w.bits.length := by
    rw [hbits,Tile.Construction.Passes.Delay.Generation.output_length]
  intro he
  have hpt : Tile.Construction.Passes.Lift.Lift1J.P3 a.1 =
      up17 (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg Tile.Construction.Passes.Lift.Lift1J.P3 he
    simpa [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Checker.TreeStock.pos,Pi.add_apply,up17]
        using hh
  have hby : b.1 1 ≤ 8 := by
    have hh := congrFun he (1:Fin 3)
    change a.1 1 = 17+b.1 1 at hh
    omega
  have hgb := hb hby
  simp only [LowGeometry,par_toBool] at hgb
  rcases hga with ⟨c,x,hx,hax⟩ | haR
  · rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
    · have hc : c.val=d.val → w'.bits[d.val] =
          Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
              w.bits[c.val] := by
        intro hcd
        simpa only [hbits,←hcd] using Tile.Construction.Travel.AdjacentConsistent.travel_output_get
            w.bits mode c.val c.isLt
      rw [hax,hbz] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne p _ _ _ _ x z hx
          hz _ _ hc hpt
    · rw [hlen] at hbR
      rw [hax] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL p _ _ c.val c.isLt x hx _ hbR
          hpt
  · rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
    · rw [hbz] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL p.flip _ _ d.val
        (by rw [←hlen]; exact d.isLt) z hz _ haR hpt
    · rw [hlen] at hbR
      exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt

/-- Full original TRAVEL to original TDN source comparison. The actual
next bit list suffices; no identification of WordVersion metadata occurs. -/
theorem travel_tdn_bits_local_ne_proof (w w' : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
        (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (hbits : w'.bits=Engine.output (.travel mode) w.bits)
    (a b : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap (fun P => P.moves turn))
    (hb : b ∈ (Tile.Construction.Arm.Passes.passPieces ⟨w',.tdn j p.flip.toBool⟩).flatMap
      (fun P => P.moves turn)) : a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 :=
  travel_negative_local_ne w w' p mode turn hL hbits a b ha
    (tdn_low_geometry w' j p.flip.toBool turn (by
      rw [hbits,Tile.Construction.Passes.Delay.Generation.output_length]; exact hL) b hb)

end Tile.Construction.Passes.Tdm.ShearBoundaryConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.ShearBoundaryConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Lift.Lift1J (Pt Ent) in
open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell) in
open Tile.Construction.Travel.AdjacentConsistent (trvCells) in
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion Engine StringMove) in
open Tile.Construction.Passes.Lift.Lift1J (Parity) in
open Tile.Construction.Chain.LiftOutBox (sx) in
open Tile.Construction.Travel.AdjacentConsistent (up17) in
theorem solution :
    ∀ (w w' : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
        (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (hbits : w'.bits=Engine.output (.travel mode) w.bits)
    (a b : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap (fun P => P.moves turn))
    (hb : b ∈ (Tile.Construction.Arm.Passes.passPieces ⟨w',.tdn j p.flip.toBool⟩).flatMap
      (fun P => P.moves turn)),
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 :=
  @Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.travel_tdn_bits_local_ne_proof
end
