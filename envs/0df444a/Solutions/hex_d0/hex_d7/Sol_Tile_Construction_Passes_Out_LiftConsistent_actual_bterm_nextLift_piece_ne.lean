-- Prove2me | solution 1 for Tile.Construction.Passes.Out.LiftConsistent.actual_bterm_nextLift_piece_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:33:10.101591+00:00
-- url     : https://prove2.me/submissions/7fa48dcd-2956-40df-90fb-e79c371ab467

import Theorems.hex_46.hex_80.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_shearedRoute_eq
import Definitions.hex_bd.hex_bf.Def_Tile_Construction_Passes_Out_LiftConsistent
import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

end Tile.Geometry.Segments



end

-- source: Tile.Geometry.SegmentCorners
section

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- A cell of a half-open segment between two points of a region lies in the region. -/
theorem axisSegment_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {a b q : Pt}
    (ha : InReg x0 x1 y0 y1 z0 z1 a) (hb : InReg x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : InReg x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Segments.axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨le_trans (le_min a1 b1) h1, le_trans h2 (max_le a2 b2),
    le_trans (le_min a3 b3) h3, le_trans h4 (max_le a4 b4),
    le_trans (le_min a5 b5) h5, le_trans h6 (max_le a6 b6)⟩

theorem polyFrom_inReg {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (a : Pt) (cs : List Pt), InReg x0 x1 y0 y1 z0 z1 a →
      (∀ c ∈ cs, InReg x0 x1 y0 y1 z0 z1 c) → ∀ q ∈ polyFrom a cs, InReg x0 x1 y0 y1 z0 z1 q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact axisSegment_inReg ha hc hq
    · exact polyFrom_inReg c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A polyline lies in every region that holds its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  cases xs with
  | nil => simp [polyline] at hq
  | cons a rest =>
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h q List.mem_cons_self
    · exact polyFrom_inReg a rest (h a List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) q hq

end Tile.Geometry.SegmentCorners



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Passes.Lift.Lft1Shear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Shear

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

/-- The stations of `b :: bs`: station `i` for `b`, then the run from the next state. -/
theorem stationRun_cons_fst (p : Parity) (s : State) (i : Nat) (b : Bool) (bs : List Bool) :
    (stationRun p s i (b :: bs)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) bs).1 := by
  simp only [stationRun]

end Tile.Construction.Passes.Lift.Lft1Shear



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

theorem readerTile_eq (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s b r =
      relabel (spellC p s b) (readerTileL b r) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerTile, readerTileL, relabel] <;>
    split_ifs <;> rfl

theorem readerPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellC p s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eq]

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

theorem relabel_tile2 (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Lift.Lft1Store.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Lift.Lft1Store.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  cases p <;>
  simp [Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Passes.Lift.Lft1Store.startTile, startTileL,
    Tile.Construction.Passes.Lift.Lft1Store.startSecondTile, startSecondTileL,
    Tile.Construction.Passes.Lift.Lft1Store.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northCornerTile, northCornerTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northRunTile, northRunTileL,
    Tile.Construction.Passes.Lift.Lft1Store.evenTerminal, evenTerminalL,
    Tile.Construction.Passes.Lift.Lft1Store.oddTerminal, oddTerminalL,
    relabel_tile2, spellC, spellW, baseL, Function.comp_def]

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem changedStoreTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile]
  split_ifs <;> rfl

theorem storeBridge_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.storeBridge p s b =
      relabelMove (spellC p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Station.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2]
  rfl

theorem nativeStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece, rawStorePiece_eq,
      nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs with h <;>
    simp [relabelMove, changedStoreTile_eq, storeBridge_eq] <;> assumption

theorem nativeReturnPath_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath, nativeReturnPathL,
      List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellC p s b) (changedReturnTileL p (written s b) i) =
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL,
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile,
      Tile.Construction.Passes.Lift.Lft1Return.returnTile]
    split_ifs <;> rfl
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Passes.Lift.Lft1Station.returnBridge, relabel_tile2]
    rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedLoTileL q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedLoTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Passes.Lift.Lft1Station.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eq (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Passes.Lift.Lft1Return.oddLoTail p s b
      else Tile.Construction.Passes.Lift.Lft1Return.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellC p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Return.oddLoTail, oddLoTailL,
      Tile.Construction.Passes.Lift.Lft1Return.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece, nativeReturnPieceL,
      List.map_append,
    nativeReturnPath_eq, loTail_eq, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eq]

/-- **Mirror of the unsheared station**: the source station
`Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b` is the local station of shape
`(p, b, written s b)` spelled in the context `(p, s, b)`. -/
theorem stationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.stationPiece, stationPieceL,
    Tile.Construction.Passes.Lift.Lft1Station.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eq, nativeStorePiece_eq, nativeReturnPiece_eq]
  congr 1
  · congr 1
    simp only [Tile.Construction.Passes.Lift.Lft1Guide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Passes.Lift.Lft1Guide.guideTile]
    split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Passes.Lift.Lft1Station.forkTile]
    split_ifs <;> rfl

end Station

section Shear

variable (base : LL → String)

theorem crossedGlue_relabel (a : MoveL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue (relabelMove (spellW base) a) up =
      spellW base (crossedGlueL a up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue, crossedGlueL, relabelMove,
      relabel]
  cases a.2 (if up then yp else ym) <;> rfl

theorem beforeBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (beforeBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, beforeBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem afterBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.afterBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (afterBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, afterBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem bridgeMoves_relabel (a b : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves (relabelMove (spellW base) a)
        (relabelMove (spellW base) b) (spellW base c) up =
      (bridgeMovesL a b c up).map (relabelMove (spellW base)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves, bridgeMovesL, List.map_map]
  congr 1
  funext k
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile, bridgeTileL, relabel]
  split_ifs <;> rfl

theorem shearGo_relabel : ∀ (L : List MoveL) (o sp : MoveL),
    Tile.Construction.Passes.Lift.Lft1Shear.shearGo (relabelMove (spellW base) o)
        (relabelMove (spellW base) sp) (L.map (relabelMove (spellW base))) =
      (shearGoL o sp L).map (relabelMove (spellW base))
  | [], _, _ => rfl
  | cur :: rest, o, sp => by
    have hup : Tile.Construction.Passes.Lift.Lft1Shear.crossesUp (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesUpL o cur := rfl
    have hdn : Tile.Construction.Passes.Lift.Lft1Shear.crossesDown (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesDownL o cur := rfl
    have hsh : Tile.Construction.Passes.Lift.Lft1Shear.shifted (relabelMove (spellW base) cur) =
        relabelMove (spellW base) (shiftedL cur) := rfl
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearGo, shearGoL, hup, hdn,
        hsh,
      crossedGlue_relabel]
    split_ifs
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [shearGo_relabel rest cur]
      simp

/-- **The shear commutes with spelling**: shearing the spelled moves is
spelling the sheared local moves (crossed glues and bridge labels included). -/
theorem shearMoves_relabel (L : List MoveL) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearMoves (L.map (relabelMove (spellW base))) =
      (shearMovesL L).map (relabelMove (spellW base)) := by
  cases L with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearMoves, shearMovesL]
    exact shearGo_relabel base rest first (shiftedL first)

end Shear

/-- **Mirror of the sheared station**: `Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece
p s b` is the sheared local station of shape `(p, b, written s b)`, spelled in
context `(p, s, b)`. -/
theorem shearedStationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b =
      (stationL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece, stationPiece_eq, stationL]
  exact shearMoves_relabel (baseL p s b) _

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF1o.slots_eq : BF1o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF1o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2o.slots_eq : BF2o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF2o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3o.slots_eq : BF3o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF3o.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

end Tile.Construction.Family.Select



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

theorem routeM_fst (m : ℕ) : (routeM m).map Prod.fst = (cellsM m).map P := by
  simp only [routeM, cellsM, headM, List.map_append, segsM_fst, List.map_map]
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

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_inBox polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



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

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellC p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellC p s b := funext (spellG_tag p s b)

/-- **The driver's stations are the source stations**: with the source
spelling, the template of `(s, b)` is `Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p
s b` translated by `v`. -/
theorem template_source (p : Parity) (v : Position 3) (s : State) (b : Bool) :
    (liftDriver (relabel spellG) p v).template s b =
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b).map
          (translateMove v) := by
  rw [shearedStationPiece_eq, ← ents_map]
  simp only [liftDriver, List.map_map]
  congr 1
  funext en
  simp [relabelMove, relabel_relabel, spellG_comp_tag]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

theorem shearGo_append (b : SMove) (B : List SMove) (hb : b.1 1 < 13) :
    ∀ (A : List SMove) (o sp : SMove), (lastOf o A).1 1 < 13 →
      shearGo o sp (A ++ b :: B) = shearGo o sp A ++ shearGo b (shifted b) B
  | [], o, sp, ho => by
    have hu : crossesUp o b = false := by
      simp only [crossesUp, decide_eq_false_iff_not, not_and, not_le]; intro; exact hb
    have hd : crossesDown o b = false := by
      simp only [crossesDown, decide_eq_false_iff_not, not_and, not_lt]
      intro h; simp only [lastOf] at ho; omega
    simp [shearGo, hu, hd]
  | a :: A, o, sp, ho => by
    have ih := shearGo_append b B hb A a
    simp only [List.cons_append, shearGo]
    split_ifs <;> simp [ih _ ho]

theorem shearMoves_append (A B : List SMove) (a : SMove) (b : SMove)
    (ha : (lastOf a A).1 1 < 13) (hb : b.1 1 < 13) :
    shearMoves ((a :: A) ++ (b :: B)) = shearMoves (a :: A) ++ shearMoves (b :: B) := by
  simp only [List.cons_append, shearMoves]
  exact shearGo_append b B hb A a (shifted a) ha

@[simp] theorem pos_apply0 (x y z : ℤ) : pos x y z 0 = x := rfl

@[simp] theorem pos_apply1 (x y z : ℤ) : pos x y z 1 = y := rfl

@[simp] theorem pos_apply2 (x y z : ℤ) : pos x y z 2 = z := rfl

theorem shearGo_tx (d : ℤ) : ∀ (A : List SMove) (o sp : SMove),
    shearGo (tx d o) (tx d sp) (A.map (tx d)) = (shearGo o sp A).map (tx d)
  | [], _, _ => rfl
  | a :: A, o, sp => by
    have hu : crossesUp (tx d o) (tx d a) = crossesUp o a := by rfl
    have hd : crossesDown (tx d o) (tx d a) = crossesDown o a := by rfl
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    have hg : ∀ up, crossedGlue (tx d o) up = crossedGlue o up := fun _ => rfl
    have hbb : ∀ m g up, beforeBridge (tx d m) g up = tx d (beforeBridge m g up) :=
      fun _ _ _ => rfl
    have hab : ∀ m g up, afterBridge (tx d m) g up = tx d (afterBridge m g up) :=
      fun _ _ _ => rfl
    have hbm : ∀ m m' g up, bridgeMoves (tx d m) (tx d m') g up =
        (bridgeMoves m m' g up).map (tx d) := by
      intro m m' g up
      simp [bridgeMoves, tx, List.map_map, Function.comp_def]
    simp only [List.map_cons, shearGo, hu, hd, hs, hg]
    split_ifs <;> simp [hbb, hab, hbm, shearGo_tx d A]

theorem shearMoves_tx (d : ℤ) (A : List SMove) :
    shearMoves (A.map (tx d)) = (shearMoves A).map (tx d) := by
  cases A with
  | nil => rfl
  | cons a A =>
    simp only [List.map_cons, shearMoves]
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    rw [hs, shearGo_tx]

theorem lastOf_append (o z : SMove) : ∀ (X : List SMove), lastOf o (X ++ [z]) = z
  | [] => rfl
  | a :: X => lastOf_append a z X

theorem lastOf_map_tx (d : ℤ) : ∀ (o : SMove) (X : List SMove),
    lastOf (tx d o) (X.map (tx d)) = tx d (lastOf o X)
  | _, [] => rfl
  | _, a :: X => lastOf_map_tx d a X

/-- A source station starts at the LU `(-1,1,1)` and ends at the fork `(31,1,0)`. -/
theorem stationPiece_ends (p : Parity) (s : State) (b : Bool) :
    ∃ a A, Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b = a :: A ∧ a.1 1 = 1 ∧
      (lastOf a A).1 1 = 1 := by
  rw [stationPiece_eq]
  refine ⟨relabelMove (spellC p s b) (pos (-1) 1 1, readerTileL b .lu),
    ((((readerPieceL b).tail ++ nativeStorePieceL p b (written s b) ++
      nativeReturnPieceL p (written s b)) ++ guidePieceL)).map (relabelMove (spellC p s b)) ++
      [relabelMove (spellC p s b) (pos 31 1 0, forkTileL)], ?_, rfl, ?_⟩
  · simp [stationPieceL, nativeStationPieceL, readerPieceL,
      Tile.Construction.Passes.Lift.Lft1Reader.readerPos, List.map_append]
  · rw [lastOf_append]
    rfl

theorem stationAt_ends (p : Parity) (s : State) (b : Bool) (i : ℕ) :
    ∃ a A, stationAt p s b i = a :: A ∧ a.1 1 = 1 ∧ (lastOf a A).1 1 = 1 := by
  obtain ⟨a, A, h, ha, hl⟩ := stationPiece_ends p s b
  refine ⟨tx (32 * (i : ℤ)) a, A.map (tx (32 * (i : ℤ))), ?_, ?_, ?_⟩
  · simp only [stationAt, h, List.map_cons]
    rfl
  · simpa [tx] using ha
  · rw [lastOf_map_tx]
    simpa [tx] using hl

theorem shearMoves_stationAt (p : Parity) (s : State) (b : Bool) (i : ℕ) :
    shearMoves (stationAt p s b i) =
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b).map
          (tx (32 * (i : ℤ))) := by
  have : stationAt p s b i =
      (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b).map (tx (32 * (i : ℤ))) := rfl
  rw [this, shearMoves_tx]
  rfl

/-- The source keyed route starts at the reset tail's first cell, `y = 2`. -/
theorem routePieceN_head (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n : ℕ) :
    ∃ r R, Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n = r :: R ∧ r.1 1 = 2 := by
  simp only [Tile.Construction.Passes.Lift.Lft1Route.routePieceN,
    Tile.Construction.Passes.Lift.Lft1Route.tailPiece,
        Tile.Construction.Passes.Lift.Lft1Route.serialPiece,
    Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints,
    Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  simp only [List.length_cons, List.finRange_succ, List.map_cons,
    List.cons_append]
  exact ⟨_, _, rfl, by simp [Tile.Construction.Passes.Lift.Lft1Route.point]⟩

theorem translate_tx (p : Parity) (v : Position 3) (k : ℕ) (d : ℤ) (m : SMove)
    (hv : v = P (d + 32 * (k : ℤ), 0, 0)) :
    translateMove ((liftDriver (relabel spellG) p v).origin k) (translateMove v m) =
      tx d m := by
  have ho : ∀ a, (liftDriver (relabel spellG) p v).origin k a = (k : ℤ) * P (-32, 0, 0) a :=
    fun a => Tile.Construction.Passes.Driver.Driver.origin_apply _ k a
  simp only [translateMove, tx, Prod.mk.injEq, and_true]
  funext a
  rw [Position.translate_apply, Position.translate_apply, ho, hv]
  fin_cases a <;> simp [P] <;> ring

/-- **The station part of the source pass is the driver's row.**  For a word
`bits` read from state `s`, with station `j` at `x + 32 (i + j)`, the shear of
the station sequence is the driver's station moves at offset
`32 (i + |bits| - 1)`. -/
theorem shear_stationRun (p : Parity) :
    ∀ (bits : List Bool) (s : State) (i : ℕ) (v : Position 3), bits ≠ [] →
      v = P (32 * ((i : ℤ) + bits.length - 1), 0, 0) →
      shearMoves (stationRun p s i bits).1 = passMoves (liftDriver (relabel spellG) p v) s bits
  | [], _, _, _, h, _ => absurd rfl h
  | [b], s, i, v, _, hv => by
    simp only [stationRun, List.append_nil, passMoves, List.length_nil]
    rw [shearMoves_stationAt]
    simp only [Tile.Construction.Passes.Driver.Driver.placed, template_source, List.map_map]
    congr 1
    funext m
    refine (translate_tx p v 0 (32 * (i : ℤ)) m ?_).symm
    rw [hv]
    congr 2
    simp
  | b :: b' :: w, s, i, v, _, hv => by
    obtain ⟨a, A, ha, -, hl⟩ := stationAt_ends p s b i
    obtain ⟨r, R, hr, hr1, -⟩ := stationAt_ends p (step s b) b' (i + 1)
    have hrest : (stationRun p (step s b) (i + 1) (b' :: w)).1 =
        r :: (R ++ (stationRun p (step (step s b) b') (i + 1 + 1) w).1) := by
      simp only [stationRun, hr, List.cons_append]
    rw [show (stationRun p s i (b :: b' :: w)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 by
        simp only [stationRun], ha, hrest,
      shearMoves_append A _ a r (by rw [hl]; norm_num) (by rw [hr1]; norm_num), ← ha, ← hrest,
      shear_stationRun p (b' :: w) (step s b) (i + 1) v (by simp)
        (by rw [hv]; congr 2; simp; ring)]
    change _ = (liftDriver (relabel spellG) p v).placed s b (b' :: w).length ++ _
    congr 1
    rw [shearMoves_stationAt]
    simp only [Tile.Construction.Passes.Driver.Driver.placed, template_source, List.map_map]
    congr 1
    funext m
    refine (translate_tx p v (b' :: w).length (32 * (i : ℤ)) m ?_).symm
    rw [hv]
    congr 2
    simp
    ring

theorem lastOf_append_cons (o c : SMove) : ∀ (A C : List SMove),
    lastOf o (A ++ c :: C) = lastOf c C
  | [], _ => rfl
  | a :: A, C => lastOf_append_cons a c A C

theorem stationRun_ends (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ), bits ≠ [] →
    ∃ a A, (stationRun p s i bits).1 = a :: A ∧ (lastOf a A).1 1 = 1
  | [], _, _, h => absurd rfl h
  | [b], s, i, _ => by
    obtain ⟨a, A, ha, -, hl⟩ := stationAt_ends p s b i
    exact ⟨a, A, by simp [stationRun, ha], hl⟩
  | b :: b' :: w, s, i, _ => by
    obtain ⟨a, A, ha, -, -⟩ := stationAt_ends p s b i
    obtain ⟨r, R, hr, hl⟩ := stationRun_ends p (b' :: w) (step s b) (i + 1) (by simp)
    refine ⟨a, A ++ r :: R, ?_, by rw [lastOf_append_cons]; exact hl⟩
    rw [show (stationRun p s i (b :: b' :: w)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 by
        simp only [stationRun], ha, hr]
    rfl

/-- **The source LIFT_1 pass is the driver's row followed by the keyed route**:
`Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p k bits` (read from `initial`, stations at
`x = 32 j`, one shear of the whole sequence) is the driver's station moves at
offset `32 (|bits| - 1)` followed by the sheared keyed route. -/
theorem shearedPass_source (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (bits : List Bool) (hb : bits ≠ []) :
    shearedPass p k bits =
      passMoves (liftDriver (relabel spellG) p (P (32 * ((bits.length : ℤ) - 1), 0, 0)))
          initial bits ++
        shearMoves (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k bits.length) := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hb
  obtain ⟨r, R, hr, hr1⟩ := routePieceN_head p k (b :: w).length
  obtain ⟨a', A', hA', hl⟩ := stationRun_ends p (b :: w) initial 0 hb
  rw [shearedPass, orderedPass, hA', hr,
    shearMoves_append A' R a' r (by rw [hl]; norm_num) (by rw [hr1]; norm_num),
    ← hA', ← hr, shear_stationRun p (b :: w) initial 0
      (P (32 * (((b :: w).length : ℤ) - 1), 0, 0)) hb (by simp)]

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

/-- **The odd station slots after the elbow are the polyline through the odd corners.** -/
theorem odd_elbow_points (b bp : Bool) :
    (elbowSlots (BF0o.data.slots b bp)).map (fun s => toPt s.1) =
      polyline (stationCorners true b bp) :=
  slotPts_polyline true b bp

theorem mem_points {l : List Slot} {cs : List Segments.Pt}
    (hl : l.map (fun s => toPt s.1) = polyline cs) {x : Slot} (hx : x ∈ l) :
    toPt x.1 ∈ polyline cs := by
  rw [← hl]
  exact List.mem_map_of_mem hx

theorem storeMatch_pos {a b c : Slot} (h : storeMatch a b c = true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 := by
  unfold storeMatch at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.1.1.2⟩

theorem elbowSlots_match {a b c : Slot} {rest : List Slot} (h : storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) =
      (a.1, saKind a.2.1, a.2.2) :: (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
        (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by
  rw [elbowSlots, if_pos h]

theorem elbowSlots_skip {a b c : Slot} {rest : List Slot} (h : ¬ storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) = a :: elbowSlots (b :: c :: rest) := by
  rw [elbowSlots, if_neg h]

/-- **Every raw slot takes its `x` from one elbowed slot and its `y`, `z` from another.**  The
first store triple `SA, SA2, SB` (`SA2 = SA - x`, `SB = SA - x + z`) becomes `SA, SA + z, SB`;
so `SA2 = (SB.x, SA.y, SA.z)`, and every other slot is kept. -/
theorem raw_coords : ∀ (l : List Slot) (x : Slot), x ∈ l →
    ∃ a ∈ elbowSlots l, ∃ c ∈ elbowSlots l, x.1 0 = c.1 0 ∧ x.1 1 = a.1 1 ∧ x.1 2 = a.1 2
  | [], x, hx => absurd hx List.not_mem_nil
  | [_], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | [_, _], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, x, hx => by
      by_cases h : storeMatch a b c = true
      · obtain ⟨hb, hc⟩ := storeMatch_pos h
        rw [elbowSlots_match h]
        have ha' : (a.1, saKind a.2.1, a.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := List.mem_cons_self
        have hc' : (c.1, sbKind b.2.1 c.2.1, c.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by simp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, ha', _, ha', rfl, rfl, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨_, ha', _, hc', ?_, ?_, ?_⟩
          · simp [hb, hc, pos]
          · simp [hb, pos]
          · simp [hb, pos]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hc', _, hc', rfl, rfl, rfl⟩
        · exact ⟨x, by simp [hx], x, by simp [hx], rfl, rfl, rfl⟩
      · rw [elbowSlots_skip h]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl, rfl⟩
        · obtain ⟨a', ha', c', hc', h0, h1, h2⟩ := raw_coords (b :: c :: rest) x hx
          exact ⟨a', List.mem_cons_of_mem _ ha', c', List.mem_cons_of_mem _ hc', h0, h1, h2⟩

/-- **Every elbowed slot has the `y` of a raw slot** (the elbow cell `SA + z` that of `SA`). -/
theorem elbow_y : ∀ (l : List Slot) (p : Slot), p ∈ elbowSlots l → ∃ q ∈ l, q.1 1 = p.1 1
  | [], p, hp => absurd hp List.not_mem_nil
  | [_], p, hp => ⟨p, hp, rfl⟩
  | [_, _], p, hp => ⟨p, hp, rfl⟩
  | a :: b :: c :: rest, p, hp => by
      by_cases h : storeMatch a b c = true
      · rw [elbowSlots_match h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨a, List.mem_cons_self, ?_⟩
          simp [Pi.add_apply, pos]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨c, by simp, rfl⟩
        · exact ⟨p, by simp [hp], rfl⟩
      · rw [elbowSlots_skip h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hy⟩ := elbow_y (b :: c :: rest) p hp
          exact ⟨q, List.mem_cons_of_mem _ hq, hy⟩

/-- The even station corners lie in `[-1, 31] × [-1, 19] × [0, 7]`. -/
theorem even_corners (b bp : Bool) :
    ∀ c ∈ stationCorners false b bp, InReg (-1) 31 (-1) 19 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- The odd station corners lie in `[-1, 31] × [-1, 20] × [0, 7]`. -/
theorem odd_corners (b bp : Bool) :
    ∀ c ∈ stationCorners true b bp, InReg (-1) 31 (-1) 20 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- **Every even slot lies in `[-1, 31] × [-1, 19] × [0, 7]`.** -/
theorem even_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 19 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 :=
  SegmentCorners.polyline_inReg (even_corners b bp) _ (mem_points (even_points b bp) hx)

/-- **Every raw odd slot lies in `[-1, 31] × [-1, 20] × [0, 7]`.** -/
theorem odd_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF0o.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  obtain ⟨a, ha, c, hc, h0, h1, h2⟩ := raw_coords _ x hx
  have hA := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) ha)
  have hC := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) hc)
  simp only [InReg, toPt] at hA hC
  omega

theorem even_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners false false bp) := by
  cases bp <;> decide +kernel

theorem odd_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners true false bp) := by
  cases bp <;> decide +kernel

/-- **An even shape reading `0` has a slot at `y = -1`.** -/
theorem even_ym1 (bp : Bool) : ∃ x ∈ BF.data.slots false bp, x.1 1 = -1 := by
  have h := even_ym1_point bp
  rw [← even_points] at h
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
  refine ⟨x, hx, ?_⟩
  have := congrArg (fun q : Segments.Pt => q.2.1) hxe
  simpa [toPt] using this

/-- **A raw odd shape reading `0` has a slot at `y = -1`.** -/
theorem odd_ym1 (bp : Bool) : ∃ x ∈ BF0o.data.slots false bp, x.1 1 = -1 := by
  have h := odd_ym1_point bp
  rw [← odd_elbow_points] at h
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := elbow_y _ p hp
  refine ⟨q, hq, ?_⟩
  have := congrArg (fun r : Segments.Pt => r.2.1) hpe
  simp only [toPt] at this
  omega

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove tx lastOf)

section Translate

open Tile.Construction.Passes.Fan.StructuralGuide (toward axisSegment polyline)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints lowerCorners)

open Tile.Construction.Passes.Lift.Lift1J (pos_apply0 pos_apply1 pos_apply2)

end Translate

section Blocks

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown)

open Tile.Construction.Passes.Lift.Lift1J (shearMoves_append shearMoves_tx lastOf_append_cons lastOf_map_tx pos_apply0 pos_apply1 pos_apply2)

theorem shear_app {X Y : List SMove} (hX : Low X) (hY : ∀ b B, Y = b :: B → b.1 1 < 13) :
    shearMoves (X ++ Y) = shearMoves X ++ shearMoves Y := by
  cases X with
  | nil => rfl
  | cons a A =>
    cases Y with
    | nil => rw [List.append_nil, show shearMoves ([] : List SMove) = [] from rfl, List.append_nil]
    | cons b B => exact shearMoves_append A B a b (hX.2 a A rfl) (hY b B rfl)

variable (p : Parity) (k : RouteKey)

end Blocks

section LocalRoute

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves)

open Tile.Construction.Passes.Lift.Lift1J (shearMoves_tx)

end LocalRoute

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

section Source

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (P3 P_P3 relabel_relabel)

theorem annotateR_mvS {L' : Type} (M : PhysicalTile 3 LR → PhysicalTile 3 L') (i : ℤ) :
    ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map (mvS M (sh32 i)) =
      (L.map (txR (32 * i))).map fun m => (m.1, M m.2)
  | _, [] => rfl
  | pr, m :: L => by
    simp only [annotateR, List.map_cons, annotateR_mvS M i _ L, List.cons.injEq, and_true]
    simp only [mvS, txR, Prod.mk.injEq, and_true]
    funext a
    fin_cases a <;> simp [P, P3, sh32, pos]

end Source

section Run

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (ents Ent liftDriver t0Tile exitTile exitCell GLab tag)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Geometry.Segments (pieceBoxes Covers ClipApart InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

variable {L' : Type} [DecidableEq L']

end Run

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Chain.LiftOutBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.LiftOutBox

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Choice

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Model.Scale (Pt)

/-- The two shape checks read only the shapes. -/
theorem slotsB_congr {D E : Data} (h : D.slots = E.slots) :
    (slotsBoxB D && slotsYm1B D) = (slotsBoxB E && slotsYm1B E) := by
  unfold slotsBoxB slotsYm1B
  rw [h]

/-- The slot box check from a bound on every slot. -/
theorem slotsBoxB_of {D : Data}
    (h : ∀ b bp : Bool, ∀ x ∈ D.slots b bp,
      -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7) :
    slotsBoxB D = true := by
  unfold slotsBoxB
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  intro b _ bp _ x hx
  exact h b bp x hx

/-- The `y = -1` check from a slot at `y = -1` in each shape reading `0`. -/
theorem slotsYm1B_of {D : Data} (h : ∀ bp : Bool, ∃ x ∈ D.slots false bp, x.1 1 = -1) :
    slotsYm1B D = true := by
  unfold slotsYm1B
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro bp _
  exact h bp

/-- The tables of sides `1`, `2`, `3` have the shapes of the side-`0` table of their parity
(`Tile.Construction.Family.SelectStock`), so the check is made on `BF` and `BF0o` only, whose slot
positions are read off the station corners (`Tile.Construction.Select.SlotGeometry`). -/
theorem bfData_slots : bfData.all (fun D => slotsBoxB D && slotsYm1B D) = true := by
  have he :
      (slotsBoxB Tile.Construction.Select.Select.BF.data &&
          slotsYm1B Tile.Construction.Select.Select.BF.data) = true := by
    rw [Bool.and_eq_true]
    refine ⟨slotsBoxB_of fun b bp x hx => ?_, slotsYm1B_of
        Tile.Construction.Select.SlotGeometry.even_ym1⟩
    have := Tile.Construction.Select.SlotGeometry.even_slot_box b bp x hx
    omega
  have ho :
      (slotsBoxB Tile.Construction.Select.Select.BF0o.data &&
          slotsYm1B Tile.Construction.Select.Select.BF0o.data) = true := by
    rw [Bool.and_eq_true]
    exact ⟨slotsBoxB_of Tile.Construction.Select.SlotGeometry.odd_slot_box,
      slotsYm1B_of Tile.Construction.Select.SlotGeometry.odd_ym1⟩
  rw [List.all_eq_true]
  intro D hD
  simp only [bfData, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he
  · exact ho
  · exact (slotsB_congr BF1e.slots_eq).trans he
  · exact (slotsB_congr BF1o.slots_eq).trans ho
  · exact (slotsB_congr BF2e.slots_eq).trans he
  · exact (slotsB_congr BF2o.slots_eq).trans ho
  · exact (slotsB_congr BF3e.slots_eq).trans he
  · exact (slotsB_congr BF3o.slots_eq).trans ho

theorem slotsBox_mem {D : Data} (hD : slotsBoxB D = true) (b bp : Bool) {x : Slot}
    (hx : x ∈ D.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  simp only [slotsBoxB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hD
  cases b <;> cases bp
  · exact (by have := hD.1.1 x hx; tauto)
  · exact (by have := hD.1.2 x hx; tauto)
  · exact (by have := hD.2.1 x hx; tauto)
  · exact (by have := hD.2.2 x hx; tauto)

end Tile.Construction.Chain.LiftOutBox



end

-- source: Tile.Construction.Passes.Lift.PaintLiftStation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedStationPiece stationAt stationRun finalRouteKey)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellC tag relabel relabelMove ents ents_map stationL exitCell exitTile t0Tile routeG shearedStationPiece_eq spellG_comp_tag relabel_relabel readerTileL readerTile_eq tx lastOf stationAt_ends shearMoves_stationAt parentC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (Low shear_app)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

theorem stationAt_low (p : Parity) (s : State) (b : Bool) (i : ℕ) : Low (stationAt p s b i) := by
  obtain ⟨a, A, h, ha, hl⟩ := stationAt_ends p s b i
  refine ⟨fun b' B hb => ?_, fun a' A' ha' => ?_⟩
  · rw [h] at hb
    cases hb
    omega
  · rw [h] at ha'
    cases ha'
    omega

/-- **The shear of the source station run is the station list.** -/
theorem shear_stationRun (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ),
    shearMoves (stationRun p s i bits).1 = stationsAt p s i bits
  | [], _, _ => rfl
  | [b], s, i => by
      simp only [stationRun, List.append_nil, stationsAt]
      rw [shearMoves_stationAt]
  | b :: b' :: w, s, i => by
      have hrest : (stationRun p s i (b :: b' :: w)).1 =
          stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 :=
        Tile.Construction.Passes.Lift.Lft1Shear.stationRun_cons_fst p s i b (b' :: w)
      rw [hrest, shear_app (stationAt_low p s b i), shearMoves_stationAt,
        shear_stationRun p (b' :: w) (step s b) (i + 1)]
      · rfl
      · intro c C hc
        obtain ⟨a, A, h, ha, -⟩ := stationAt_ends p (step s b) b' (i + 1)
        have hr : (stationRun p (step s b) (i + 1) (b' :: w)).1 =
            stationAt p (step s b) b' (i + 1) ++
              (stationRun p (step (step s b) b') (i + 1 + 1) w).1 :=
          Tile.Construction.Passes.Lift.Lft1Shear.stationRun_cons_fst p (step s b) (i + 1) b' w
        rw [hr, h] at hc
        cases hc
        omega

end

end Tile.Construction.Passes.Lift.PaintLiftStation



end

-- source: Tile.Construction.Passes.Lift.PaintLiftRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart nextLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove relabel_relabel tx t0Tile spellG)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR MoveR spellWR baseR spellR spellGR tagR routeSys luTileR luE eT eLo eW eH headE allE routeM mvS sh32 segG headM annotateR_mvS routeR txR TR LoR WR HR BR)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- A zero `x`-shift is the identity on local moves. -/
theorem txR_zero (m : MoveR) : txR (32 * (0 : ℤ)) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [txR, mul_zero, add_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The spelled local route is the spelled sheared blocks, then the LU stand-in. -/
theorem routeM_relabel (g : LR → String) (n : ℕ) :
    routeM (relabel g) n =
      (routeR n).map (relabelMove g) ++ [(P (-1, 18, 8), relabel g luTileR)] := by
  have hrm : ∀ (L : List MoveR), (L.map fun m => (m.1, relabel g m.2)) = L.map (relabelMove g) :=
    fun L => rfl
  have hT : eT.map (mvS (relabel g) (sh32 ((n : ℤ) - 1))) =
      (TR.map (txR (32 * (n : ℤ) - 32))).map (relabelMove g) := by
    rw [show (32 * (n : ℤ) - 32) = 32 * ((n : ℤ) - 1) by ring,
      show eT = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (31, 1, 0) TR from rfl,
          annotateR_mvS, hrm]
  have hS : segG eLo eW (relabel g) n n =
      ((List.range n).reverse.flatMap fun i =>
        (LoR (decide (i + 1 = n)) ++ WR).map (txR (32 * (i : ℤ)))).map (relabelMove g) := by
    rw [List.map_flatMap]
    simp only [segG]
    congr 1
    funext i
    rw [List.map_append, List.map_append,
      show eLo (decide (i + 1 = n)) = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (31, 8, 5)
          (LoR (decide (i + 1 = n)))
        from rfl,
      show eW = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (30, 8, 5) WR from rfl,
          annotateR_mvS, annotateR_mvS,
      hrm, hrm, List.map_append]
  have hH : headM (relabel g) =
      HR.map (relabelMove g) ++ [(P (-1, 18, 8), relabel g luTileR)] := by
    simp only [headM, List.map_append, List.map_cons, List.map_nil]
    rw [show eH = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (-1, 8, 5) HR from rfl,
        annotateR_mvS, hrm,
      List.map_congr_left (fun m _ => txR_zero m), List.map_id']
    rfl
  rw [routeM, hT, hS, hH, routeR, List.map_append, List.map_append]
  simp only [List.append_assoc]

end

end Tile.Construction.Passes.Lift.PaintLiftRoute



end

-- source: Tile.Construction.Passes.Lift.PaintLiftPass
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftPass

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag readerTileL liftDriver shearedPass_source)

open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.Construction.Passes.Lift.PaintLiftRoute

noncomputable section

/-- **The source LIFT_1 pass is the station list, then the sheared route.** -/
theorem lift1_pass_eq (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ []) :
    shearedPass p k bits =
      stationsAt p initial 0 bits ++ shearMoves (routePieceN p k bits.length) := by
  rw [shearedPass_source p k bits hb, ← shear_stationRun p bits initial 0]
  congr 2
  refine (Tile.Construction.Passes.Lift.Lift1J.shear_stationRun p bits initial 0 _ hb ?_).symm
  simp

end

end Tile.Construction.Passes.Lift.PaintLiftPass



end

-- source: Tile.Construction.Passes.Lift.PaintLiftGeom
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftGeom

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearedPass)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL shearedStationPiece_eq tx relabelMove ents_map)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR)

open Tile.Construction.Chain.LiftOutBox (stations route sx liftSt liftPre liftSegE liftSegW liftHead liftPass)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftPass (lift1_pass_eq)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt)

noncomputable section

/-- **The sheared local station sits on the generated station template.** -/
theorem station_cells (p : Parity) (b w : Bool) :
    (stationL p b w).map cellOf = liftSt (tabOdd p) b w := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem cellOf_tx (d : ℤ) (m : SMove) : cellOf (tx d m) = sx d (cellOf m) := rfl

/-- The sheared source station of context `(p, s, b)` sits on the template of
shape `(p, b, written s b)`. -/
theorem shearedStation_cells (p : Parity) (s : State) (b : Bool) :
    (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b).map cellOf =
        liftSt (tabOdd p) b (written s b) := by
  rw [shearedStationPiece_eq, List.map_map, ← station_cells]
  rfl

end

end Tile.Construction.Passes.Lift.PaintLiftGeom



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Select.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Select.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube (receiverC_eq receiverM_eq receiverHeight_eq context_centre translate_centre_eq_at)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every slot of an even CBP row lies in `[-1,31]×[-1,20]×[0,7]`. -/
theorem even_slot_box (side : Fin 4) (odd : Bool) (hodd : odd = false) (b bp : Bool)
    {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  subst hodd
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false ∈
      Tile.Construction.Chain.LiftOutBox.bfData := by
    show Tile.Construction.Family.Select.evenData side ∈ _
    fin_cases side <;> simp [Tile.Construction.Family.Select.evenData,
        Tile.Construction.Chain.LiftOutBox.bfData]
  have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
  simp only [Bool.and_eq_true] at hB
  exact Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hx

end Tile.Construction.Select.Cube



end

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

theorem mem_elbowSlots : ∀ (l : List Tile.Construction.Select.Select.Slot)
    (x : Tile.Construction.Select.Select.Slot),
    x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots l → ∃ y ∈ l, x.1 = y.1 ∨ x.1 = y.1 +
        Tile.Construction.Select.Select.pos 0 0 1
  | a :: b :: c :: rest, x, hx => by
    unfold Tile.Construction.Passes.Cbp.Elbow.elbowSlots at hx
    split_ifs at hx with h
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact ⟨a, by simp, Or.inl rfl⟩
      · exact ⟨a, by simp, Or.inr rfl⟩
      · exact ⟨c, by simp, Or.inl rfl⟩
      · exact ⟨x, by simp [hx], Or.inl rfl⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x, by simp, Or.inl rfl⟩
      · obtain ⟨y, hy, he⟩ := mem_elbowSlots (b :: c :: rest) x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
  | [], x, hx => ⟨x, hx, Or.inl rfl⟩
  | [_], x, hx => ⟨x, hx, Or.inl rfl⟩
  | [_, _], x, hx => ⟨x, hx, Or.inl rfl⟩

/-- Every slot of an installed CBP row (either parity) lies in `[-1,31]×[-1,20]×[0,8]`. -/
theorem cbp_slot_box (side : Fin 4) (odd b bp : Bool) {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 8 := by
  cases odd
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := Tile.Construction.Select.Cube.even_slot_box side false rfl b
      bp hx
    exact ⟨h0, h1, h2, h3, h4, by omega⟩
  · have hx' : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots b bp) := hx
    obtain ⟨y, hy, he⟩ := mem_elbowSlots _ x hx'
    have hD : Tile.Construction.Family.Select.oddData side ∈
        Tile.Construction.Chain.LiftOutBox.bfData := by
      fin_cases side <;> simp [Tile.Construction.Family.Select.oddData,
          Tile.Construction.Chain.LiftOutBox.bfData]
    have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
    simp only [Bool.and_eq_true] at hB
    obtain ⟨y0, y1, y2, y3, y4, y5⟩ := Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hy
    rcases he with he | he
    · rw [he]; exact ⟨y0, y1, y2, y3, y4, by omega⟩
    · rw [he]
      simp only [Pi.add_apply, Tile.Construction.Select.Select.pos, Matrix.cons_val_zero,
          Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      omega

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

-- source: Tile.Construction.Passes.Lift.CopyConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent ents P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx stations liftSt liftPass)

open Tile.Construction.Passes.Lift.PaintLiftGeom (tabOdd cellOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

noncomputable section

theorem P3_P (c : Pt) : P3 (P c) = c := rfl

/-- The emitted source route has exactly the reference cells with its
terminal next-pass LU stand-in removed. -/
theorem route_cells_with_lu (n : Nat) :
    (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map cellOf ++ [(-1,18,8)] =
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR n := by
  have h := congrArg (List.map P3)
    (Tile.Construction.Passes.Lift.Lift1RouteJ.routeM_fst
        (Tile.Construction.Passes.Lift.Lift1J.relabel (fun _ => "")) n)
  rw [Tile.Construction.Passes.Lift.PaintLiftRoute.routeM_relabel] at h
  change (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map (fun m => P3 m.1) ++ [(-1,18,8)] =
      _
  simp only [List.map_append,List.map_map,List.map_singleton,Function.comp_def,
    Tile.Construction.Passes.Lift.Lift1J.relabelMove,P3_P] at h
  change (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map (fun m => P3 m.1) ++ [(-1,18,8)] =
    (Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR n).map id at h
  rw [List.map_id] at h
  exact h

end

end Tile.Construction.Passes.Lift.CopyConsistent



end

-- source: Tile.Construction.Passes.Out.LiftConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

theorem liftCorners_eq (odd b w : Bool) :
    liftCorners odd b w = Tile.Construction.Chain.ShearRule.stationTurnsD 7 odd b w := by
  cases odd <;> cases b <;> cases w <;>
    simp [liftCorners, Tile.Construction.Chain.ShearRule.stationTurnsD,
        Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.storeX,
      Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.startY,
          Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.storeY,
      Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.guideTail]

/-- The LIFT sites are the polyline through the LIFT station corners. -/
theorem liftSites_corners (odd b wb : Bool) :
    liftSites odd b wb = Tile.Geometry.Segments.polyline (liftCorners (!odd) b wb) := by
  unfold liftSites Tile.Construction.Chain.LiftOutBox.liftSt
  rw [liftCorners_eq]

/-- The already checked CBP slot box, applied to exactly this projection. -/
theorem outSites_box (side : Fin 4) (odd b bp : Bool)
    (u : Tile.Construction.Passes.Lift.Lift1J.Pt) (hu : u ∈ outSites side odd b bp) :
    -1 ≤ u.1 ∧ u.1 ≤ 31 ∧ u.2.1 ≤ 20 := by
  obtain ⟨sl, hsl, rfl⟩ : ∃ sl ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side
      odd).slots b bp,
      (sl.1 0, sl.1 1, sl.1 2) = u := by
    simpa only [outSites, List.mem_map] using hu
  obtain ⟨hx0,hx1,hy0,hy1,hz0,hz1⟩ :=
    Tile.Construction.Dispatch.Cube.cbp_slot_box side odd b bp hsl
  exact ⟨hx0,hx1,hy1⟩

/-- The eight LIFT templates have these axis bounds
(`Tile.Construction.Chain.LiftOutBox.liftSt_box`, read off the corners). -/
theorem liftSites_box (odd b wb : Bool)
    (v : Tile.Construction.Passes.Lift.Lift1J.Pt) (hv : v ∈ liftSites odd b wb) :
    -1 ≤ v.1 ∧ v.1 ≤ 31 ∧ -1 ≤ v.2.1 := by
  obtain ⟨h1, h2, h3, -, -, -⟩ :=
    Tile.Construction.Chain.LiftOutBox.of_all (Tile.Construction.Chain.LiftOutBox.liftSt_box (!odd)
        b wb) hv
  exact ⟨h1, h2, h3⟩

/-- Keep the actual column index and read bit when locating a source
station cell. The generic mem_stations helper forgets this synchronization. -/
theorem stationsAt_member_shape (p : Tile.Construction.Passes.Delay.Control.Parity) :
    ∀ (bits : List Bool) (st : Tile.Construction.Passes.Lift.Lft1Control.State) (i : Nat)
      (m : Tile.Construction.Passes.Out.OutgoingSource.StringMove),
      m ∈ Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt p st i bits →
      ∃ (d : Fin bits.length) (wb : Bool) (v : Tile.Construction.Passes.Lift.Lift1J.Pt),
        v ∈ Tile.Construction.Chain.LiftOutBox.liftSt
            (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) (bits[d.val]'d.isLt) wb ∧
        Tile.Construction.Passes.Lift.Lift1J.P3 m.1 = Tile.Construction.Chain.LiftOutBox.sx
            (32*((i+d.val:Nat):Int)) v := by
  intro bits
  induction bits with
  | nil => intro st i m hm; simp [Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt] at hm
  | cons b bits ih =>
    intro st i m hm
    rw [Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt,List.mem_append] at hm
    rcases hm with hh | ht
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
      refine ⟨⟨0,by simp⟩,Tile.Construction.Passes.Lift.Lft1Control.written st b,
          Tile.Construction.Passes.Lift.Lift1J.P3 q.1,?_,?_⟩
      · change Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf q ∈
          Tile.Construction.Chain.LiftOutBox.liftSt
              (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) b
              (Tile.Construction.Passes.Lift.Lft1Control.written st b)
        rw [← Tile.Construction.Passes.Lift.PaintLiftGeom.shearedStation_cells p st b]
        exact List.mem_map_of_mem hq
      · change Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf
          (Tile.Construction.Passes.Lift.Lift1J.tx (32*(i:Int)) q) = _
        rw [Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf_tx]
        rfl
    · obtain ⟨d,wb,v,hv,he⟩ := ih (Tile.Construction.Passes.Lift.Lft1Control.step st b) (i+1) m ht
      refine ⟨⟨d.val+1,by simp only [List.length_cons]; omega⟩,wb,v,?_,?_⟩
      · simpa only [List.getElem_cons_succ] using hv
      · have hi : (i+1)+d.val = i+(d.val+1) := by omega
        simpa only [hi] using he

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Chain.LiftOutBox

theorem place_inj (f : NativeFrame) :
    Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective
    (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

theorem nextWord_length (w : WordVersion) (side : Fin 4)
    (odd : Bool) (ex : OutExit w side odd) :
    (nextWord w side odd ex).bits.length = w.bits.length := by
  have hl := Tile.Construction.Select.Tail.output_length (Tile.Construction.Arm.Passes.toCbp ex)
  simpa [nextWord,WordVersion.write,SourcePiece.output,
    Tile.Construction.Arm.Passes.toCbp,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.output]
    using hl

end Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

theorem lift_piece_parts (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key)
    (f : NativeFrame) (hw : w.bits ≠ []) :
    (SourcePiece.lift1 w p key live).moves f.turn =
      emittedLiftStations w p f ++ LiftRoute.emittedLiftRoute w p key f := by
  simp only [SourcePiece.moves,emittedLiftStations,LiftRoute.emittedLiftRoute,
    Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_eq p key w.bits hw,List.map_append]

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headC cellsM mem_segsC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

open Tile.Checker.TreeStock (pos)

/-- BTERM tail has no possible cell at shifted-LIFT height. -/
theorem out_tail_y :
    ∀ q ∈ tailC, q.2.1 ≤ 8 := by decide

theorem out_first_y :
    ∀ q ∈ segC .first, q.2.1 ≤ 18 := by decide

theorem out_middle_yx :
    ∀ q ∈ segC .middle, q.2.1 ≤ 19 ∧ q.1 ≤ 1 := by
  decide

/-- The exact y25 tip of the 51-role BTERM head, not a y-box assumption.
headC also contains the reference LU, which is below y25. -/
theorem out_head_top :
    ∀ q ∈ headC,
      q.2.1 ≤ 25 ∧
        (q.2.1 = 25 → q.2.2 ≤ 4 ∧ q.1 ≤ 2) := by
  decide

theorem lift_tail_bottom :
    ∀ q ∈ cT,
      31 ≤ q.1 ∧ 2 ≤ q.2.1 ∧ q.2.1 ≤ 8 := by
  decide

/-- Only the low-y end with x≤1 is needed. The fixed lower-reset's
x=31,y=8,z=4 is allowed: it does NOT satisfy this boundary x condition. -/
theorem lift_segment_bottom :
    ∀ first : Bool, ∀ q ∈ cS first,
      -1 ≤ q.1 ∧ 8 ≤ q.2.1 ∧
        (q.2.1 = 8 → q.1 ≤ 1 → 5 ≤ q.2.2) := by
  intro first
  cases first <;> decide

theorem lift_head_bottom :
    ∀ q ∈ cH,
      8 ≤ q.2.1 ∧ (q.2.1 = 8 → 5 ≤ q.2.2) := by
  decide

/-- A symbolic arbitrary-length upper boundary for all OUT reference
return sites. Its reference LU is harmless (y=18). -/
theorem out_arbitrary_bound (m : Nat) :
    ∀ q ∈ cellsM m,
      q.2.1 ≤ 25 ∧
      (q.2.1 = 25 → q.2.2 ≤ 4 ∧ q.1 ≤ 1) ∧
      (19 ≤ q.2.1 → q.1 ≤ 32*(m : Int)+1) := by
  intro q hq
  simp only [cellsM, List.mem_append] at hq
  rcases hq with ht | hs
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have hy := out_tail_y u hu
    rcases u with ⟨x,y,z⟩
    simp [sh] at *
    omega
  rcases hs with hs | hs
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    have hy := out_first_y u hu
    rcases u with ⟨x,y,z⟩
    simp [sh] at *
    omega
  rcases hs with hm | hh
  · obtain ⟨k,hk0,hkm,u,hu,rfl⟩ := mem_segsC hm
    obtain ⟨hy,hx⟩ := out_middle_yx u hu
    rcases u with ⟨x,y,z⟩
    simp [sh] at *
    omega
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hh
    obtain ⟨hy,hhi⟩ := out_head_top u hu
    have hx := Tile.Construction.Passes.Out.BtermLiftJ.head_geom.2.1 u hu
    rcases u with ⟨x,y,z⟩
    simp [sh] at *
    constructor
    · omega
    constructor
    · intro h25
      have hlast := hhi (by omega)
      constructor <;> omega
    · intro h19
      omega

/-- Arbitrary-length position disjointness of BOTH ORIGINAL source
reference geometries (a slightly stronger over-approximation than the
emitted-only claim). The repeated index i is symbolic. -/
theorem bterm_lift_reference_disjoint (m : Nat) :
    ∀ q ∈ cellsM m, ∀ r ∈ cellsR (m+1),
      q ≠ (r.1, r.2.1+17, r.2.2) := by
  intro q hq r hr heq
  obtain ⟨hyq,hq25,hq19⟩ := out_arbitrary_bound m q hq
  simp only [cellsR, List.mem_append] at hr
  rcases hr with ht | hr
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hx,hy,hY⟩ := lift_tail_bottom u hu
    have qY : 19 ≤ q.2.1 := by
      have he := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.2.1) heq
      simp [sh32] at he
      omega
    have hqX := hq19 qY
    have heX := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.1) heq
    rcases u with ⟨x,y,z⟩
    simp [sh32] at *
    omega
  rcases hr with hs | hh
  · obtain ⟨i,hi,hs⟩ := List.mem_flatMap.mp hs
    have him : i < m+1 :=
      List.mem_range.mp (List.mem_reverse.mp hi)
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hx,hy,hz⟩ :=
      lift_segment_bottom (decide (i+1=m+1)) u hu
    have hY := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.2.1) heq
    have hX := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.1) heq
    have hZ := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.2.2) heq
    have h25 : q.2.1 = 25 := by
      simp [sh32] at hY
      omega
    obtain ⟨hqZ,hqX⟩ := hq25 h25
    have hi0 : i=0 := by
      rcases u with ⟨x,y,z⟩
      simp [sh32] at *
      omega
    have hUX : u.1 ≤ 1 := by
      subst i
      simp [sh32] at hX
      omega
    have hUY : u.2.1 = 8 := by
      simp [sh32] at hY
      omega
    have hUZ := hz hUY hUX
    simp [sh32] at hZ
    omega
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hh
    obtain ⟨hy,hz⟩ := lift_head_bottom u hu
    have hY := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.2.1) heq
    have hZ := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.2.2) heq
    have h25 : q.2.1 = 25 := by
      simp [sh32] at hY
      omega
    have hqZ := (hq25 h25).1
    have hUY : u.2.1 = 8 := by
      simp [sh32] at hY
      omega
    have hUZ := hz hUY
    simp [sh32] at hZ
    omega

/-- The actual BTERM emitted tile (Port source) is contained in the
checked reference geometric route. routeM_eq is used ONLY to inject the
emitted body into the reference; the LU is not put in bodyM. -/
theorem emitted_bterm_mem_cells (m : Nat)
    (a : Tile.Checker.FiniteSingletonTrace.PhysicalMove 3
        Tile.Construction.Family.SelectKeyedRoute.Port)
    (ha : a ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM m) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ cellsM m := by
  have hf : a ∈ Tile.Construction.Passes.Out.BtermLiftJ.routeM m := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
    exact List.mem_append_left _ ha
  have hx : a.1 ∈ (Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst :=
    List.mem_map_of_mem hf
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hx
  obtain ⟨u,hu,hpos⟩ := List.mem_map.mp hx
  have hP : Tile.Construction.Passes.Lift.Lift1J.P3 a.1 = u := by
    rw [← hpos]
    rfl
  rwa [hP]

/-- The actual sheared return is routeR, with no emitted LIFT₂ LU. The
checked source-subset theorem appends that LU to the *reference cellsR*
only; membership of every actual routeR tile is then immediate. -/
theorem emitted_lift_mem_cells (n : Nat) (a : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (ha : a ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ cellsR n := by
  have hm : Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
      (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map
          Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf := by
    exact List.mem_map_of_mem ha
  have hc := Tile.Construction.Passes.Lift.CopyConsistent.route_cells_with_lu n
  rw [← hc]
  exact List.mem_append_left _ hm

/-- Full source spelled LIFT tile's membership: shearedRoute_eq
retains the original parity and final key and exactly the unchanged
symbolic tile. This only projects its position. -/
theorem actual_lift_return_mem_cells
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (key :
        Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n : Nat) (hn : 1 ≤ n)
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (ha : a ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key n)) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ cellsR n := by
  rw [Tile.Construction.Passes.Lift.Lift1RouteJ.shearedRoute_eq p key n hn] at ha
  obtain ⟨u,hu,he⟩ := List.mem_map.mp ha
  have hpos : Tile.Construction.Passes.Lift.Lift1J.P3 a.1 =
      Tile.Construction.Passes.Lift.Lift1J.P3 u.1 := by
    rw [←he]
    rfl
  rw [hpos]
  exact emitted_lift_mem_cells n u hu

/-- Source positions only, but both original full tiles remain the
exact inputs. The original frame shift is +17 in y with unchanged turn.
This consumes no independently chosen wrong word, parity or key. -/
theorem original_bterm_lift_return_disjoint
    (m : Nat) (frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (out : Tile.Checker.FiniteSingletonTrace.PhysicalMove 3
        Tile.Construction.Family.SelectKeyedRoute.Port)
    (hout : out ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (key :
        Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (lift : Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (hlift : lift ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key (m+1))) :
    frame.place out.1 ≠
      (frame.shift (pos 0 17 0)).place lift.1 := by
  intro hglobal
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place] at hglobal
  have hlocal : out.1 = pos 0 17 0 + lift.1 :=
    (LiftRoute.place_inj frame) hglobal
  have hPt := congrArg Tile.Construction.Passes.Lift.Lift1J.P3 hlocal
  have hm := emitted_bterm_mem_cells m out hout
  have hl := actual_lift_return_mem_cells p key (m+1) (by omega)
    lift hlift
  have hcoords :
      Tile.Construction.Passes.Lift.Lift1J.P3 out.1 =
        ((Tile.Construction.Passes.Lift.Lift1J.P3 lift.1).1,
         (Tile.Construction.Passes.Lift.Lift1J.P3 lift.1).2.1+17,
         (Tile.Construction.Passes.Lift.Lift1J.P3 lift.1).2.2) := by
    simpa [Tile.Construction.Passes.Lift.Lift1J.P3,pos,Pi.add_apply,add_comm] using hPt
  exact (bterm_lift_reference_disjoint m _ hm _ hl) hcoords

end Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermStations

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.Construction.Passes.Out.BtermLiftJ

theorem leaf_corners (cs : List Pt) (delta : Nat) (odd b bp : Bool) :
    leaf cs delta odd b bp = leafC cs delta odd b bp := by
  unfold leaf leafC lowLift
  rw [liftSites_corners]

theorem first_corners (odd b bp : Bool) :
    leafC (segC .first) 1 odd b bp = true ∧
    leafC (segC .first) 2 odd b bp = true := by
  cases odd <;> cases b <;> cases bp <;> decide

theorem middle_corners (odd b bp : Bool) :
    leafC (segC .middle) 0 odd b bp = true ∧
    leafC (segC .middle) 1 odd b bp = true ∧
    leafC (segC .middle) 2 odd b bp = true := by
  cases odd <;> cases b <;> cases bp <;> decide

theorem head_corners (odd b bp : Bool) :
    leafC (headPiece.map Prod.fst) 0 odd b bp = true := by
  cases odd <;> cases b <;> cases bp <;> decide

theorem first_check (odd b bp : Bool) :
    leaf (segC .first) 1 odd b bp = true ∧
    leaf (segC .first) 2 odd b bp = true := by
  rw [leaf_corners, leaf_corners]
  exact first_corners odd b bp

theorem middle_check (odd b bp : Bool) :
    leaf (segC .middle) 0 odd b bp = true ∧
    leaf (segC .middle) 1 odd b bp = true ∧
    leaf (segC .middle) 2 odd b bp = true := by
  rw [leaf_corners, leaf_corners, leaf_corners]
  exact middle_corners odd b bp

theorem head_check (odd b bp : Bool) :
    leaf (headPiece.map Prod.fst) 0 odd b bp = true := by
  rw [leaf_corners]
  exact head_corners odd b bp

theorem leaf_ne (cs : List Pt) (delta : Nat) (odd b bp : Bool)
    (h : leaf cs delta odd b bp = true)
    (c e : Pt) (hc : c ∈ cs) (he : e ∈ liftSites odd b bp)
    (hyc : 16 ≤ c.2.1) (hye : e.2.1 ≤ 8) :
    c + sh delta ≠ nextY e := by
  have hc' : c ∈ highCells cs := by simp [highCells,hc,hyc]
  have he' : e ∈ lowLift odd b bp := by simp [lowLift,he,hye]
  exact of_decide_eq_true ((List.all_eq_true.mp
    ((List.all_eq_true.mp h) c hc')) e he')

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

/-- Cancelling the common column offset preserves the original local shift. -/
theorem cancel_column (c e : Pt) (k d delta : Nat)
    (hk : k = d + delta)
    (h : c + sh k = (32*(d:Int)+e.1,e.2.1+17,e.2.2)) :
    c + sh delta = nextY e := by
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun q : Pt => q.2.1) h
  have hz := congrArg (fun q : Pt => q.2.2) h
  have hk' : (k:Int) = (d:Int)+(delta:Int) := by exact_mod_cast hk
  simp only [sh,Prod.fst_add,Prod.snd_add] at hx hy hz ⊢
  apply Prod.ext
  · change c.1 + (32*(delta:Int)-1) = e.1
    omega
  · apply Prod.ext
    · change c.2.1 + 0 = e.2.1+17
      omega
    · change c.2.2 + 0 = e.2.2
      omega

theorem segment_ne (ph : Tile.Construction.Family.SelectKeyedRoute.Phase) (k d : Nat)
    (hf : ph = .first → d < k) (odd b bp : Bool)
    (c e : Pt) (hc : c ∈ segC ph) (he : e ∈ liftSites odd b bp) :
    c + sh k ≠ (32*(d:Int)+e.1,e.2.1+17,e.2.2) := by
  intro h
  obtain ⟨hcLo,hcHi,-,-⟩ := (seg_geom ph).2.1 c hc
  obtain ⟨heLo,heHi,heY⟩ := liftSites_box odd b bp e he
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun q : Pt => q.2.1) h
  simp only [sh,Prod.fst_add,Prod.snd_add] at hx hy
  have hyMax : c.2.1 ≤ 25 := by
    cases ph with
    | first => have hy0 := BtermRoute.out_first_y c hc; omega
    | middle => have hy0 := (BtermRoute.out_middle_yx c hc).1; omega
  have hhigh : 16 ≤ c.2.1 := by omega
  have hlow : e.2.1 ≤ 8 := by omega
  have hkd : k = d ∨ k = d+1 ∨ k = d+2 := by omega
  cases ph with
  | first =>
    have hd := hf rfl
    rcases hkd with hk | hk | hk
    · omega
    · exact (leaf_ne _ 1 odd b bp (first_check odd b bp).1 c e hc he hhigh hlow)
        (cancel_column c e k d 1 hk h)
    · exact (leaf_ne _ 2 odd b bp (first_check odd b bp).2 c e hc he hhigh hlow)
        (cancel_column c e k d 2 hk h)
  | middle =>
    rcases hkd with hk | hk | hk
    · exact (leaf_ne _ 0 odd b bp (middle_check odd b bp).1 c e hc he hhigh hlow)
        (cancel_column c e k d 0 (by omega) h)
    · exact (leaf_ne _ 1 odd b bp (middle_check odd b bp).2.1 c e hc he hhigh hlow)
        (cancel_column c e k d 1 hk h)
    · exact (leaf_ne _ 2 odd b bp (middle_check odd b bp).2.2 c e hc he hhigh hlow)
        (cancel_column c e k d 2 hk h)

/-- Every emitted BTERM body cell avoids all genuine next station columns.
The strict station bound excludes the nonexistent first-segment delta zero. -/
theorem body_station_disjoint (L : Nat) (d : Fin L) (odd b bp : Bool)
    (q e : Pt) (hq : q ∈ bodyCells (L-1)) (he : e ∈ liftSites odd b bp) :
    q ≠ (32*(d.val:Int)+e.1,e.2.1+17,e.2.2) := by
  have hL : 0 < L := by have := d.isLt; omega
  have hlen : L-1+1 = L := by omega
  obtain ⟨heLo,heHi,heY⟩ := liftSites_box odd b bp e he
  simp only [bodyCells,hlen,List.mem_append,List.mem_map] at hq
  rcases hq with ⟨c,hc,rfl⟩ | ⟨c,hc,rfl⟩ | hq | ⟨c,hc,rfl⟩
  · intro h
    have hy := congrArg (fun r : Pt => r.2.1) h
    have hcY := BtermRoute.out_tail_y c hc
    simp only [sh,Prod.fst_add,Prod.snd_add] at hy
    omega
  · exact segment_ne .first L d.val (by intro _; exact d.isLt) odd b bp c e hc he
  · obtain ⟨k,hkLo,hkHi,c,hc,rfl⟩ := mem_segsC hq
    exact segment_ne .middle k d.val (by intro h; cases h) odd b bp c e hc he
  · have hcActual : c ∈ headPiece.map Prod.fst := List.mem_map.mpr hc
    intro h
    have hcHead : c ∈ headC := by
      simp only [headC,List.map_append,List.mem_append]
      exact Or.inl hcActual
    have hcX := (head_geom.2.1 c hcHead).2.1
    have hcY := (BtermRoute.out_head_top c hcHead).1
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun r : Pt => r.2.1) h
    simp only [sh,Prod.fst_add,Prod.snd_add] at hx hy
    have hd : d.val = 0 := by omega
    have hhigh : 16 ≤ c.2.1 := by omega
    have hlow : e.2.1 ≤ 8 := by omega
    exact (leaf_ne _ 0 odd b bp (head_check odd b bp) c e hcActual he hhigh hlow)
      (cancel_column c e 0 d.val 0 (by omega) h)

end Tile.Construction.Passes.Out.LiftConsistent.BtermStations

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

/-- The exact BTERM source tiles avoid the actual next station prefix;
only positions are projected, while both source renderings stay intact. -/
theorem actual_bterm_nextLift_stations_disjoint
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (f : NativeFrame) (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.bterm w side odd ex).moves f.turn)
    (hLift : mLift ∈ emittedLiftStations (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) (f.shift (pos 0 17 0))) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  let p := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)
  let v := LiftRoute.nextWord w side odd ex
  have hlen : v.bits.length = w.bits.length := LiftRoute.nextWord_length w side odd ex
  simp only [SourcePiece.moves] at hOut
  obtain ⟨srcOut,hsrcOut,hOutEq⟩ := List.mem_map.mp hOut
  have hOutPos : mOut.1 = srcOut.1 := by cases hOutEq; rfl
  change mLift ∈ (Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt p
      Tile.Construction.Passes.Lift.Lft1Control.initial 0
    v.bits).map (fun m => (m.1,plainTile (f.shift (pos 0 17 0)).turn m.2)) at hLift
  obtain ⟨srcLift,hsrcLift,hLiftEq⟩ := List.mem_map.mp hLift
  have hLiftPos : mLift.1 = srcLift.1 := by cases hLiftEq; rfl
  obtain ⟨d,wb,e,he,hshape⟩ := stationsAt_member_shape p v.bits
    Tile.Construction.Passes.Lift.Lft1Control.initial 0 srcLift hsrcLift
  let d' : Fin w.bits.length := ⟨d.val,by rw [← hlen]; exact d.isLt⟩
  have hpar : Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p = !odd := by cases odd <;> rfl
  have he' : e ∈ liftSites odd (v.bits[d.val]'d.isLt) wb := by
    simpa only [liftSites,hpar] using he
  have hbody : Tile.Construction.Passes.Lift.Lift1J.P3 srcOut.1 ∈
      BtermStations.bodyCells (w.bits.length-1) := by
    rw [← BtermStations.bodyM_positions]
    exact List.mem_map_of_mem hsrcOut
  intro hcollision
  have hlocal : srcOut.1 = pos 0 17 0 + srcLift.1 := by
    apply LiftRoute.place_inj f
    rw [← hOutPos,← hLiftPos,← Tile.Construction.Tower.PredSeams.frame_shift_place]
    exact hcollision
  have hx := congrFun hlocal (0:Fin 3)
  have hy := congrFun hlocal (1:Fin 3)
  have hz := congrFun hlocal (2:Fin 3)
  simp [pos,Pi.add_apply] at hx hy hz
  have h0 := congrArg Prod.fst hshape
  have h1 := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.1) hshape
  have h2 := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.2) hshape
  simp [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Chain.LiftOutBox.sx] at h0 h1 h2
  apply BtermStations.body_station_disjoint w.bits.length d' odd _ wb
    (Tile.Construction.Passes.Lift.Lift1J.P3 srcOut.1) e hbody he'
  apply Prod.ext
  · change srcOut.1 0 = 32*(d.val:Int)+e.1
    omega
  · apply Prod.ext
    · change srcOut.1 1 = e.2.1+17
      omega
    · change srcOut.1 2 = e.2.2
      omega

/-- The same exit's real BTERM body and real LIFT return retain their
whole source tiles; the Q93 reference is only a membership bound. -/
theorem actual_bterm_nextLift_route_disjoint
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (f : NativeFrame) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.bterm w side odd ex).moves f.turn)
    (hLift : mLift ∈ LiftRoute.emittedLiftRoute (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key (f.shift (pos 0 17 0))) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  have hn : w.bits.length-1+1 = w.bits.length := by have := ex.column.isLt; omega
  have hlen := LiftRoute.nextWord_length w side odd ex
  simp only [SourcePiece.moves] at hOut
  obtain ⟨srcOut,hsrcOut,hOutEq⟩ := List.mem_map.mp hOut
  have hOutPos : mOut.1 = srcOut.1 := by cases hOutEq; rfl
  obtain ⟨srcLift,hsrcLift,hLiftEq⟩ := List.mem_map.mp hLift
  have hLiftPos : mLift.1 = srcLift.1 := by cases hLiftEq; rfl
  change srcLift ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
    (Tile.Construction.Passes.Lift.Lft1Route.routePieceN _ key
        (LiftRoute.nextWord w side odd ex).bits.length) at hsrcLift
  rw [hlen,← hn] at hsrcLift
  rw [hOutPos,hLiftPos]
  exact BtermRoute.original_bterm_lift_return_disjoint (w.bits.length-1) f
    srcOut hsrcOut _ key srcLift hsrcLift

/-- All actual BTERM cells avoid both emitted parts of the next LIFT pass. -/
theorem actual_bterm_nextLift_piece_ne_proof
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (f : NativeFrame) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
      (LiftRoute.nextWord w side odd ex).bits)=some key)
    (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.bterm w side odd ex).moves f.turn)
    (hLift : mLift ∈ (SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key live).moves
      (f.shift (pos 0 17 0)).turn) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  have hw : (LiftRoute.nextWord w side odd ex).bits ≠ [] := by
    intro hz
    have hl := LiftRoute.nextWord_length w side odd ex
    rw [hz] at hl
    have := ex.column.isLt
    simp only [List.length_nil] at hl
    omega
  rw [lift_piece_parts _ _ key live _ hw] at hLift
  rcases List.mem_append.mp hLift with hs | hr
  · exact actual_bterm_nextLift_stations_disjoint w side odd ex f mOut mLift hOut hs
  · exact actual_bterm_nextLift_route_disjoint w side odd ex f key mOut mLift hOut hr

end Tile.Construction.Passes.Out.LiftConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.LiftConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Chain.LiftOutBox in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headC cellsM) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR) in
open Tile.Checker.TreeStock (pos) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile) in
open Tile.Construction.Passes.Out.BtermLiftJ in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile) in
theorem solution :
    ∀ (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (f : NativeFrame) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
      (LiftRoute.nextWord w side odd ex).bits)=some key)
    (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.bterm w side odd ex).moves f.turn)
    (hLift : mLift ∈ (SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key live).moves
      (f.shift (pos 0 17 0)).turn),
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 :=
  @Tile.Construction.Passes.Out.LiftConsistent.actual_bterm_nextLift_piece_ne_proof
end
