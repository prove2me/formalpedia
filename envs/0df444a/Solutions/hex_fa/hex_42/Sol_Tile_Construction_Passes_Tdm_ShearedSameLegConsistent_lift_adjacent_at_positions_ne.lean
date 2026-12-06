-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.lift_adjacent_at_positions_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:43:19.899647+00:00
-- url     : https://prove2.me/submissions/2c84421c-874f-4166-add0-995ee51e7256

import Definitions.hex_81.hex_13.Def_Tile_Construction_Passes_Delay_LegCrossConsistent_grp
import Definitions.hex_2d.hex_36.Def_Tile_Construction_Transport_PieceBoxStations
import Theorems.hex_79.hex_05.Thm_Tile_Construction_Travel_AdjacentConsistent_travel_RS
import Theorems.hex_bc.hex_d3.Thm_Tile_Construction_Passes_Lift_PaintLiftGeom_lift1_pass_cells
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_03.hex_73.Thm_Tile_Construction_Passes_Lift_PaintLiftGeom_copy_pass_cells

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

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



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

open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL tx relabelMove ents_map)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR)

open Tile.Construction.Chain.LiftOutBox (stations route sx liftSt liftPre liftSegE liftSegW liftHead liftPass)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt)

noncomputable section

/-- **The sheared local station sits on the generated station template.** -/
theorem station_cells (p : Parity) (b w : Bool) :
    (stationL p b w).map cellOf = liftSt (tabOdd p) b w := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem shapes_length (p : Parity) : ∀ (bits : List Bool) (s : State),
    (shapes p s bits).length = bits.length
  | [], _ => rfl
  | b :: w, s => by simp [shapes, shapes_length p w (step s b)]

theorem tb_cells (odd : Bool) : TR.map cellOf = (liftPre odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segE_cells (odd : Bool) : (LoR true ++ WR).map cellOf = (liftSegE odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segW_cells (odd : Bool) : (LoR false ++ WR).map cellOf = (liftSegW odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem head_cells (odd : Bool) : HR.map cellOf = (liftHead odd).map (sx (-1)) := by
  cases odd <;> decide +kernel

theorem txR_cells (d : ℤ) (X : List MoveR) :
    (X.map (txR d)).map cellOf = (X.map cellOf).map (sx d) := by
  simp only [List.map_map]
  rfl

theorem sx_sx (d d' : ℤ) (c : Tile.Construction.Model.Scale.Pt) : sx d (sx d' c) =
    sx (d' + d) c := by
  simp only [sx]
  refine Prod.ext ?_ rfl
  simp only
  ring

theorem flatMap_congr_mem {α β : Type} (L : List α) (f g : α → List β)
    (h : ∀ a ∈ L, f a = g a) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.flatMap_cons, h a (by simp)]
      rw [ih (fun x hx => h x (by simp [hx]))]

theorem sx_shift (L : List Tile.Construction.Model.Scale.Pt) (d d' e : ℤ) (h : d' + d = e) :
    (L.map (sx d')).map (sx d) = L.map (sx e) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, sx_sx, h]

theorem blk_true_cells (odd : Bool) (i : ℕ) :
    (blk true i).map cellOf = (liftSegE odd).map (sx (32 * ((i + 1 : ℕ) : ℤ) - 1)) := by
  rw [blk, txR_cells, segE_cells, sx_shift]
  push_cast
  ring

theorem blk_false_cells (odd : Bool) (i : ℕ) :
    (blk false i).map cellOf = (liftSegW odd).map (sx (32 * ((i : ℤ) + 1) - 1)) := by
  rw [blk, txR_cells, segW_cells, sx_shift]
  ring

/-- **The sheared local route over `n ≥ 1` stations sits on the generated route.** -/
theorem route_cells (odd : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (routeR n).map cellOf = route (liftPre odd) (liftSegE odd) (liftSegW odd) (liftHead odd) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr : (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
    rw [List.range_succ, List.reverse_append]
    rfl
  have hT : (TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32))).map cellOf =
      (liftPre odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [txR_cells, tb_cells, sx_shift]
    ring
  have hW : ((List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i).map cellOf =
      (List.range (m + 1 - 1)).reverse.flatMap fun (k : ℕ) =>
        (liftSegW odd).map (sx (32 * ((k : ℤ) + 1) - 1)) := by
    rw [Nat.add_sub_cancel, List.map_flatMap]
    apply flatMap_congr_mem
    intro i hi
    have hi' : i < m := List.mem_range.mp (List.mem_reverse.mp hi)
    have hne : decide (i + 1 = m + 1) = false := decide_eq_false (by omega)
    rw [hne, blk_false_cells]
  have hE : (blk (decide (m + 1 = m + 1)) m).map cellOf =
      (liftSegE odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [decide_eq_true rfl, blk_true_cells]
  have hR : routeR (m + 1) = TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32)) ++
      (blk (decide (m + 1 = m + 1)) m ++
        (List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i) ++ HR := by
    rw [routeR, hr, List.flatMap_cons]
    rfl
  rw [hR, List.map_append, List.map_append, List.map_append, hT, hE, hW, head_cells odd, route]
  simp only [List.append_assoc]

end

end Tile.Construction.Passes.Lift.PaintLiftGeom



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

-- source: Tile.Construction.Passes.Out.OutgoingParity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

theorem oddB_add (a b : ℕ) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem oddB_succ (m : ℕ) : oddB (m + 1) = !oddB m := by
  rw [oddB_add]; cases oddB m <;> rfl

end Tile.Construction.Passes.Out.OutgoingParity



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **Next pass of a leg**: shifting a pass frame by `(0, 17k, dz·k)` gives pass `i + k`. -/
theorem legFrame_advance (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i k : ℤ) :
    (legFrame n b s ℓ i).shift (Tile.Checker.TreeStock.pos 0 (17 * k) (ℓ.dz * k)) =
      legFrame n b s ℓ (i + k) := by
  refine eq_legFrame (fun p => ?_) rfl
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply]
  congr 2 <;> simp [Tile.Checker.TreeStock.pos] <;> ring

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

/-- A DELAY run entered at pass 0 of a `dz = 0` leg is at pass `generation` of it. -/
theorem delay_frame (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0) (hdz : ℓ.dz = 0) :
    run.frame = legFrame n b s ℓ run.generation := by
  have h := legFrame_advance n b s ℓ 0 run.generation
  rw [hdz, zero_mul, zero_add] at h
  rw [← h, ← hF]
  rfl

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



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

theorem natAbs_cast (d : ℤ) : ((d.natAbs : ℕ) : ℤ) = if 0 ≤ d then d else -d := by
  split <;> omega

/-- Axis interpolation stays in every box containing both endpoints. -/
theorem axisSegment_box {xlo xhi ylo yhi zlo zhi : ℤ} (a b q : Pt)
    (ha : InBox xlo xhi ylo yhi zlo zhi a) (hb : InBox xlo xhi ylo yhi zlo zhi b)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    InBox xlo xhi ylo yhi zlo zhi q := by
  obtain ⟨ax, ay, az⟩ := a
  obtain ⟨bx, by', bz⟩ := b
  unfold Tile.Construction.Passes.Fan.StructuralGuide.axisSegment at hq
  unfold InBox at ha hb ⊢
  simp only at ha hb hq ⊢
  split_ifs at hq with h1 h2 <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq <;>
    simp only [List.mem_range] at hi <;> simp only <;>
    · have hc := natAbs_cast (bx - ax)
      have hc' := natAbs_cast (by' - ay)
      have hc'' := natAbs_cast (bz - az)
      have hi' : ((i : ℕ) : ℤ) < _ := Int.ofNat_lt.mpr hi
      simp only [bne_iff_ne, ne_eq] at *
      split_ifs at hc hc' hc'' ⊢ <;> push_cast at hi' ⊢ <;> omega

/-- A source polyline stays in every box containing its corners. -/
theorem polyline_box {xlo xhi ylo yhi zlo zhi : ℤ} :
    ∀ xs : List Pt, (∀ q ∈ xs, InBox xlo xhi ylo yhi zlo zhi q) →
      ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs,
          InBox xlo xhi ylo yhi zlo zhi q
  | [], _, q, hq => by simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline] at hq
  | [a], h, q, hq => by
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline, List.mem_singleton] at hq
      subst q; exact h a (by simp)
  | a :: b :: rest, h, q, hq => by
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline, List.mem_cons,
          List.mem_append,
        or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · exact axisSegment_box a b q (h a (by simp)) (h b (by simp)) hs
      · exact polyline_box (b :: rest) (fun r hr => h r (List.mem_cons_of_mem a hr)) q
          (List.mem_of_mem_drop ht)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

theorem tail_box (x : ℤ) (z1 : Bool) : ∀ q ∈ tailPoints x 0 z1, InBox x (x + 1) 2 8 0 5 q := by
  apply polyline_box
  cases z1 <;> simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
                  false_implies, implies_true, and_true, InBox, ite_true, ite_false,
                  Bool.false_eq_true] <;> omega

theorem lower_box (x : ℤ) (first : Bool) :
    ∀ q ∈ lowerPoints x 0 first, InBox (x - 1) (x + 1) 8 19 (-1) 9 q := by
  apply polyline_box
  cases first <;> simp only [lowerCorners, List.cons_append, List.nil_append, List.forall_mem_cons,
                      List.not_mem_nil, false_implies, implies_true, and_true, InBox, ite_true,
                      ite_false, Bool.false_eq_true] <;> omega

theorem head_box (x : ℤ) : ∀ q ∈ headPoints x 0, InBox (x - 2) (x + 2) 8 25 (-1) 11 q := by
  apply polyline_box
  simp only [headCorners, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, InBox] <;> omega

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

theorem lift_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .lift) :
    idx = 1 ∧ (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = 7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem dly_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    (legAt n bay idx).hi = dlyLast n ∧ (legAt n bay idx).dz = 0 ∧
      legAt n bay idx ∈ Tile.Construction.Passes.Delay.Cube.delayLegs n := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [Tile.Construction.Passes.Delay.Cube.delayLegs]

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Transport.PieceBoxStations
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Transport.PieceBoxStations

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Cube (InBox)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Transport.PieceBoxRoutes (StdBox)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece)

theorem pos_ptOf (a b c : ℤ) : ptOf (Tile.Checker.TreeStock.pos a b c) = (a, b, c) := rfl

theorem inBox_ptOf {x0 x1 y0 y1 z0 z1 : ℤ} (q : Position 3) :
    InBox x0 x1 y0 y1 z0 z1 (ptOf q) ↔
      x0 ≤ q 0 ∧ q 0 ≤ x1 ∧ y0 ≤ q 1 ∧ q 1 ≤ y1 ∧ z0 ≤ q 2 ∧ q 2 ≤ z1 := Iff.rfl

section Shear

open Tile.Construction.Passes.Lift.Lft1Shear

theorem shifted_coords (m : SMove) :
    (shifted m).1 0 = m.1 0 ∧ (shifted m).1 1 = m.1 1 ∧
      (shifted m).1 2 = m.1 2 + if 13 ≤ m.1 1 then 7 else 0 := ⟨rfl, rfl, rfl⟩

theorem shearGo_box {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (l : List SMove) (o sp : SMove), InBox x0 x1 y0 y1 z0 z1 (ptOf o.1) →
      (∀ m ∈ l, InBox x0 x1 y0 y1 z0 z1 (ptOf m.1)) →
      sp.1 0 = o.1 0 → sp.1 1 = o.1 1 → sp.1 2 = o.1 2 + (if 13 ≤ o.1 1 then 7 else 0) →
      ∀ m ∈ shearGo o sp l, InBox x0 x1 y0 y1 z0 (z1 + 7) (ptOf m.1)
  | [], o, sp, ho, _, h0, h1, h2, m, hm => by
      simp only [shearGo, List.mem_singleton] at hm
      subst hm
      rw [inBox_ptOf] at ho ⊢
      rw [h0, h1, h2]
      split_ifs <;> omega
  | cur :: rest, o, sp, ho, hl, h0, h1, h2, m, hm => by
      have hc := hl cur List.mem_cons_self
      have hr : ∀ m ∈ rest, InBox x0 x1 y0 y1 z0 z1 (ptOf m.1) :=
        fun m h => hl m (List.mem_cons_of_mem _ h)
      have ih := @shearGo_box x0 x1 y0 y1 z0 z1 rest cur
      obtain ⟨n0, n1, n2⟩ := shifted_coords cur
      have ho' := (inBox_ptOf o.1).mp ho
      have hc' := (inBox_ptOf cur.1).mp hc
      simp only [shearGo] at hm
      split_ifs at hm with hup hdown
      · simp only [crossesUp, decide_eq_true_eq] at hup
        rcases List.mem_cons.mp hm with rfl | hm
        · show InBox _ _ _ _ _ _ (ptOf sp.1)
          rw [inBox_ptOf, h0, h1, h2]
          split_ifs <;> omega
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
          have hk := k.isLt
          rw [pos_ptOf]
          simp only [InBox, Bool.false_eq_true, ↓reduceIte]
          rw [n0, n1, h2]
          split_ifs <;> omega
        · exact ih (afterBridge (shifted cur) (crossedGlue o true) true) hc hr n0 n1 n2 m hm
      · simp only [crossesDown, decide_eq_true_eq] at hdown
        rcases List.mem_cons.mp hm with rfl | hm
        · show InBox _ _ _ _ _ _ (ptOf sp.1)
          rw [inBox_ptOf, h0, h1, h2]
          split_ifs <;> omega
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
          have hk := k.isLt
          rw [pos_ptOf]
          simp only [InBox, Bool.false_eq_true, ↓reduceIte]
          rw [n0, n1, h2]
          split_ifs <;> omega
        · exact ih (afterBridge (shifted cur) (crossedGlue o false) false) hc hr n0 n1 n2 m hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · rw [inBox_ptOf, h0, h1, h2]
          split_ifs <;> omega
        · exact ih (shifted cur) hc hr n0 n1 n2 m hm

/-- **The `+7` shear** of a sequence in a box lies in the box raised by `7` in `z`. -/
theorem shearMoves_box {x0 x1 y0 y1 z0 z1 : ℤ} (l : List SMove)
    (hl : ∀ m ∈ l, InBox x0 x1 y0 y1 z0 z1 (ptOf m.1)) :
    ∀ m ∈ shearMoves l, InBox x0 x1 y0 y1 z0 (z1 + 7) (ptOf m.1) := by
  cases l with
  | nil => simp [shearMoves]
  | cons a rest =>
    obtain ⟨n0, n1, n2⟩ := shifted_coords a
    exact shearGo_box rest a (shifted a) (hl a List.mem_cons_self)
      (fun m h => hl m (List.mem_cons_of_mem _ h)) n0 n1 n2

end Shear

/-- The cells of the eight local stations (`Tile.Construction.Passes.Lift.Lift1J.stationPieceL`). -/
theorem stationL_box (p : Parity) (b w : Bool) :
    ∀ q ∈ (Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b w).map Prod.fst,
      -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 25 ∧ -1 ≤ q 2 ∧ q 2 ≤ 11 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem lift_station_cell (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool)
    {m : SMove} (hm : m ∈ Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b) :
    -1 ≤ m.1 0 ∧ m.1 0 ≤ 31 ∧ -1 ≤ m.1 1 ∧ m.1 1 ≤ 25 ∧ -1 ≤ m.1 2 ∧ m.1 2 ≤ 11 := by
  rw [Tile.Construction.Passes.Lift.Lift1J.stationPiece_eq] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact stationL_box p b _ x.1 (List.mem_map_of_mem hx)

section Route

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

theorem mem_serialPiece {xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt} {producer incoming edge
    finalPort} {m : SMove} (hm : m ∈ serialPiece xs producer incoming edge finalPort) :
    ptOf m.1 ∈ xs := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  rw [pos_ptOf]
  exact List.getElem_mem _

/-- **The unsheared keyed LIFT route over `n` stations** lies in
`[-3, 32n] × [-1, 25] × [-1, 11]`. -/
theorem routePieceN_box (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) {m : SMove}
    (hm : m ∈ routePieceN p k n) :
    InBox (-3) (32 * (n : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  simp only [routePieceN, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_reverse, List.mem_range] at hm
  rcases hm with ((hm | rfl) | ⟨i, hi, hm⟩) | hm
  · have h := Tile.Construction.Passes.Delay.Cube.tail_box _ false _ (mem_serialPiece hm)
    simp only [InBox] at h ⊢; omega
  · rw [pos_ptOf]; simp only [InBox]; omega
  · have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
    have hi0 : (0 : ℤ) ≤ i := by positivity
    simp only [segmentPiece, List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | hm) | rfl
    · have h := Tile.Construction.Passes.Delay.Cube.lower_box _ _ _ (mem_serialPiece hm)
      push_cast at h
      simp only [InBox] at h ⊢; omega
    · obtain ⟨i', -, rfl⟩ := List.mem_map.mp hm
      have := i'.isLt
      rw [pos_ptOf]; simp only [InBox, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · rw [pos_ptOf]; simp only [InBox, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h := Tile.Construction.Passes.Delay.Cube.head_box _ _ (mem_serialPiece hm)
    simp only [InBox] at h ⊢; omega

end Route

section Lift1

open Tile.Construction.Passes.Lift.Lft1Shear

theorem mem_stationRun (p : Parity) :
    ∀ (bits : List Bool) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (i : ℕ) {m : SMove},
      m ∈ (stationRun p s i bits).1 →
      ∃ i', i ≤ i' ∧ i' < i + bits.length ∧
        ∃ (s' : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool), m ∈ stationAt p s' b i'
  | [], s, i, m, hm => by simp [stationRun] at hm
  | b :: bs, s, i, m, hm => by
    simp only [stationRun, List.mem_append] at hm
    rcases hm with hm | hm
    · exact ⟨i, le_rfl, by simp, s, b, hm⟩
    · obtain ⟨i', h1, h2, s', b', hm'⟩ := mem_stationRun p bs _ (i + 1) hm
      exact ⟨i', by omega, by simp only [List.length_cons]; omega, s', b', hm'⟩

theorem orderedPass_box (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (bits : List Bool) (hL : 1 ≤ bits.length) :
    ∀ m ∈ orderedPass p k bits,
      InBox (-3) (32 * (bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨i, -, hi, s, b, hm⟩ := mem_stationRun p bits _ 0 hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨q, t⟩ := x
    have h := lift_station_cell p s b hx
    have hi' : (i : ℤ) + 1 ≤ bits.length := by omega
    dsimp only at h ⊢
    rw [pos_ptOf]; simp only [InBox] at h ⊢; omega
  · exact routePieceN_box p k _ hL hm

theorem lift1_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : finalRouteKey (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
        word.bits) = some key)
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.lift1 word p key live).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have h := shearMoves_box _ (orderedPass_box p key word.bits hL) m' hm'
  show InBox _ _ _ _ _ _ (ptOf m'.1)
  simp only [InBox] at h ⊢; omega

end Lift1

section Copy

open Tile.Construction.Passes.Lift.CopyFamily

theorem mem_setLastLaunch : ∀ (l : List SMove) (x : String) {m : SMove},
    m ∈ setLastLaunch l x → ∃ m' ∈ l, m'.1 = m.1
  | [], _, m, h => by simp [setLastLaunch] at h
  | [a], x, m, h => by
    simp only [setLastLaunch, List.mem_singleton] at h
    exact ⟨a, List.mem_singleton_self a, by rw [h]⟩
  | a :: b :: rest, x, m, h => by
    simp only [setLastLaunch, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨m, List.mem_cons_self, rfl⟩
    · obtain ⟨m', hm', he⟩ := mem_setLastLaunch (b :: rest) x h
      exact ⟨m', List.mem_cons_of_mem _ hm', he⟩

theorem copy_orderedPass_box (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool)
    (hL : 1 ≤ bits.length) :
    ∀ m ∈ orderedPass p j mu bits,
      InBox (-3) (32 * (bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  intro m hm
  simp only [orderedPass, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨⟨b, i⟩, hbi, hm⟩ := List.mem_flatMap.mp hm
    have hi := List.snd_lt_of_mem_zipIdx hbi
    simp only [Nat.add_zero] at hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨q, t⟩ := x
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
    obtain ⟨q', t'⟩ := y
    dsimp only at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have h := lift_station_cell p identityState b hy
    have hi' : (i : ℤ) + 1 ≤ bits.length := by omega
    dsimp only at h ⊢
    rw [pos_ptOf]; simp only [InBox] at h ⊢; omega
  · obtain ⟨m', hm', he⟩ := mem_setLastLaunch _ _ hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨q', t'⟩ := y
    rw [← he]
    exact routePieceN_box (m := (q', t')) p .D _ hL hy

theorem copy_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (p : Parity)
    (pass : Fin 2) (mode : Bool)
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.copy word p pass mode).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have h := shearMoves_box _ (copy_orderedPass_box p pass mode word.bits hL) m' hm'
  show InBox _ _ _ _ _ _ (ptOf m'.1)
  simp only [InBox] at h ⊢; omega

end Copy

end Tile.Construction.Transport.PieceBoxStations



end

end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem framed_cK (ρ : Root) (bay : Fin 3) : Framed (cK ρ bay) := ρ.framed

theorem digVal_cK (ρ : Root) (bay : Fin 3) : digVal (cK ρ bay).dig = chainId bay :=
  Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits bay

theorem chainId_cases (bay : Fin 3) : chainId bay = 0 ∨ chainId bay = 1 ∨ chainId bay = 3 := by
  fin_cases bay <;> simp [chainId]

/-- The next pass of a leg with step `d`. -/
theorem advance (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Tile.Construction.Chain.RetentionHome.Leg}
    {d : ℤ} (hd : ℓ.dz = d)
    (i : ℕ) :
    (legFrame n b s ℓ (i : ℤ)).shift (Tile.Checker.TreeStock.pos 0 17 d) =
      legFrame n b s ℓ ((i + 1 : ℕ) : ℤ) := by
  have h := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n b s ℓ i 1
  rw [hd, mul_one, mul_one] at h
  rw [h]; push_cast; rfl

theorem fr_succ (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s idx (i + 1) :=
  advance n _ s hdz i

theorem bit_flip {r x : Bool} {m : ℕ} (h : r = xor x (oddB m)) : (!r) = xor x (oddB (m + 1)) := by
  rw [Tile.Construction.Passes.Out.OutgoingParity.oddB_succ, h]; cases x <;> cases oddB m <;> rfl

theorem toBool_flip' (p : Tile.Construction.Passes.Delay.Control.Parity) : p.flip.toBool =
    !p.toBool := by
  cases p <;> rfl

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

theorem dig3 (ρ : Root) (bay : Fin 3) :
    digVal (cK ρ bay).dig = 0 ∨ digVal (cK ρ bay).dig = 1 ∨ digVal (cK ρ bay).dig = 3 := by
  rw [digVal_cK]; exact chainId_cases bay

end Handoff

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

end Tile.Construction.Passes.Out.OutgoingEnvelope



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

/-- Generated station cells are exactly the checked annotated shape cells. -/
theorem station_template (p : Parity) (b w : Bool) :
    liftSt (tabOdd p) b w = (ents p b w).map Ent.c := by
  have h := congrArg (List.map cellOf) (Tile.Construction.Passes.Lift.Lift1J.ents_map p b w)
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.station_cells] at h
  simpa only [List.map_map,Function.comp_def,cellOf,P3_P] using h.symm

end

end Tile.Construction.Passes.Lift.CopyConsistent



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

end Tile.Construction.Travel.AdjacentConsistent



end

-- source: Tile.Construction.Arm.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

/-- The actual invariant fixes the native frame, including DELAY's
original entry frame and generation, without any occurrence metadata. -/
theorem at_frame_eq {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame} (hA : At n root bay s idx i ctx f) :
    f = fr n root bay s idx i := by
  obtain ⟨hidx,-,-,-,hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out => rw [hseg] at hcl; exact hcl.2.1
  | lift => rw [hseg] at hcl; exact hcl.1
  | trv j => rw [hseg] at hcl; exact hcl.1
  | tdm j => rw [hseg] at hcl; exact hcl.1
  | tdn => rw [hseg] at hcl; exact hcl.1
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,hf,hF,hg,-,-,-⟩ := hcl
    obtain ⟨-,hdz,-⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_leg n bay hidx hseg
    have hF0 : run.entryFrame = legFrame n
        (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s (legAt n bay idx)
            0 := by
      rw [hF]
      unfold fr
      simp
    rw [hf,Tile.Construction.Passes.Out.OutgoingFrames.delay_frame n run hF0 hdz,hg]
    rfl

end Tile.Construction.Arm.Consistent



end

-- source: Tile.Construction.Passes.Tdm.ShearBoundaryConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ShearBoundaryConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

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

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion Engine StringMove)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (up17)

theorem positive_tail_below :
    positiveTail.all (fun q => decide (q.2.1 < 16)) = true := by decide

theorem positive_segment_high_checked (first : Bool) :
    ((positiveSegment first).filter (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (un7 q + (-31,0,0) ∈ segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- This is the actual emitted HR block, without the prospective LU. -/
theorem positive_head_high_checked :
    (positiveHead.filter (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (un7 q + (1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide

theorem high_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (16 ≤ q.2.1))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : 16 ≤ q.2.1) : F q :=
  of_decide_eq_true (List.all_eq_true.mp h q
    (List.mem_filter.mpr ⟨hq,by simpa only [decide_eq_true_eq] using hy⟩))

theorem positive_route_cells (L : Nat) :
    (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L).map
        Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf =
      positiveTail.map (sx (32*(L:Int)-32)) ++
      (List.range L).reverse.flatMap (fun i =>
        (positiveSegment (decide (i+1=L))).map (sx (32*(i:Int)))) ++ positiveHead := by
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR,List.map_append,List.map_flatMap,
    Tile.Construction.Passes.Lift.PaintLiftGeom.txR_cells,positiveTail,positiveSegment,positiveHead]

theorem positive_offset (q : Pt) (k : Nat) :
    un7 (sx (32*(k:Int)) q) = (un7 q+(-31,0,0))+sh (k+1) := by
  apply Prod.ext
  · simp [un7,sx,sh]; ring
  · apply Prod.ext <;> simp [un7,sx,sh]

/-- The high band of the actual emitted positive route. Symbolic
segment repetitions are preserved, and HR contains no next-pass LU. -/
theorem copy_route_high_unshift (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L).map
        Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf)
    (hy : 16 ≤ q.2.1) : un7 q ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  rw [positive_route_cells] at hq
  simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_reverse,List.mem_range] at hq
  change un7 q ∈ headCell (L-1) ::
      Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases hq with (⟨a,ha,rfl⟩ | ⟨i,hi,⟨a,ha,rfl⟩⟩) | ha
  · have hlo := of_decide_eq_true (List.all_eq_true.mp positive_tail_below a ha)
    change a.2.1 < 16 at hlo
    change 16 ≤ a.2.1 at hy
    omega
  · have hm := high_member (positive_segment_high_checked (decide (i+1=L))) ha hy
    have hoff := positive_offset a i
    by_cases he : i+1=L
    · simp only [he,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by simpa only [he] using hoff.symm⟩))
    · simp only [decide_eq_false_iff_not.mpr he,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (hoff ▸ middle_mem _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have hm := high_member positive_head_high_checked ha hy
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    apply Prod.ext
    · simp [sh]
    · apply Prod.ext <;> simp [sh]

end Tile.Construction.Passes.Tdm.ShearBoundaryConsistent



end

-- source: Tile.Construction.Passes.Tdm.ShearedSameLegConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ShearedSameLegConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent Parity)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (trvCells up17)

open Tile.Construction.Passes.Tdm.ShearBoundaryConsistent (un7)

/-- Eight original parity/read/write shapes; the writer need not copy. -/
theorem positive_high_checked (p : Parity) (b v : Bool) :
    ((Tile.Construction.Passes.Lift.Lift1J.ents p b v).filter (fun e => decide (16 ≤ e.c.2.1))).all
      (fun e => decide (un7 e.c ∈ (Tile.Construction.Travel.J.entsT p b v).map Ent.c)) = true := by
  cases p <;> cases b <;> cases v <;> decide

/-- Original LIFT1 high vertices, with the actual written bit retained. -/
theorem positive_station_high_unsheared (p : Parity) (b v : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b v) (hy : 16 ≤ e.c.2.1) :
    un7 e.c ∈ (Tile.Construction.Travel.J.entsT p b v).map Ent.c := by
  exact of_decide_eq_true (List.all_eq_true.mp (positive_high_checked p b v) e
    (List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩))

/-- Each next positive pass is an actual identity COPY station. -/
theorem positive_low_checked (p : Parity) (b : Bool) :
    ((Tile.Construction.Passes.Lift.Lift1J.ents p b b).filter (fun e => decide (e.c.2.1 ≤ 8))).all
      (fun e => decide (e.c ∈ (Tile.Construction.Travel.J.entsT p b b).map Ent.c)) = true := by
  cases p <;> cases b <;> decide

theorem copy_station_low_unsheared (p : Parity) (b : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b b) (hy : e.c.2.1 ≤ 8) :
    e.c ∈ (Tile.Construction.Travel.J.entsT p b b).map Ent.c := by
  exact of_decide_eq_true (List.all_eq_true.mp (positive_low_checked p b) e
    (List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩))

theorem positive_tail_low_checked :
    (positiveTail.filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q+(-31,0,0) ∈ (0,2,0)::tailC)) = true := by decide

theorem positive_segment_low_checked (first : Bool) :
    ((positiveSegment first).filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q+(-31,0,0) ∈ segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- HR is the original emitted head, with no prospective next LU. -/
theorem positive_head_low_checked :
    (positiveHead.filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q+(1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide

theorem low_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (q.2.1 ≤ 8))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : q.2.1 ≤ 8) : F q :=
  of_decide_eq_true (List.all_eq_true.mp h q
    (List.mem_filter.mpr ⟨hq,by simpa only [decide_eq_true_eq] using hy⟩))

theorem positive_route_cells (L : Nat) :
    (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L).map
        Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf =
      positiveTail.map (sx (32*(L:Int)-32)) ++
      (List.range L).reverse.flatMap (fun i =>
        (positiveSegment (decide (i+1=L))).map (sx (32*(i:Int)))) ++ positiveHead := by
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR,List.map_append,List.map_flatMap,
    Tile.Construction.Passes.Lift.PaintLiftGeom.txR_cells,positiveTail,positiveSegment,positiveHead]

theorem middle_mem (q : Pt) (hq : q ∈ segC .middle) (k m : Nat)
    (hk : 1 ≤ k) (hkm : k ≤ m) : q+sh k ∈ Tile.Construction.Passes.Out.BtermLiftJ.segsC m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,List.mem_append]
    by_cases he : k=m+1
    · exact Or.inl (List.mem_map.mpr ⟨q,hq,by rw [he]⟩)
    · exact Or.inr (ih (by omega))

theorem source_offset (q : Pt) (k : Nat) :
    sx (32*(k:Int)) q = (q+(-31,0,0))+sh (k+1) := by
  apply Prod.ext
  · simp [sx,sh]; ring
  · apply Prod.ext <;> simp [sx,sh]

/-- Symbolic original positive route assembly in the unchanged low band.
Width and reversed segment repetitions remain arbitrary. -/
theorem copy_route_low_unsheared (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L).map
        Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf)
    (hy : q.2.1 ≤ 8) : q ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  rw [positive_route_cells] at hq
  simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_reverse,List.mem_range] at hq
  change q ∈ headCell (L-1) :: Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells
      (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases hq with (⟨a,ha,rfl⟩ | ⟨i,hi,⟨a,ha,rfl⟩⟩) | ha
  · have halow : a.2.1 ≤ 8 := hy
    have hm := low_member positive_tail_low_checked ha halow
    simp only [List.mem_cons] at hm
    have hoff : sx (32*(L:Int)-32) a = (a+(-31,0,0))+sh L := by
      apply Prod.ext
      · simp [sx,sh]; ring
      · apply Prod.ext <;> simp [sx,sh]
    rcases hm with he | hm
    · exact Or.inl (by simpa only [headCell,hlen,he] using hoff)
    · exact Or.inr (Or.inl ⟨_,hm,hoff.symm⟩)
  · have halow : a.2.1 ≤ 8 := hy
    have hm := low_member (positive_segment_low_checked (decide (i+1=L))) ha halow
    have hoff := source_offset a i
    by_cases he : i+1=L
    · simp only [he,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by simpa only [he] using hoff.symm⟩))
    · simp only [decide_eq_false_iff_not.mpr he,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (hoff ▸ middle_mem _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have hm := low_member positive_head_low_checked ha hy
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    apply Prod.ext
    · simp [sh]
    · apply Prod.ext <;> simp [sh]

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece Engine StringMove NativeFrame RunContext bitRun)

/-- Indexed source-template membership, before any position band is used. -/
theorem indexed_stations_member (p : Parity) :
    ∀ (shapes : List (Bool × Bool)) (i : Nat) (q : Pt),
      q ∈ Tile.Construction.Chain.LiftOutBox.stations (Tile.Construction.Chain.LiftOutBox.liftSt
          (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p)) i shapes →
      ∃ (c : Fin shapes.length) (e : Ent),
        e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p shapes[c.val].1 shapes[c.val].2 ∧
        q=sx (32*((i+c.val:Nat):Int)) e.c := by
  intro shapes
  induction shapes with
  | nil => intro i q hq; simp [Tile.Construction.Chain.LiftOutBox.stations] at hq
  | cons shape shapes ih =>
    intro i q hq
    simp only [Tile.Construction.Chain.LiftOutBox.stations,List.mem_append,List.mem_map] at hq
    rcases hq with ⟨u,hu,rfl⟩ | hq
    · rw [Tile.Construction.Passes.Lift.CopyConsistent.station_template] at hu
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      exact ⟨⟨0,by simp⟩,e,he,by simp only [Nat.add_zero]⟩
    · obtain ⟨c,e,he,heq⟩ := ih (i+1) q hq
      refine ⟨⟨c.val+1,by simp only [List.length_cons];omega⟩,e,?_,?_⟩
      · simpa only [List.getElem_cons_succ] using he
      · have hi : i+1+c.val=i+(c.val+1) := by omega
        simpa only [hi] using heq

theorem shapes_get? (p : Parity) :
    ∀ (bits : List Bool) (st : Tile.Construction.Passes.Lift.Lft1Control.State) (c : Nat),
      (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p st bits)[c]? =
        bits[c]?.map (fun b => (b,Tile.Construction.Passes.Lift.Lft1Control.written
          (Tile.Construction.Passes.Out.OutgoingSource.controlAt (Engine.delta .lift1) st bits c)
              b)) := by
  intro bits
  induction bits with
  | nil => intro st c; simp [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes]
  | cons b bits ih =>
    intro st c
    cases c with
    | zero => simp [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes,
        Tile.Construction.Passes.Out.OutgoingSource.controlAt,bitRun]
    | succ c =>
      simpa only [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes,List.getElem?_cons_succ,
          Tile.Construction.Passes.Out.OutgoingSource.controlAt,
        List.take_succ_cons,bitRun,
            Engine.delta] using ih (Tile.Construction.Passes.Lift.Lft1Control.step st b) c

theorem shapes_get (p : Parity) (bits : List Bool)
    (st : Tile.Construction.Passes.Lift.Lft1Control.State)
    (c : Fin bits.length) :
    (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p st bits)[c.val]'(by
        rw [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length];exact c.isLt) =
      (bits[c.val],Tile.Construction.Passes.Lift.Lft1Control.written
          (Tile.Construction.Passes.Out.OutgoingSource.controlAt (Engine.delta .lift1) st bits
          c.val) bits[c.val]) := by
  have hsc : c.val < (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p st bits).length := by
    rw [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length];exact c.isLt
  have h := shapes_get? p bits st c.val
  simpa only [List.getElem?_eq_getElem c.isLt,List.getElem?_eq_getElem hsc,
    Option.map_some,Option.some.injEq] using h

theorem liftPass_member (p : Parity) (shapes : List (Bool × Bool))
    (hn : 1 ≤ shapes.length) (q : Pt)
    (hq : q ∈ Tile.Construction.Chain.LiftOutBox.liftPass
        (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) shapes) :
    (∃ (c : Fin shapes.length) (e : Ent),
      e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p shapes[c.val].1 shapes[c.val].2 ∧
          q=sx (32*(c.val:Int)) e.c) ∨
      q ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR shapes.length).map
          Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf := by
  simp only [Tile.Construction.Chain.LiftOutBox.liftPass,List.mem_append] at hq
  rcases hq with hs | hr
  · obtain ⟨c,e,he,heq⟩ := indexed_stations_member p shapes 0 q hs
    exact Or.inl ⟨c,e,he,by simpa only [Nat.zero_add] using heq⟩
  · exact Or.inr (by rwa [Tile.Construction.Passes.Lift.PaintLiftGeom.route_cells
      (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) shapes.length hn])

theorem un7_sx (d : Int) (q : Pt) : un7 (sx d q)=sx d (un7 q) := rfl

/-- The original LIFT1 writer's actual input prefix remains indexed. -/
theorem lift_high_geometry (w : WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 w.bits)=some key)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.lift1 w p key live).moves turn) (hy : 16 ≤ a.1 1) :
    NativeGeometry w.bits.length p (fun c => w.bits[c.val])
      (fun c => Tile.Construction.Passes.Lift.Lft1Control.written
          (Engine.stateAt .lift1 w.bits c.val) w.bits[c.val])
      (un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)) := by
  have hw : w.bits ≠ [] := by intro he;rw [he] at hL;simp at hL
  have hp := List.mem_map_of_mem (f := fun a : StringMove =>
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ha
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hp
  change Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf at hp
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.lift1_pass_cells p key w.bits hw] at hp
  have hshape := liftPass_member p (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p
      Tile.Construction.Passes.Lift.Lft1Control.initial w.bits)
    (by rw [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length];omega) _ hp
  rcases hshape with ⟨c,e,he,heq⟩ | hr
  · have hc : c.val < w.bits.length := by simpa only [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length] using c.isLt
    let d : Fin w.bits.length := ⟨c.val,hc⟩
    have hg := shapes_get p w.bits Tile.Construction.Passes.Lift.Lft1Control.initial d
    rw [hg] at he
    change e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p w.bits[d.val]
      (Tile.Construction.Passes.Lift.Lft1Control.written (Engine.stateAt .lift1 w.bits d.val)
          w.bits[d.val]) at he
    have hey : 16 ≤ e.c.2.1 := by
        change 16 ≤ (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1 at hy; rw [heq] at hy;exact hy
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp (positive_station_high_unsheared p _ _ e he hey)
    exact Or.inl ⟨d,z,hz,by rw [heq,un7_sx,←hze]⟩
  · exact Or.inr (Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.copy_route_high_unshift _ hL
      _
      (by simpa only [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length] using hr) hy)

theorem copy_position_cases (w : WordVersion) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.copy w p j mu).moves turn) :
    (∃ (c : Fin w.bits.length) (e : Ent), e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p
        w.bits[c.val] w.bits[c.val] ∧
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1=sx (32*(c.val:Int)) e.c) ∨
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
          (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR w.bits.length).map
          Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf := by
  have hw : w.bits ≠ [] := by intro he;rw [he] at hL;simp at hL
  have hp := List.mem_map_of_mem (f := fun a : StringMove =>
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ha
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hp
  change Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
      (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu w.bits).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf at hp
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells p j mu w.bits hw] at hp
  have hshape := liftPass_member p (w.bits.map (fun b => (b,b))) (by simp;omega) _ hp
  rcases hshape with ⟨c,e,he,heq⟩ | hr
  · have hc : c.val < w.bits.length := by simpa only [List.length_map] using c.isLt
    exact Or.inl ⟨⟨c.val,hc⟩,e,by simpa only [List.getElem_map] using he,heq⟩
  · exact Or.inr (by simpa only [List.length_map] using hr)

theorem copy_high_geometry (w : WordVersion) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.copy w p j mu).moves turn) (hy : 16 ≤ a.1 1) :
    NativeGeometry w.bits.length p (fun c => w.bits[c.val]) (fun c => w.bits[c.val])
      (un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)) := by
  rcases copy_position_cases w p j mu turn hL a ha with ⟨c,e,he,heq⟩ | hr
  · have hey : 16 ≤ e.c.2.1 := by change 16 ≤ (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1
                                      at hy;rw [heq] at hy;exact hy
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp (positive_station_high_unsheared p _ _ e he hey)
    exact Or.inl ⟨c,z,hz,by rw [heq,un7_sx,←hze]⟩
  · exact Or.inr (Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.copy_route_high_unshift _ hL
      _ hr hy)

theorem copy_low_geometry (w : WordVersion) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.copy w p j mu).moves turn) (hy : a.1 1 ≤ 8) :
    NativeGeometry w.bits.length p (fun c => w.bits[c.val]) (fun c => w.bits[c.val])
      (Tile.Construction.Passes.Lift.Lift1J.P3 a.1) := by
  rcases copy_position_cases w p j mu turn hL a ha with ⟨c,e,he,heq⟩ | hr
  · have hey : e.c.2.1 ≤ 8 := by change (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1 ≤
                                  8 at hy;rw [heq] at hy;exact hy
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp (copy_station_low_unsheared p _ e he hey)
    exact Or.inl ⟨c,z,hz,by rw [heq,←hze]⟩
  · exact Or.inr (copy_route_low_unsheared _ hL _ hr hy)

/-- The nonidentity LIFT1 output is the actual per-column writer. -/
theorem lift_output_get (bits : List Bool) (c : Nat) (hc : c<bits.length) :
    (Engine.output .lift1 bits)[c]'(by
        rw [Tile.Construction.Passes.Delay.Generation.output_length];exact hc) =
      Tile.Construction.Passes.Lift.Lft1Control.written (Engine.stateAt .lift1 bits c) bits[c] := by
  have h := Tile.Construction.Travel.AdjacentConsistent.bitRun_output_get? (Engine.delta .lift1)
    bits (Engine.initial .lift1) c
  change (Engine.output .lift1 bits)[c]? =
    bits[c]?.map (fun b => Tile.Construction.Passes.Lift.Lft1Control.written
        (Engine.stateAt .lift1 bits c) b) at h
  have ho : c<(Engine.output .lift1 bits).length := by
    rw [Tile.Construction.Passes.Delay.Generation.output_length];exact hc
  simpa only [List.getElem?_eq_getElem hc,List.getElem?_eq_getElem ho,
    Option.map_some,Option.some.injEq] using h

/-- Original LIFT1 and its actual output COPY, at the source frame step. -/
theorem lift_copy_bits_local_ne (w w' : WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 w.bits)=some key)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (hbits : w'.bits=Engine.output .lift1 w.bits)
    (a b : StringMove) (ha : a ∈ (SourcePiece.lift1 w p key live).moves turn)
    (hb : b ∈ (SourcePiece.copy w' p.flip 0 false).moves turn) :
    a.1 ≠ pos 0 17 7+b.1 := by
  have hL' : 2 ≤ w'.bits.length := by
      rw [hbits,Tile.Construction.Passes.Delay.Generation.output_length];exact hL
  have hlo := (Tile.Construction.Transport.PieceBoxStations.copy_box w' p.flip 0 false (by omega)
      turn hb).2.2.1
  have hhi := (Tile.Construction.Transport.PieceBoxStations.lift1_box w p key live (by omega) turn
      ha).2.2.2.1
  change -1 ≤ b.1 1 at hlo
  change a.1 1 ≤ 25 at hhi
  intro he
  have hy := congrFun he (1:Fin 3)
  change a.1 1=17+b.1 1 at hy
  have hay : 16 ≤ a.1 1 := by omega
  have hby : b.1 1 ≤ 8 := by omega
  have hpt : un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=up17
      (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg (fun q => un7 (Tile.Construction.Passes.Lift.Lift1J.P3 q)) he
    simpa [un7,Tile.Construction.Passes.Lift.Lift1J.P3,pos,Pi.add_apply,up17] using hh
  have hga := lift_high_geometry w p key live turn hL a ha hay
  have hgb := copy_low_geometry w' p.flip 0 false turn hL' b hb hby
  rcases hga with ⟨c,x,hx,hax⟩ | haR <;> rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
  · have hc : c.val=d.val → w'.bits[d.val]=
        Tile.Construction.Passes.Lift.Lft1Control.written (Engine.stateAt .lift1 w.bits c.val)
            w.bits[c.val] := by
      intro hcd
      simpa only [hbits,←hcd] using lift_output_get w.bits c.val c.isLt
    rw [hax,hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne p _ _ _ _ x z hx hz
        _ _ hc hpt
  · have hr : Tile.Construction.Passes.Lift.Lift1J.P3 b.1 ∈ trvCells (w.bits.length-1) := by
      simpa only [hbits,Tile.Construction.Passes.Delay.Generation.output_length] using hbR
    rw [hax] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL p _ _ c.val c.isLt x hx _ hr
        hpt
  · have hd : d.val<w.bits.length := by simpa only [hbits,
                                          Tile.Construction.Passes.Delay.Generation.output_length]
                                          using d.isLt
    rw [hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL p.flip _ _ d.val hd z hz _ haR
        hpt
  · have hr : Tile.Construction.Passes.Lift.Lift1J.P3 b.1 ∈ trvCells (w.bits.length-1) := by
      simpa only [hbits,Tile.Construction.Passes.Delay.Generation.output_length] using hbR
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hr hpt

/-- Original identity COPY0 and COPY1; metadata equality is unnecessary. -/
theorem copy_copy_bits_local_ne (w w' : WordVersion) (p : Parity) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (hbits : w'.bits=w.bits)
    (a b : StringMove) (ha : a ∈ (SourcePiece.copy w p 0 false).moves turn)
    (hb : b ∈ (SourcePiece.copy w' p.flip 1 false).moves turn) :
    a.1 ≠ pos 0 17 7+b.1 := by
  have hL' : 2 ≤ w'.bits.length := by rw [hbits];exact hL
  have hlo := (Tile.Construction.Transport.PieceBoxStations.copy_box w' p.flip 1 false (by omega)
      turn hb).2.2.1
  have hhi := (Tile.Construction.Transport.PieceBoxStations.copy_box w p 0 false (by omega) turn
      ha).2.2.2.1
  change -1 ≤ b.1 1 at hlo
  change a.1 1 ≤ 25 at hhi
  intro he
  have hy := congrFun he (1:Fin 3)
  change a.1 1=17+b.1 1 at hy
  have hpt : un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=up17
      (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg (fun q => un7 (Tile.Construction.Passes.Lift.Lift1J.P3 q)) he
    simpa [un7,Tile.Construction.Passes.Lift.Lift1J.P3,pos,Pi.add_apply,up17] using hh
  have hga := copy_high_geometry w p 0 false turn hL a ha (by omega)
  have hgb := copy_low_geometry w' p.flip 1 false turn hL' b hb (by omega)
  rcases hga with ⟨c,x,hx,hax⟩ | haR <;> rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
  · have hc : c.val=d.val → w'.bits[d.val]=w.bits[c.val] := by intro hcd;simp only [hbits,hcd]
    rw [hax,hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne p _ _ _ _ x z hx hz
        _ _ hc hpt
  · rw [hbits] at hbR
    rw [hax] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL p _ _ c.val c.isLt x hx _ hbR
        hpt
  · have hd : d.val<w.bits.length := by rw [←hbits];exact d.isLt
    rw [hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL p.flip _ _ d.val hd z hz _ haR
        hpt
  · rw [hbits] at hbR
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr phi cK mk0)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt)

theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

theorem sameleg_frame {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {delta : Int}
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (hdz : (legAt n bay idx).dz=delta) : g=f.shift (pos 0 17 delta) := by
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
      Tile.Construction.Arm.Consistent.at_frame_eq hB]
  exact (Tile.Construction.Passes.Out.OutgoingEnvelope.fr_succ n root bay s idx i hdz).symm

theorem sameleg_parity {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} (p p' : Parity)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (hp : Tile.Construction.Passes.Out.OutgoingParity.runBit P.context.kind=p.toBool)
    (hp' : Tile.Construction.Passes.Out.OutgoingParity.runBit Q.context.kind=p'.toBool)
    (hphi : phi n bay idx (i+1)=phi n bay idx i+1) : p'=p.flip := by
  have hpa := hA.2.2.2.1
  have hpb := hB.2.2.2.1
  rw [hp] at hpa
  rw [hp',hphi] at hpb
  have h := hpb.trans (Tile.Construction.Passes.Out.OutgoingEnvelope.bit_flip hpa).symm
  rw [←Tile.Construction.Passes.Out.OutgoingEnvelope.toBool_flip'] at h
  cases p <;> cases p' <;> cases h <;> rfl

theorem copy_source_move (P : SourcePiece) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (hk : P.context.kind=.copy p j mu) (turn : Fin 4) (a : StringMove)
    (ha : a ∈ P.moves turn) : a ∈ (SourcePiece.copy P.context.word p j mu).moves turn := by
  cases P
  case copy word p' j' mu' =>
    simp only [SourcePiece.context,Tile.Construction.Passes.Out.OutgoingSource.RunKind.copy.injEq]
        at hk
    obtain ⟨rfl,rfl,rfl⟩ := hk
    exact ha
  all_goals simp [SourcePiece.context] at hk

theorem lift_source_move (P : SourcePiece) (p : Parity)
    (hk : P.context.kind=.lift1 p) (turn : Fin 4) (a : StringMove) (ha : a ∈ P.moves turn) :
    ∃ key live, a ∈ (SourcePiece.lift1 P.context.word p key live).moves turn := by
  cases P
  case lift1 word p' key live =>
    simp only [SourcePiece.context,Tile.Construction.Passes.Out.OutgoingSource.RunKind.lift1.injEq]
        at hk
    subst p'
    exact ⟨key,live,ha⟩
  all_goals simp [SourcePiece.context] at hk

/-- Both original same-leg LIFT interfaces: the nonidentity LIFT1 writer
feeds COPY0, and COPY0 feeds COPY1. Actual At supplies all coupling. -/
theorem lift_adjacent_at_positions_ne_proof
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx=.lift)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by
  obtain ⟨_,_,hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hA.1 hseg
  have hf := sameleg_frame hA hB hdz
  have ht : g.turn=f.turn := by rw [hf];rfl
  have hphi : phi n bay idx (i+1)=phi n bay idx i+1 := by
    simp only [Tile.Construction.Passes.Out.OutgoingEnvelope.phi,hseg,
        Tile.Construction.Passes.Out.OutgoingEnvelope.passFlips,Nat.add_assoc]
  have hca := hA.2.2.2.2
  have hcb := hB.2.2.2.2
  rw [hseg] at hca hcb
  have hL : 2 ≤ P.context.word.bits.length := by
    rw [hA.2.2.1];exact Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
  intro hworld
  rw [hf,Tile.Construction.Tower.PredSeams.frame_shift_place] at hworld
  have he := place_inj f hworld
  rcases hca.2 with ⟨hi,⟨p,hkind⟩,hbits⟩ | ⟨hi,⟨p,hkind⟩,hbits⟩ | ⟨hi,_,_⟩
  · subst i
    have hkb : (∃ p', Q.context.kind=.copy p' 0 false) ∧
        Q.context.word.bits=Tile.Construction.Passes.Out.OutgoingEnvelope.wLift root bay := by
      rcases hcb.2 with ⟨hj,_,_⟩ | ⟨_,hk,hb⟩ | ⟨hj,_,_⟩
      · omega
      · exact ⟨hk,hb⟩
      · omega
    obtain ⟨⟨p',hk'⟩,hbits'⟩ := hkb
    have hp : p'=p.flip := sameleg_parity p p' hA hB
      (by rw [hkind];rfl) (by rw [hk'];rfl) hphi
    subst p'
    obtain ⟨key,live,ha'⟩ := lift_source_move P p hkind f.turn a ha
    have hb' := copy_source_move Q p.flip 0 false hk' f.turn b (by simpa only [ht] using hb)
    have ho := Tile.Construction.Passes.Out.OutgoingEnvelope.lift1Output (cK root bay)
        (mk0 root bay)
      (Tile.Construction.Passes.Out.OutgoingEnvelope.framed_cK root bay) rfl
          (Tile.Construction.Passes.Out.OutgoingEnvelope.dig3 root bay)
    rw [Tile.Construction.Passes.Out.OutgoingEnvelope.digVal_cK] at ho
    have hc : Q.context.word.bits=Engine.output .lift1 P.context.word.bits := by
      rw [hbits,hbits']
      exact ho.symm
    exact lift_copy_bits_local_ne P.context.word Q.context.word p key live f.turn hL hc a b ha' hb'
        he
  · have hkb : (∃ p', Q.context.kind=.copy p' 1 false) ∧
        Q.context.word.bits=Tile.Construction.Passes.Out.OutgoingEnvelope.wLift root bay := by
      rcases hcb.2 with ⟨hj,_,_⟩ | ⟨hj,_,_⟩ | ⟨_,hk,hb⟩
      · omega
      · omega
      · exact ⟨hk,hb⟩
    obtain ⟨⟨p',hk'⟩,hbits'⟩ := hkb
    have hp : p'=p.flip := sameleg_parity p p' hA hB
      (by rw [hkind];rfl) (by rw [hk'];rfl) hphi
    subst p'
    have ha' := copy_source_move P p 0 false hkind f.turn a ha
    have hb' := copy_source_move Q p.flip 1 false hk' f.turn b (by simpa only [ht] using hb)
    have hc : Q.context.word.bits=P.context.word.bits := hbits'.trans hbits.symm
    exact copy_copy_bits_local_ne P.context.word Q.context.word p f.turn hL hc a b ha' hb' he
  · rcases hcb.2 with ⟨hj,_,_⟩ | ⟨hj,_,_⟩ | ⟨hj,_,_⟩ <;> omega

attribute [local irreducible] Tile.Construction.Travel.J.entsT
    Tile.Construction.Passes.Tdn.StructJ.entsN

end Tile.Construction.Passes.Tdm.ShearedSameLegConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.ShearedSameLegConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (Pt Ent Parity) in
open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell) in
open Tile.Construction.Chain.LiftOutBox (sx) in
open Tile.Construction.Travel.AdjacentConsistent (trvCells up17) in
open Tile.Construction.Passes.Tdm.ShearBoundaryConsistent (un7) in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece Engine StringMove NativeFrame RunContext bitRun) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr phi cK mk0) in
open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt) in
theorem solution :
    ∀ {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx=.lift)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn),
    f.place a.1 ≠ g.place b.1 :=
  @Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.lift_adjacent_at_positions_ne_proof
end
