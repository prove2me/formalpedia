-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.Cube.delay_moves_box
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:50:50.268505+00:00
-- url     : https://prove2.me/submissions/e43a5f60-773a-4274-bfd4-1c14677ee178

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Driver

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (rawStorePiece μ p s b).map Prod.fst =
      rawStorePositions p b (delta s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hbridge : bridge.1 = pos x y 2) :
    (xs.flatMap fun (q,t) =>
      let translated := (northShift y q, change q t)
      if q = pos x y 2 then [bridge,translated] else [translated]).map Prod.fst =
    (xs.map Prod.fst).flatMap (fun q =>
      if q = pos x y 2 then [pos x y 2,northShift y q]
      else [northShift y q]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨q,t⟩
      by_cases hq : q = pos x y 2
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, hbridge, ih]
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, ih]

theorem nativeStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeStorePiece μ p s b).map Prod.fst =
      nativeStorePositions p b (delta s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (delta s b).1) (storeX p)
      (rawStorePiece μ p s b) (changedStoreTile μ p s b)
      (storeBridge μ p s b) rfl

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeReturnPiece μ p s b).map Prod.fst =
      nativeReturnPositions p (delta s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath μ p s b).map Prod.fst =
      returnPathPositions p (delta s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (delta s b).1).length)
        (fun i => let q := returnPoint p (delta s b).1 i;
          northShift (sourceStoreY (delta s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile μ p s b)
        (crossesDown p (delta s b).1)
        (returnBridge μ p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

theorem localMoves_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst =
      stationPositions p b (delta s b).1 := by
  simp only [localMoves, stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, nativeReturn_positions]
  rfl

end Tile.Construction.Passes.Delay.Positions



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

theorem reader_bound (b : Bool) : Bounded (-1) (readerPositions b) := by
  unfold Bounded
  cases b <;> decide

theorem store_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (nativeStorePositions p b w) := by
  unfold Bounded
  cases p <;> cases b <;> cases w <;> decide

theorem return_bound (p : Parity) (w : Bool) :
    Bounded (-1) (nativeReturnPositions p w) := by
  unfold Bounded
  cases p <;> cases w <;> decide

theorem guide_bound : Bounded (-1) guidePositions := by
  unfold Bounded
  decide

/-- The station rectangle follows componentwise from its source paths.
Parity and bit cases are confined to each small coordinate component. -/
theorem station_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_bound b q hr
  · exact store_bound p b w q hs
  · exact return_bound p w q ht
  · exact guide_bound q hg
  · subst q; decide

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

/-- The actual controller supplies both the coordinate offset bounds and
the exceptional first/final conditions needed by stage geometry. -/
theorem keyOf_deposit_conditions (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
    (first = true → depositOffset ph = 17) ∧
    (final = true → bit = true ∧ first = false) := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hh : n.val = ph ∧ held = bit ∧ f = first ∧ (!seen) = final := by
        simpa only [DKey.deposit.injEq] using heq
      rcases hh with ⟨hph,hbit,hfirst,hfinal⟩
      subst ph; subst bit; subst first; subst final
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      have hb := depositOffset_bounds n hv.1
      refine ⟨hb.1,hb.2,?_,?_⟩
      · intro hf
        have hn : n.val = 0 := by simpa [hf] using hv.2
        simp [depositOffset,hn]
      · intro hfinal
        cases f <;> cases held <;> cases seen <;> simp_all

end Tile.Construction.Passes.Delay.StageGeometry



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

theorem mem_cleanAfter (previous : Pt) (xs : List Tile.Construction.Model.Scale.Pt) {q : Pt}
    (hq : q ∈ Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanAfter previous xs) : q ∈
        xs := by
  induction xs generalizing previous with
  | nil => simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanAfter] at hq
  | cons a rest ih =>
    simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanAfter] at hq
    split_ifs at hq
    · exact List.mem_cons_of_mem _ (ih _ hq)
    · rcases List.mem_cons.mp hq with heq | hr
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons_of_mem _ (ih _ hr)

theorem mem_cleanCorners (xs : List Tile.Construction.Model.Scale.Pt) {q : Pt}
    (hq : q ∈ Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanCorners xs) : q ∈ xs := by
  cases xs with
  | nil => simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanCorners] at hq
  | cons a rest =>
    rcases List.mem_cons.mp hq with heq | hr
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons_of_mem _ (mem_cleanAfter a rest hr)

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

/-- The excursion corners at the last column, for an actual deposit offset. -/
theorem excursion_box (v : ℤ) (bit first final : Bool) (hv : 1 ≤ v ∧ v ≤ 17)
    (hf : first = true → v = 17) :
    ∀ q ∈ excursionCorners 31 0 v bit first final, InBox 31 51 (-15) 21 (-3) 4 q := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, InBox] at hf ⊢ <;> omega

/-- The repaired deposit corners
(`Tile.Construction.Passes.Delay.DepositRepairGeometry.corners`). -/
theorem repaired_box (v : ℤ) (bit first final : Bool) (hv : 1 ≤ v ∧ v ≤ 17)
    (hf : first = true → v = 17) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final,
        InBox 31 52 (-12) 24 (-3) 5 q := by
  have hold : ∀ r ∈ (excursionCorners 31 0 v bit first final).map
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,
      InBox 31 52 (-12) 24 (-3) 5 r := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    have := excursion_box v bit first final hv hf r0 hr0
    simp only [InBox, Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] at this ⊢
    omega
  have hhead : ∀ r ∈ ([(31, 2, 0), (32, 2, 0)] : List Tile.Construction.Model.Scale.Pt),
      InBox 31 52 (-12) 24 (-3) 5 r := by
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true, InBox]; omega
  have hdet : ∀ r ∈ (if final then [((51 : ℤ), v + 4, (3 : ℤ)), (51, v + 4 + 1, 3),
      (51, v + 4 + 1, 1),
      (51, v + 4, 1)] else [((46 : ℤ), v + 4 + 1, (3 : ℤ)), (46, v + 4 + 1, 1), (46, v + 4, 1)] :
                              List Tile.Construction.Model.Scale.Pt),
      InBox 31 52 (-12) 24 (-3) 5 r := by
    cases final <;> simp only [List.cons_append, List.nil_append, List.forall_mem_cons,
                        List.not_mem_nil, false_implies, implies_true, and_true, InBox, ite_true,
                        ite_false, Bool.false_eq_true] <;> omega
  have htl : ∀ r ∈ (if final then [] else [((31 : ℤ), (5 : ℤ), (1 : ℤ)), (31, 2, 1), (31, 2, 5),
      (32, 2, 5), (32, 8, 5)] : List Tile.Construction.Model.Scale.Pt),
          InBox 31 52 (-12) 24 (-3) 5 r := by
    cases final <;> simp only [List.cons_append, List.nil_append, List.forall_mem_cons,
        List.not_mem_nil, false_implies, implies_true, and_true, InBox, ite_true, ite_false,
        Bool.false_eq_true,
      List.forall_mem_nil] <;> omega
  intro q hq
  simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
    List.mem_append] at hq
  rcases hq with ((h0 | (ht | hd) | hdr) | htl')
  · exact hhead q h0
  · exact hold q (List.mem_of_mem_take ht)
  · exact hdet q hd
  · exact hold q (List.mem_of_mem_drop hdr)
  · exact htl q htl'

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

theorem ptOf_pos (a b c : ℤ) : ptOf (Tile.Checker.TreeStock.pos a b c) = (a, b, c) := rfl

theorem ptOf_translate (v p : Position 3) :
    ptOf (Position.translate v p) = (v 0 + p 0, v 1 + p 1, v 2 + p 2) := rfl

/-- A point-list piece places exactly its listed points. -/
theorem mem_points {α : Type} (xs : List Tile.Construction.Model.Scale.Pt) (T : Fin xs.length → α)
    {m : Position 3 × α}
    (hm : m ∈ (List.finRange xs.length).map (fun i =>
      (Tile.Checker.TreeStock.pos (xs[i.val]'i.isLt).1 (xs[i.val]'i.isLt).2.1
        (xs[i.val]'i.isLt).2.2, T i))) :
    ptOf m.1 ∈ xs := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  rw [ptOf_pos]
  exact List.getElem_mem _

theorem station_z (p : Parity) (b w : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w, -8 ≤ q 2 ∧ q 2 ≤ 18 := by
  intro q hq
  simp only [Tile.Construction.Passes.Delay.Positions.stationPositions, List.mem_append,
    List.mem_singleton] at hq
  rcases hq with (((hr | hs) | ht) | hg) | rfl
  · revert q; cases b <;> decide
  · revert q; cases p <;> cases b <;> cases w <;> decide
  · revert q; cases p <;> cases w <;> decide
  · revert q; decide
  · decide

/-- The station path: the measured rectangle plus the `z` range. -/
theorem station_box (p : Parity) (b w : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w,
      InBox (-3) 51 (-1) 25 (-8) 18 (ptOf q) := by
  intro q hq
  have h1 := Tile.Construction.Passes.Delay.StageGeometry.station_bound p b w q hq
  have h2 := station_z p b w q hq
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2⟩

/-- The continuing route after its prefix: fork, segments and head. -/
theorem rest_box (μ : Mode) (p : Parity) (k : DKey) (L : ℕ) (hL : 1 ≤ L)
    {m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label}
    (hm : m ∈ [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1) 0) :
    InBox (-3) (32 * L) 8 25 (-1) 11 (ptOf m.1) := by
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_reverse,
    List.mem_range] at hm
  rcases hm with (rfl | ⟨i, hi, hseg⟩) | hhead
  · rw [ptOf_pos]; simp only [InBox]; omega
  · simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece,
      List.mem_append,
      List.mem_singleton] at hseg
    rcases hseg with (hlow | hwest) | rfl
    · unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerPiece at hlow
      have := lower_box _ _ _ (mem_points _ _ hlow)
      simp only [InBox] at this ⊢; push_cast at this; omega
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hwest
      have := i'.isLt
      rw [ptOf_pos]; simp only [InBox]; push_cast
      simp only [and_true]
      omega
    · rw [ptOf_pos]; simp only [InBox]; push_cast
      simp only [and_true]
      omega
  · unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece at hhead
    have := head_box _ _ (mem_points _ _ hhead)
    simp only [InBox] at this ⊢; omega

/-- A continuing route splits into its prefix and the rest. -/
theorem mem_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ)
    {m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label}
    (hm : m ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0
        L) :
    m ∈ Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece μ p k
        (0 - 1 + 32 * (L : ℤ)) 0 ∨
      m ∈ [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece at hm
  simp only [List.mem_append] at hm ⊢
  tauto

/-- The continuing route without its prefix (`delayTail`'s moves). -/
theorem drop_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0 L).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32 * (L : ℤ) - 1) 0
            k).length =
      [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  have hx : (32 * (L : ℤ) - 1) = 0 - 1 + 32 * (L : ℤ) := by ring
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
  rw [hx, List.append_assoc, List.append_assoc, List.append_assoc]
  apply List.drop_left'
  simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece]

/-- **Every DELAY source piece lies in the repaired pass box** of its current
generation frame: `x ∈ [-3, 32L+20]`, `y ∈ [-15, 25]`, `z ∈ [-8, 18]`. -/
theorem delay_moves_box_proof (piece : SourcePiece) (run : DelayRun)
    (hk : piece.context.kind = .delay run) (hL : 1 ≤ run.word.bits.length) (j : Fin 4)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove} (hm : m ∈ piece.moves j) :
    InBox (-3) (32 * (run.word.bits.length : ℤ) + 20) (-15) 25 (-8) 18 (ptOf m.1) := by
  cases piece with
  | delayStation run' c =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    have hpos := (congrArg (m0.1 ∈ ·) (Tile.Construction.Passes.Delay.Positions.localMoves_positions
        run'.mode
      run'.parity (Tile.Construction.Passes.Out.OutgoingSource.Engine.stateAt (.delay run'.initial)
          run'.word.bits c.val)
      (run'.word.bits[c.val]'c.isLt))).mp (List.mem_map.mpr ⟨m0, hm0, rfl⟩)
    have hb := station_box _ _ _ _ hpos
    have hc := c.isLt
    rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
    simp only [InBox, ptOf] at hb ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    omega
  | delayIdle run' phase key =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    show InBox _ _ _ _ _ _ (ptOf m0.1)
    rcases mem_continuing _ _ _ _ hm0 with hpre | hrest
    · unfold Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece at hpre
      have := tail_box _ _ _ (mem_points _ _ hpre)
      simp only [InBox] at this ⊢; omega
    · have := rest_box _ _ _ _ hL hrest
      simp only [InBox] at this ⊢; omega
  | delayNew run' h =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ph, bit, first, final, hkey⟩ := h
    obtain ⟨hv1, hv2, hf, -⟩ :=
        Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
      run'.finalState ph bit first final hkey
    have hpts : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run'
            ⟨ph, bit, first, final, hkey⟩) =
        Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final := by
      have hk' : Tile.Construction.Passes.Delay.DepositRepairStock.key
          (Tile.Construction.Passes.Out.OutgoingSource.depositParams run'
              ⟨ph, bit, first, final, hkey⟩) =
          .deposit ph bit first final := hkey
      unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      rw [hk']
    have hbox : ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run'
            ⟨ph, bit, first, final, hkey⟩),
        InBox 31 52 (-12) 24 (-3) 5 q := by
      rw [hpts]
      exact polyline_box _ (fun q hq => repaired_box _ bit first final ⟨hv1, hv2⟩ hf q
        (mem_cleanCorners _ hq))
    have hq := hbox _ (List.getElem_mem i.isLt)
    show InBox _ _ _ _ _ _ (ptOf (Position.translate _ _))
    rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
    simp only [InBox, Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,
        Tile.Checker.TreeStock.pos] at hq ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    omega
  | delayTail run' deposit continuing =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    show InBox _ _ _ _ _ _ (ptOf m0.1)
    rw [drop_continuing] at hm0
    have := rest_box _ _ _ _ hL hm0
    simp only [InBox] at this ⊢; omega
  | _ => simp [SourcePiece.context] at hk

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.Cube in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz) in
open Tile.Construction.Model.Scale (Pt) in
open Tile.Construction.Chain.RetentionCommit (InCube) in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf) in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf) in
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun) in
theorem solution :
    ∀ (piece : SourcePiece) (run : DelayRun)
    (hk : piece.context.kind = .delay run) (hL : 1 ≤ run.word.bits.length) (j : Fin 4)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove} (hm : m ∈ piece.moves j),
    InBox (-3) (32 * (run.word.bits.length : ℤ) + 20) (-15) 25 (-8) 18 (ptOf m.1) :=
  @Tile.Construction.Passes.Delay.Cube.delay_moves_box_proof
end
