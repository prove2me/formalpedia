-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.CrossConsistent.stations_idle_positions_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:00:15.810377+00:00
-- url     : https://prove2.me/submissions/e8ff0740-a5d5-4616-b2e0-fc0fc4562088

import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

/-- Axis interpolation keeps the first coordinate between its endpoints. -/
theorem axisSegment_x_between (a b q : Pt) (hq : q ∈ axisSegment a b) :
    min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 := by
  by_cases hx0 : b.1 - a.1 = 0
  · have hab : a.1 = b.1 := by omega
    by_cases hy0 : b.2.1 - a.2.1 = 0
    · have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
          (a.1, a.2.1,
            a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * ((i + 1 : Nat) : Int))) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1,
            a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
  · by_cases hp : 0 < b.1 - a.1
    · have hablt : a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
          (a.1 + ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn : i < (b.1 - a.1).natAbs := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
      omega
    · have hneg : b.1 - a.1 < 0 := by omega
      have hablt : ¬a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun (i : Nat) =>
          (a.1 + (-1 + -(i : Int)), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [show b.1 - a.1 = -(a.1 - b.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)] at hn'
      omega

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem toward_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward (shiftX d a) (shiftX d b) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.toward, shiftX, hp, hm]
  rfl

theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

/-- A lower-route tile depends on the semantic path index, never its column. -/
theorem lowerTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) (i : Fin (lowerPoints x 0 first).length) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first x 0 i =
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first 31 0
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (lowerPoints x 0 first) (x,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩)) i = _
  have h := serialTile_shiftX (x - 31) (lowerPoints 31 0 first) (31,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem shiftX_injective (d : Int) : Function.Injective (shiftX d) := by
  intro a b h
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byCoord, bz⟩
  simp only [shiftX, Prod.mk.injEq] at h ⊢
  omega

theorem cleanAfter_shiftX (d : Int) (previous : Pt) (xs : List Pt) :
    cleanAfter (shiftX d previous) (xs.map (shiftX d)) =
      (cleanAfter previous xs).map (shiftX d) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons q rest ih =>
      by_cases h : q = previous
      · subst q
        simp [cleanAfter, ih]
      · have h' : shiftX d q ≠ shiftX d previous :=
          fun eq => h ((shiftX_injective d) eq)
        simp [cleanAfter, h, h', ih]

theorem cleanCorners_shiftX (d : Int) (xs : List Pt) :
    cleanCorners (xs.map (shiftX d)) =
      (cleanCorners xs).map (shiftX d) := by
  cases xs with
  | nil => rfl
  | cons q rest => simp [cleanCorners, cleanAfter_shiftX]

theorem tailPoints_shiftX (x d : Int) (fromZ1 : Bool) :
    tailPoints (x + d) 0 fromZ1 =
      (tailPoints x 0 fromZ1).map (shiftX d) := by
  have hc :
      ([(x+d,2,if fromZ1 then 1 else 0), (x+d,2,5),
        (x+d+1,2,5), (x+d+1,8,5)] : List Pt) =
      ([(x,2,if fromZ1 then 1 else 0), (x,2,5),
        (x+1,2,5), (x+1,8,5)] : List Pt).map (shiftX d) := by
    cases fromZ1 <;> simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  simp only [zero_add]
  rw [hc, polyline_shiftX]

theorem excursionCorners_shiftX (x d v : Int)
    (bit first final : Bool) :
    excursionCorners (x + d) 0 v bit first final =
      (excursionCorners x 0 v bit first final).map (shiftX d) := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, shiftX, add_assoc, add_comm, add_left_comm] <;>
    omega

theorem excursionPoints_shiftX (x d : Int) (phase : Nat)
    (bit first final : Bool) :
    excursionPoints (x + d) 0 phase bit first final =
      (excursionPoints x 0 phase bit first final).map (shiftX d) := by
  unfold excursionPoints
  rw [excursionCorners_shiftX, cleanCorners_shiftX, polyline_shiftX]

theorem prefixPoints_shiftX (x d : Int) (k : DKey) :
    prefixPoints (x + d) 0 k =
      (prefixPoints x 0 k).map (shiftX d) := by
  cases k with
  | idle phase => simpa [prefixPoints] using tailPoints_shiftX x d false
  | deposit phase bit first final =>
      cases final <;>
        simp [prefixPoints, excursionPoints_shiftX, tailPoints_shiftX,
          List.map_append, List.map_drop]
  | dormant => rfl

theorem prefixPoints_length (x : Int) (k : DKey) :
    (prefixPoints x 0 k).length = (prefixPoints 31 0 k).length := by
  have h := congrArg List.length (prefixPoints_shiftX 31 (x - 31) k)
  simpa using h

theorem prefixTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) (i : Fin (prefixPoints x 0 k).length) :
    prefixTile μ p k x 0 i =
      prefixTile μ p k 31 0
        ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩ := by
  have hp := prefixPoints_shiftX 31 (x - 31) k
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (prefixPoints x 0 k) (x,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k) i = _
  have h := serialTile_shiftX (x - 31) (prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k)
    ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.SegmentGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

theorem segmentPiece_positions (μ : Mode) (p : Parity) (k : DKey) (first : Bool) :
    (segmentPiece μ p k first 31 0).map Prod.fst = segmentPositions first := by
  simp [segmentPiece,lowerPiece,westPiece,segmentPositions,lowerPosition,
    List.map_map,Function.comp_def]

end Tile.Construction.Passes.Delay.SegmentGeometry



end

-- source: Tile.Construction.Passes.Delay.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.Core

/-- The eight semantic reader roles satisfy the actual station extent. -/
theorem reader_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ readerPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

theorem reader_x_upper (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ readerPiece μ p s b) : q.1 0 ≤ 2 := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

/-- The fixed source guide has 63 interior positions. This finite terminal
geometry check concerns those positions only, not a stock or route census. -/
theorem guide_point_geometry :
    ∀ i : Fin 63,
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i;
      -1 ≤ a.1 ∧ a.1 ≤ 31 ∧
      (a.1 = -1 → a.2.2 ≤ 2 ∧ pos a.1 a.2.1 a.2.2 ≠ pos (-1) 1 0) ∧
      (a.1 = 31 → pos a.1 a.2.1 a.2.2 = pos 31 1 0 ∨ 6 ≤ a.2.2) := by
  decide

theorem guide_geometry (μ : Mode) (p : Parity) (next : DState)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ guidePiece μ p next) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact guide_point_geometry i

/-- The bounded source return polylines have this x-range, independently of
state labels and stock. -/
theorem returnPoint_x_bounds :
    ∀ (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length),
      3 ≤ (returnPoint p w i).1 ∧ (returnPoint p w i).1 ≤ 6 := by
  decide

/-- The source store's horizontal footprint is confined to x = -1, 0, 1, 2. -/
theorem rawStore_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ rawStorePiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | even =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos]
      | odd =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;> simp [pos]
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos]
  · cases p with
    | even =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos]
    | odd =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos]

theorem rawStore_low_face (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ rawStorePiece μ p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | even =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos] at hlo
      | odd =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;>
            cases b <;> simp [sourceStartY, pos] at hlo ⊢
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos] at hlo ⊢
  · cases p with
    | even =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos] at hlo
    | odd =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos] at hlo ⊢

theorem northShift_low_face (y : Int) (hy : 2 ≤ y)
    (r : Position 3) (hx : r 0 = -1) (hz : r 2 ≤ 2)
    (hne : r ≠ pos (-1) 1 0) :
    (northShift y r) 2 ≤ 2 ∧ northShift y r ≠ pos (-1) 1 0 := by
  constructor
  · simpa [northShift, pos] using hz
  · intro heq
    have hy' := congrArg (fun q : Position 3 => q 1) heq
    have hz' := congrArg (fun q : Position 3 => q 2) heq
    simp [northShift, pos] at hy' hz'
    by_cases hc : y ≤ r 1
    · simp [hc] at hy'
      omega
    · simp [hc] at hy'
      apply hne
      funext axis
      fin_cases axis <;> simp [pos, hx, hy', hz']

theorem nativeStore_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStorePiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hx := rawStore_x_bounds μ p s b a ha
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · rw [hc] at hx
    simp only [hc, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, storeX, pos]
    · subst q
      simpa [northShift, pos] using hx
  · simp only [hc, ↓reduceIte, List.mem_singleton] at hqa
    subst q
    simpa [northShift, pos] using hx

theorem nativeStore_low_face (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStorePiece μ p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hy : 2 ≤ sourceStoreY (delta s b).1 := by
    cases (delta s b).1 <;> simp [sourceStoreY]
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp [hc] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, sourceStoreY, pos] at hlo ⊢
    · subst q
      have hrawx : a.1 0 = -1 := by
        rw [hc]
        simpa [northShift, pos] using hlo
      obtain ⟨hz, hne⟩ := rawStore_low_face μ p s b a ha hrawx
      simpa [hc] using northShift_low_face _ hy a.1 hrawx hz hne
  · simp [hc] at hqa
    subst q
    have hrawx : a.1 0 = -1 := by simpa [northShift, pos] using hlo
    obtain ⟨hz, hne⟩ := rawStore_low_face μ p s b a ha hrawx
    exact northShift_low_face _ hy a.1 hrawx hz hne

theorem nativeReturnPath_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeReturnPath μ p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 6 := by
  unfold nativeReturnPath at hq
  obtain ⟨i, _, hqi⟩ := List.mem_flatMap.mp hq
  have hx := returnPoint_x_bounds p (delta s b).1 i
  by_cases hc : crossesDown p (delta s b).1 i
  · simp [hc] at hqi
    rcases hqi with h | h
    · subst q
      simpa [northShift, pos] using hx
    · subst q
      cases p <;> simp [returnBridge, pos]
  · simp [hc] at hqi
    subst q
    simpa [northShift, pos] using hx

theorem nativeReturn_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeReturnPiece μ p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeReturnPiece at hq
  rcases List.mem_append.mp hq with hpath | htail
  · have hx := nativeReturnPath_x_bounds μ p s b q hpath
    omega
  · obtain ⟨a, ha, heq⟩ := List.mem_map.mp htail
    subst q
    cases p <;> simp [evenLoTail, oddLoTail, pos] at ha ⊢
    · rcases ha with h | h | h <;> subst a <;> simp [pos]
    · subst a; simp [pos]

theorem nativeStation_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStationPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hreader | hstore
    · have h := reader_geometry μ p s b q hreader
      have hupper := reader_x_upper μ p s b q hreader
      omega
    · have h := nativeStore_x_bounds μ p s b q hstore
      omega
  · have h := nativeReturn_x_bounds μ p s b q hreturn
    omega

theorem nativeStation_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStationPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hreader | hstore
    · exact reader_geometry μ p s b q hreader
    · have hx := nativeStore_x_bounds μ p s b q hstore
      refine ⟨hx.1, by omega, ?_, ?_⟩
      · intro hlow
        exact nativeStore_low_face μ p s b q hstore hlow
      · intro hhigh
        omega
  · have hx := nativeReturn_x_bounds μ p s b q hreturn
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hlow
      omega
    · intro hhigh
      omega

theorem localMoves_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ localMoves μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  change q ∈ stationPiece μ p s b at hq
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hnative | hguide
    · exact nativeStation_geometry μ p s b q hnative
    · exact guide_geometry μ p (delta s b).2 q hguide
  · simp at hfork
    subst q
    simp [pos]

end Tile.Construction.Passes.Delay.Driver



end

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

theorem prefixPiece_positions (μ : Mode) (p : Parity) (k : DKey) :
    (prefixPiece μ p k 31 0).map Prod.fst = serialPrefixPositions k := by
  simp [prefixPiece,serialPrefixPositions,pointPosition,List.map_map,Function.comp_def]

theorem headPiece_positions (μ : Mode) (p : Parity) (k : DKey)
    (next : Tile.Construction.Passes.Delay.Core.Label) :
    (headPiece μ p k next (-1) 0).map Prod.fst = headGeom := by
  simp [headPiece,headGeom,pointPosition,List.map_map,Function.comp_def]

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.StagePrefixBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

theorem polyline_head (a : RPt) (xs : List RPt) :
    a :: (polyline (a :: xs)).drop 1 = polyline (a :: xs) := by
  cases xs <;> rfl

/-- Removing adjacent duplicate corners preserves the source polyline. -/
theorem polyline_cleanAfter (a : RPt) (xs : List RPt) :
    polyline (a :: cleanAfter a xs) = polyline (a :: xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih =>
    by_cases hab : b = a
    · subst b
      rw [cleanAfter,if_pos rfl,ih]
      simp only [polyline,axisSegment,sub_self,ne_eq,not_true_eq_false,
        Bool.false_eq_true,if_false,Int.natAbs_zero,List.range_zero,List.map_nil,
        List.nil_append]
      exact (polyline_head a rest).symm
    · rw [cleanAfter,if_neg hab]
      simp only [polyline]
      rw [ih]

theorem polyline_clean (xs : List RPt) :
    polyline (cleanCorners xs) = polyline xs := by
  cases xs with
  | nil => rfl
  | cons a rest => exact polyline_cleanAfter a rest

theorem constant_yz (a b q : RPt) (hy : a.2.1 = b.2.1) (hz : a.2.2 = b.2.2)
    (hq : q ∈ axisSegment a b) : q.2.1 = a.2.1 ∧ q.2.2 = a.2.2 := by
  by_cases hx : b.1-a.1 = 0
  · simp [axisSegment,hx,←hy,←hz] at hq
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),a.2.1,a.2.2)) := by
      simpa [axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl,rfl⟩

theorem edge_region (a b : RPt) (h : GoodEdge a b) :
    ∀ q ∈ axisSegment a b, ExcursionRegion q := by
  intro q hq
  have hx := axisSegment_x_between a b q hq
  rcases h with ⟨ha,hb,hi | he⟩
  · simp only [ExcursionRegion] at ha hb ⊢
    constructor
    · omega
    · intro hq; omega
  · have hyz := constant_yz a b q he.1 he.2 hq
    simp only [ExcursionRegion] at ha hb ⊢
    constructor
    · omega
    · intro hq
      by_cases hA : a.1 ≤ 32
      · have := ha.2 hA; omega
      · have hB : b.1 ≤ 32 := by omega
        have := hb.2 hB; omega

theorem polyline_region (xs : List RPt) (h : GoodPath xs) :
    ∀ q ∈ polyline xs, ExcursionRegion q := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro q hq
    cases xs with
    | nil =>
      have he : q = a := by simpa [polyline] using hq
      subst q
      exact h
    | cons b rest =>
      simp only [polyline,List.mem_cons,List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h.1.1
      · exact edge_region a b h.1 q hs
      · exact ih h.2 q (List.mem_of_mem_drop ht)

/-- The source corners prove this invariant for every offset, including
first/final spellings. No output-phase enumeration is required. -/
theorem excursion_region (ph : Nat) (bit first final : Bool) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final, ExcursionRegion q := by
  unfold excursionPoints
  rw [polyline_clean]
  apply polyline_region
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners,GoodPath,GoodEdge,ExcursionRegion] <;> omega

theorem excursion_boundary (ph : Nat) (bit first final : Bool) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final, BoundaryRegion (pointPosition q) := by
  intro q hq
  have h := excursion_region ph bit first final q hq
  simp only [ExcursionRegion] at h
  change 31 ≤ q.1 ∧ (q.1 ≤ 32 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 8 ∧
    0 ≤ q.2.2 ∧ q.2.2 ≤ 5 ∧ (q.2.1 = 2 ∨ q.2.2 = 5))
  constructor
  · exact h.1
  · intro hx
    have hh := h.2 hx
    omega

theorem tail_boundary (fromZ1 : Bool) :
    ∀ q ∈ tailPoints 31 0 fromZ1, BoundaryRegion (pointPosition q) := by
  cases fromZ1 <;> decide

/-- The boundary invariant is independent of controller validity: only the
source path constructor is used. -/
theorem serial_boundary (k : DKey) :
    ∀ q ∈ serialPrefixPositions k, BoundaryRegion q := by
  have hp : ∀ r ∈ prefixPoints 31 0 k, BoundaryRegion (pointPosition r) := by
    cases k with
    | dormant => simp [prefixPoints]
    | idle ph => exact tail_boundary false
    | deposit ph bit first final =>
      cases final
      · intro r hr
        simp only [prefixPoints,Bool.false_eq_true,if_false,List.mem_append] at hr
        rcases hr with he | ht
        · exact excursion_boundary ph bit first false r he
        · exact tail_boundary true r (List.mem_of_mem_drop ht)
      · exact excursion_boundary ph bit first true
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  exact hp _ (List.getElem_mem i.isLt)

end Tile.Construction.Passes.Delay.StagePrefixBoundary



end

-- source: Tile.Construction.Passes.Delay.StageBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StageBoxes

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Positions

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageNear

/-- A collision belongs to both clipped lists. -/
theorem apart_of_clip (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B)
    (h : NearApart (clip RB m n A) (clip RA (-m) (-n) B) m n) :
    NearApart A B m n := by
  intro q hq r hr heq
  apply h q (List.mem_filter.mpr ⟨hq,?_⟩) r (List.mem_filter.mpr ⟨hr,?_⟩) heq
  · simp only [decide_eq_true_eq]
    rw [heq]
    exact hB r hr
  · simp only [decide_eq_true_eq]
    have hback : Position.translate (pos (32 * -m) (17 * -n) 0) r = q := by
      rw [← heq]
      funext i
      fin_cases i <;> simp [Position.translate_apply,pos] <;> ring
    rw [hback]
    exact hA q hq

theorem reader_rect (b : Bool) : Encloses stationRect (readerPositions b) := by
  unfold Encloses
  cases b <;> decide

theorem store_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (nativeStorePositions p b w) := by
  unfold Encloses
  cases p <;> cases b <;> cases w <;> decide

theorem return_rect (p : Parity) (w : Bool) :
    Encloses stationRect (nativeReturnPositions p w) := by
  unfold Encloses
  cases p <;> cases w <;> decide

theorem guide_rect : Encloses stationRect guidePositions := by
  unfold Encloses
  decide

/-- The station occupies y≤20; the reset segment and head begin at y=8.
This rules out their forward-generation contact without a pair census. -/
theorem station_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_rect b q hr
  · exact store_rect p b w q hs
  · exact return_rect p w q ht
  · exact guide_rect q hg
  · subst q; decide

theorem segment_rect (first : Bool) : Encloses segmentRect (segmentPositions first) := by
  unfold Encloses
  cases first <;> decide

theorem head_rect : Encloses headRect headGeom := by
  unfold Encloses
  decide

/-- Disjoint x intervals suffice at any generation offset. -/
theorem apart_of_x (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B) (hx : RB.xhi < RA.xlo + 32*m) :
    NearApart A B m n := by
  intro q hq r hr heq
  have ha := hA q hq
  have hb := hB r hr
  have he := congrFun heq 0
  simp only [InRect] at ha hb
  simp [Position.translate_apply,pos] at he
  omega

theorem reader_same_head (b : Bool) : NearApart (readerPositions b) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (reader_rect b) head_rect
  unfold NearApart
  cases b <;> decide

theorem store_same_head (p : Parity) (b w : Bool) :
    NearApart (nativeStorePositions p b w) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (store_rect p b w) head_rect
  unfold NearApart
  cases p <;> cases b <;> cases w <;> decide

theorem return_same_head (p : Parity) (w : Bool) :
    NearApart (nativeReturnPositions p w) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (return_rect p w) head_rect
  unfold NearApart
  cases p <;> cases w <;> decide

theorem guide_same_head  : NearApart (guidePositions) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (guide_rect) head_rect
  unfold NearApart
  skip <;> decide

theorem fork_same_head  : NearApart ([pos 31 1 0]) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ ((by unfold Encloses; decide)) head_rect
  unfold NearApart
  skip <;> decide

theorem reader_same_segment (b : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (readerPositions b) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (reader_rect b) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases b <;> cases first <;> decide

theorem store_same_segment (p : Parity) (b w : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (nativeStorePositions p b w) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (store_rect p b w) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases p <;> cases b <;> cases w <;> cases first <;> decide

theorem return_same_segment (p : Parity) (w : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (nativeReturnPositions p w) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (return_rect p w) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases p <;> cases w <;> cases first <;> decide

theorem guide_same_segment  (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (guidePositions) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (guide_rect) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> skip <;> cases first <;> decide

theorem fork_same_segment  (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart ([pos 31 1 0]) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ ((by unfold Encloses; decide))
      (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> skip <;> cases first <;> decide

/-- Same-generation source pieces are separated within one pitch. -/
theorem station_same_segment_apart (p : Parity) (b w first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (stationPositions p b w) (segmentPositions first) m 0 := by
  intro q hq r hr
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with h | h | h | h | h
  · exact reader_same_segment b first m hm q h r hr
  · exact store_same_segment p b w first m hm q h r hr
  · exact return_same_segment p w first m hm q h r hr
  · exact guide_same_segment first m hm q h r hr
  · subst q; exact fork_same_segment first m hm _ (by simp) r hr

/-- The reset head has index at least the station index. -/
theorem station_same_head_apart (p : Parity) (b w : Bool) (m : Int)
    (hm : m = 0 ∨ m = 1) : NearApart (stationPositions p b w) headGeom m 0 := by
  rcases hm with rfl | rfl
  · intro q hq r hr
    simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
    rcases hq with h | h | h | h | h
    · exact reader_same_head b q h r hr
    · exact store_same_head p b w q h r hr
    · exact return_same_head p w q h r hr
    · exact guide_same_head q h r hr
    · subst q; exact fork_same_head _ (by simp) r hr
  · exact apart_of_x _ _ _ _ _ _ (station_rect p b w) head_rect (by decide)

end Tile.Construction.Passes.Delay.StageBoxes



end

-- source: Tile.Construction.Return.CdCoherence
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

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

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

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

end CBP

section FUP

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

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

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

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

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Passes.Delay.ReturnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece)

open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap)

noncomputable section

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

theorem prefixPiece_shift (μ : Mode) (p : Parity) (k : DKey) (x : Int) :
    prefixPiece μ p k x 0 =
      (prefixPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp only [prefixPiece, List.length_map, List.length_finRange]
    exact prefixPoints_length x k
  · intro i hi hj
    have hbase : i < (prefixPoints 31 0 k).length := by
      simpa only [prefixPiece, List.length_map,
        List.length_finRange, prefixPoints_length x k] using hi
    have hpts := prefixPoints_shiftX 31 (x-31) k
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [prefixPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact prefixTile_eq μ p k x
        ⟨i, by simpa only [prefixPoints_length x k] using hbase⟩

theorem lowerPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    lowerPiece μ p k first x 0 =
      (lowerPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece, lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints 31 0 first).length := by
      simpa [lowerPiece, lowerPoints_length] using hi
    have hpts := lowerPoints_shiftX first 31 (x-31)
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [lowerPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact lowerTile_eq μ p k first x
        ⟨i, by simpa only [lowerPoints_length first x] using hbase⟩

theorem westPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) :
    westPiece μ p k x 0 =
      (westPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westPiece]
  · intro i hi hj
    simp only [westPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;> simp [translateMove, pos,
        Position.translate_apply] <;> ring
    · rfl

theorem segmentPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    segmentPiece μ p k first x 0 =
      (segmentPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  simp only [segmentPiece, List.map_append, List.map_singleton]
  rw [lowerPiece_shift, westPiece_shift]
  congr 1
  apply congrArg List.singleton
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove, pos, Position.translate] <;> ring
  · rfl

end

end Tile.Construction.Passes.Delay.ReturnParents



end

-- source: Tile.Construction.Passes.Delay.CrossConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.CrossConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

theorem guide_right_slices :
    ∀ i : Fin 63,
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
      a.1 = 31 → 6 ≤ a.2.1 ∧ 6 ≤ a.2.2 := by
  decide

/-- All high right-boundary cells belong to the actual interior guide.
The reader, native store, and native return lie at x≤7. -/
theorem station_right_slices (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b) (hx : q.1 0 = 31) :
    q.1 = pos 31 1 0 ∨ (6 ≤ q.1 1 ∧ 6 ≤ q.1 2) := by
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hn | hg
    · have hb := Tile.Construction.Passes.Delay.Driver.nativeStation_x_bounds mu p s b q hn
      omega
    · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hg
      subst q
      right
      exact guide_right_slices i hx
  · have he : q = (pos 31 1 0, forkTile mu p s b) := by simpa using hfork
    exact Or.inl (congrArg Prod.fst he)

/-- The actual tail fork lies beyond every station slab except the last;
there its z=5 lies strictly below the guide and its y differs from the fork. -/
theorem station_tail_fork_ne (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (L c : Nat) (hc : c < L)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b) :
    Position.translate (pos (32*(c:Int)) 0 0) q.1 ≠
      pos (32*(L:Int)-1) 8 5 := by
  intro he
  have hg := Tile.Construction.Passes.Delay.Driver.localMoves_geometry mu p s b q hq
  have hx := congrFun he (0 : Fin 3)
  have hy := congrFun he (1 : Fin 3)
  have hz := congrFun he (2 : Fin 3)
  simp [Position.translate_apply,pos] at hx hy hz
  have hcl : (c:Int) < L := by exact_mod_cast hc
  have hright : q.1 0 = 31 := by omega
  rcases station_right_slices mu p s b q hq hright with hf | hh
  · have hfy := congrFun hf (1 : Fin 3)
    simp [pos] at hfy
    omega
  · omega

/-- Existing same-generation source separation extends to arbitrary
column indices by rectangle bounds; only neighboring slabs can meet. -/
theorem station_segment_positions_ne (p : Parity) (b w first : Bool)
    (c j : Nat) (q r : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w)
    (hr : r ∈ segmentPositions first) :
    Position.translate (pos (32*(c:Int)) 0 0) q ≠
      Position.translate (pos (32*(j:Int)) 0 0) r := by
  intro he
  have hqbox := Tile.Construction.Passes.Delay.StageBoxes.station_rect p b w q hq
  have hrbox := Tile.Construction.Passes.Delay.StageBoxes.segment_rect first r hr
  have hx := congrFun he (0 : Fin 3)
  simp [Position.translate_apply,pos] at hx
  simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
    Tile.Construction.Passes.Delay.StageBoxes.stationRect,
    Tile.Construction.Passes.Delay.StageBoxes.segmentRect] at hqbox hrbox
  have hm : (c:Int)-(j:Int) = -1 ∨ (c:Int)-(j:Int) = 0 ∨
      (c:Int)-(j:Int) = 1 := by omega
  apply Tile.Construction.Passes.Delay.StageBoxes.station_same_segment_apart p b w first
    ((c:Int)-(j:Int)) hm q hq r hr
  funext d
  have hd := congrFun he d
  fin_cases d <;> simp [Position.translate_apply,pos] at hd ⊢ <;> omega

/-- Every original station column is separate from the actual reset head
at the left end; only the first slab can reach its rectangle. -/
theorem station_head_positions_ne (p : Parity) (b w : Bool)
    (c : Nat) (q r : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w)
    (hr : r ∈ Tile.Construction.Passes.Delay.StageGeometry.headGeom) :
    Position.translate (pos (32*(c:Int)) 0 0) q ≠ r := by
  intro he
  have hqbox := Tile.Construction.Passes.Delay.StageBoxes.station_rect p b w q hq
  have hrbox := Tile.Construction.Passes.Delay.StageBoxes.head_rect r hr
  have hx := congrFun he (0 : Fin 3)
  simp [Position.translate_apply,pos] at hx
  simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
    Tile.Construction.Passes.Delay.StageBoxes.stationRect,
    Tile.Construction.Passes.Delay.StageBoxes.headRect] at hqbox hrbox
  have hm : (c:Int) = 0 ∨ (c:Int) = 1 := by omega
  apply Tile.Construction.Passes.Delay.StageBoxes.station_same_head_apart p b w (c:Int) hm q hq r hr
  simpa only [mul_zero] using he

theorem station_segment_moves_ne (mu : Mode) (p : Parity)
    (s : DState) (b : Bool) (k : DKey) (first : Bool) (c j : Nat)
    (q r : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b)
    (hr : r ∈ segmentPiece mu p k first (-1+32*((j+1:Nat):Int)) 0) :
    Position.translate (pos (32*(c:Int)) 0 0) q.1 ≠ r.1 := by
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift] at hr
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hr
  subst r
  have hqp : q.1 ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b (delta s b).1 := by
    rw [← Tile.Construction.Passes.Delay.Positions.localMoves_positions mu p s b]
    exact List.mem_map_of_mem hq
  have hvp : v.1 ∈ segmentPositions first := by
    rw [← segmentPiece_positions mu p k first]
    exact List.mem_map_of_mem hv
  have hoff : (-1+32*((j+1:Nat):Int))-31 = 32*(j:Int) := by omega
  simpa only [translateMove,hoff] using
    station_segment_positions_ne p b (delta s b).1 first c j q.1 v.1 hqp hvp

/-- Original return suffix separation, using precisely drop_continuing:
the emitted fork, reversed range of segments, and the actual final head. -/
theorem station_tail_source_ne (mu : Mode) (p : Parity) (s : DState)
    (b : Bool) (k : DKey) (L c : Nat) (hc : c < L)
    (q r : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b)
    (hr : r ∈ (continuingPiece mu p k 0 0 L).drop
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32*(L:Int)-1) 0
          k).length) :
    Position.translate (pos (32*(c:Int)) 0 0) q.1 ≠ r.1 := by
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at hr
  simp only [zero_sub,zero_add,List.mem_append,List.mem_singleton] at hr
  rcases hr with (hf | hs) | hh
  · subst r
    simpa only [sub_eq_add_neg,add_comm] using
      station_tail_fork_ne mu p s b L c hc q hq
  · obtain ⟨j,hj,hrj⟩ := List.mem_flatMap.mp hs
    exact station_segment_moves_ne mu p s b k (decide (j+1=L)) c j q r hq hrj
  · have hqp : q.1 ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b
      (delta s b).1 := by
      rw [← Tile.Construction.Passes.Delay.Positions.localMoves_positions mu p s b]
      exact List.mem_map_of_mem hq
    have hrp : r.1 ∈ Tile.Construction.Passes.Delay.StageGeometry.headGeom := by
      rw [← Tile.Construction.Passes.Delay.StageGeometry.headPiece_positions mu p k
          (nextLaunch mu p k)]
      exact List.mem_map_of_mem hh
    exact station_head_positions_ne p b (delta s b).1 c q.1 r.1 hqp hrp

open Tile.Construction.Passes.Out.OutgoingSource

theorem station_prefix_source_ne (mu : Mode) (p : Parity) (s : DState)
    (b : Bool) (k : DKey) (L c : Nat) (hc : c < L)
    (q r : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b)
    (hr : r ∈ Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece mu p k
        (-1+32*(L:Int)) 0) :
    Position.translate (pos (32*(c:Int)) 0 0) q.1 ≠ r.1 := by
  rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift] at hr
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hr
  subst r
  have hvp : v.1 ∈ Tile.Construction.Passes.Delay.StageGeometry.serialPrefixPositions k := by
    rw [← Tile.Construction.Passes.Delay.StageGeometry.prefixPiece_positions mu p k]
    exact List.mem_map_of_mem hv
  have hb := Tile.Construction.Passes.Delay.StagePrefixBoundary.serial_boundary k v.1 hvp
  simp only [Tile.Construction.Passes.Delay.StagePrefixBoundary.BoundaryRegion] at hb
  intro he
  have hg := Tile.Construction.Passes.Delay.Driver.localMoves_geometry mu p s b q hq
  have hx := congrFun he (0 : Fin 3)
  have hy := congrFun he (1 : Fin 3)
  have hz := congrFun he (2 : Fin 3)
  simp [translateMove,Position.translate_apply,pos] at hx hy hz
  have hcl : (c:Int) < L := by exact_mod_cast hc
  have hqx : q.1 0 = 31 := by omega
  have hvx : v.1 0 = 31 := by omega
  have hh := hb.2 (by omega)
  rcases station_right_slices mu p s b q hq hqx with hf | hhigh
  · have hfy := congrFun hf (1 : Fin 3)
    simp [pos] at hfy
    omega
  · omega

/-- Same-generation station separation from the complete original return,
including its original serial prefix. No new/deposit repair is substituted. -/
theorem station_continuing_source_ne (mu : Mode) (p : Parity) (s : DState)
    (b : Bool) (k : DKey) (L c : Nat) (hc : c < L)
    (q r : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b)
    (hr : r ∈ continuingPiece mu p k 0 0 L) :
    Position.translate (pos (32*(c:Int)) 0 0) q.1 ≠ r.1 := by
  have hsplit : continuingPiece mu p k 0 0 L =
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece mu p k (-1+32*(L:Int)) 0 ++
      (continuingPiece mu p k 0 0 L).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32*(L:Int)-1) 0
            k).length := by
    rw [Tile.Construction.Passes.Delay.Cube.drop_continuing]
    simp only [continuingPiece,zero_sub,zero_add,List.append_assoc]
  rw [hsplit] at hr
  rcases List.mem_append.mp hr with hp | ht
  · exact station_prefix_source_ne mu p s b k L c hc q r hq hp
  · exact station_tail_source_ne mu p s b k L c hc q r hq ht

/-- Every actual station is disjoint from the complete original idle
return, with the original constructor and full installed renderer. -/
theorem station_idle_positions_disjoint (run : DelayRun)
    (c : Fin run.word.bits.length) (phase : Nat) (hk : run.key = .idle phase)
    (turn : Fin 4) :
    List.Disjoint (((SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayIdle run phase hk).moves turn).map Prod.fst) := by
  intro x hx hy
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hx hy
  obtain ⟨q,hq,hqx⟩ := List.mem_map.mp hx
  obtain ⟨r,hr,hrx⟩ := List.mem_map.mp hy
  apply station_continuing_source_ne run.mode run.parity _ _ (.idle phase)
    run.word.bits.length c.val c.isLt q r hq hr
  have he := hqx.trans hrx.symm
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt] at he
  exact he

/-- The idle return is separated from all original station columns. -/
theorem stations_idle_positions_disjoint_proof (run : DelayRun)
    (phase : Nat) (hk : run.key = .idle phase) (turn : Fin 4) :
    List.Disjoint
      (((List.finRange run.word.bits.length).flatMap fun c =>
        (SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayIdle run phase hk).moves turn).map Prod.fst) := by
  intro x hx hy
  rw [List.map_flatMap] at hx
  obtain ⟨c,hc,hxc⟩ := List.mem_flatMap.mp hx
  exact station_idle_positions_disjoint run c phase hk turn hxc hy

namespace RepairedLeft

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment)

open Tile.Construction.Passes.Delay.Control (DState keyOf)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned)

end RepairedLeft

end Tile.Construction.Passes.Delay.CrossConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.CrossConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.Station in
open Tile.Construction.Passes.Delay.StructuralRouteContinuation in
open Tile.Construction.Passes.Delay.SegmentGeometry in
open Tile.Construction.Passes.Out.OutgoingSource in
theorem solution :
    ∀ (run : DelayRun)
    (phase : Nat) (hk : run.key = .idle phase) (turn : Fin 4),
    List.Disjoint
      (((List.finRange run.word.bits.length).flatMap fun c =>
        (SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayIdle run phase hk).moves turn).map Prod.fst) :=
  @Tile.Construction.Passes.Delay.CrossConsistent.stations_idle_positions_disjoint_proof
end
