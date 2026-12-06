-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.ExcursionCompose.reader_store_excursion_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:27:05.495201+00:00
-- url     : https://prove2.me/submissions/d29c3d09-93ce-41fe-84f9-ba0a1e3ded40

import Definitions.hex_9e.hex_e1.Def_Tile_Construction_Passes_Fan_TerminalTail
import Definitions.hex_74.hex_55.Def_Tile_Construction_Passes_Fan_StoreRoute
import Definitions.hex_27.hex_96.Def_Tile_Construction_Passes_Fan_NorthRunReceivers
import Theorems.hex_a0.hex_ab.Thm_Tile_Construction_Passes_Fan_ExcursionReceivers_adjacent_opposite
import Theorems.hex_70.hex_dc.Thm_Tile_Construction_Passes_Fan_ReaderStoreExcursionCompose_reader_store_entry_route
import Theorems.hex_20.hex_2c.Thm_Tile_Construction_Passes_Fan_ExcursionRoute_source_localStep
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Construction.Passes.Fan.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralExcursion

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (p : Parity) (s : State) (b : Bool) :
    (rawStorePiece p s b).map Prod.fst =
      rawStorePositions p b (output s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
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

theorem nativeStore_positions (p : Parity) (s : State) (b : Bool) :
    (nativeStorePiece p s b).map Prod.fst =
      nativeStorePositions p b (output s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (output s b).1) (storeX p)
      (rawStorePiece p s b) (changedStoreTile p s b)
      (storeBridge p s b) rfl

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (p : Parity) (s : State) (b : Bool) :
    (nativeReturnPiece p s b).map Prod.fst =
      nativeReturnPositions p (output s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath p s b).map Prod.fst =
      returnPathPositions p (output s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (output s b).1).length)
        (fun i => let q := returnPoint p (output s b).1 i;
          northShift (sourceStoreY (output s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile p s b)
        (crossesDown p (output s b).1)
        (returnBridge p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

theorem excursion_positions (p : Parity) (s : State) (b : Bool) :
    (excursionPiece p s b).map Prod.fst = excursionPositions (output s b) := by
  simp [excursionPiece, excursionPositions, List.map_map, Function.comp_def]

theorem disjoint_of_all {xs ys : List (Position 3)}
    (h : xs.all (fun q => decide (q ∉ ys)) = true) :
    List.Disjoint xs ys := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ ys := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq
  exact hnot hq'

theorem readerExcursionDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (readerPositions b) (excursionPositions w) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

theorem readerReturnDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (readerPositions b) (nativeReturnPositions p w.1) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

theorem excursion_z_negative (w : Output) :
    ∀ q ∈ excursionPositions w, q 2 < 0 := by
  have h : (excursionPositions w).all (fun q => decide (q 2 < 0)) = true := by
    rcases w with ⟨w₀, w₁, w₃⟩
    cases w₀ <;> cases w₁ <;> cases w₃ <;> decide +kernel
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem store_z_nonneg (p : Parity) (b w : Bool) :
    ∀ q ∈ nativeStorePositions p b w, 0 ≤ q 2 := by
  have h : (nativeStorePositions p b w).all (fun q => decide (0 ≤ q 2)) = true := by
    cases p <;> cases b <;> cases w <;> decide +kernel
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem storeExcursionDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (nativeStorePositions p b w.1) (excursionPositions w) := by
  apply List.disjoint_left.mpr
  intro q hs he
  have hlow := excursion_z_negative w q he
  have hhigh := store_z_nonneg p b w.1 q hs
  omega

theorem storeReturnDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (nativeStorePositions p b w.1) (nativeReturnPositions p w.1) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

end Tile.Construction.Passes.Fan.Positions



end

-- source: Tile.Construction.Passes.Fan.RouteComposition
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.RouteComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

/-- Extra occupied cells preserve a local step when its next position stays vacant. -/
theorem localStep_enlarge (S : System 3 Label) (index : PortIndex 3 Label)
    (A B : Finset (Position 3)) (row : SingletonRow 3 Label)
    (h : LocalStepOK S index A row) (hsub : A ⊆ B) (hfresh : row.next.1 ∉ B) :
    LocalStepOK S index B row := by
  refine ⟨h.1,hfresh,h.2.2.1,?_⟩
  intro d hd
  rcases h.2.2.2 d hd with hb | he
  · exact Or.inl (hsub hb)
  · exact Or.inr he

/-- A disjoint earlier component may be added to every occupied prefix of a route. -/
theorem route_addOccupied (S : System 3 Label) (index : PortIndex 3 Label)
    (A extra : Finset (Position 3)) (moves : List (PhysicalMove 3 Label))
    (h : RouteOK S index A moves)
    (hdis : ∀ m ∈ moves, m.1 ∉ extra) : RouteOK S index (A ∪ extra) moves := by
  induction moves generalizing A with
  | nil => trivial
  | cons a moves ih =>
    cases moves with
    | nil => trivial
    | cons b rest =>
      rcases h with ⟨⟨d,hd⟩,ht⟩
      refine ⟨⟨d,localStep_enlarge S index A (A ∪ extra) _ hd Finset.subset_union_left ?_⟩,?_⟩
      · intro hb
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hd.2.1 hb
        · exact hdis b (by simp) hb
      · have hr := ih (insert a.1 A) ht (fun m hm => hdis m (List.mem_cons_of_mem a hm))
        simpa only [Finset.insert_union] using hr

/-- Two route components share one sentinel, which is consumed only by the second. -/
theorem route_splice (S : System 3 Label) (index : PortIndex 3 Label)
    (A : Finset (Position 3)) (pre : List (PhysicalMove 3 Label))
    (sentinel : PhysicalMove 3 Label) (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (occupiedAfter A pre) (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons b rest =>
      exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

end Tile.Construction.Passes.Fan.RouteComposition



end

-- source: Tile.Construction.Passes.Fan.ExcursionRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The sentinel position is the actual shifted first return vertex. -/
theorem firstReturn_position (p : Parity) (s : State) (b : Bool) :
    (let a := Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p (output s b).1
        (firstReturnIndex p s b)
     northShift (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY (output s b).1)
       (pos a.1 a.2.1 a.2.2)) = pos 3 (storedY (output s b).1) 0 := by
  have h : ∀ (q : Parity) (w : Bool)
      (h : 0 < (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints q w).length),
      (let a := Tile.Construction.Passes.Fan.StructuralReturn.returnPoint q w ⟨0,h⟩
       northShift (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w)
         (pos a.1 a.2.1 a.2.2)) = pos 3 (storedY w) 0 := by
    decide
  exact h p (output s b).1 _

/-- The checked sentinel is a move of the original native return piece. -/
theorem firstReturn_mem_native (p : Parity) (s : State) (b : Bool) :
    (pos 3 (storedY (output s b).1) 0,changedReturnTile p s b (firstReturnIndex p s b)) ∈
      nativeReturnPiece p s b := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨firstReturnIndex p s b,by simp,?_⟩
  split_ifs <;> simp [firstReturn_position]

theorem next_position (w : Output) (i : Fin (excursionPoints w).length) :
    nbr (atPos w i.val) (toward (excursionPoint w i) (successor w i)) = atPos w (i.val + 1) := by
  decide +revert

theorem previous_position (w : Output) (i : Fin (excursionPoints w).length) :
    nbr (atPos w i.val) (toward (excursionPoint w i) (predecessor w i)) =
      if i.val = 0 then pos 2 (storedY w.1) 0 else atPos w (i.val - 1) := by
  by_cases hz : i.val = 0
  · rcases i with ⟨n,hn⟩
    simp only [Fin.val_mk] at hz
    subst n
    rcases w with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide +revert
  · simp only [hz,↓reduceIte]
    let j : Fin (excursionPoints w).length := ⟨i.val - 1,by omega⟩
    have hji : j.val + 1 = i.val := by dsimp [j]; omega
    have hbound : j.val + 1 < (excursionPoints w).length := by omega
    have hidx : (⟨j.val + 1,hbound⟩ : Fin (excursionPoints w).length) = i := Fin.ext hji
    have hn := next_position w j
    rw [hji] at hn
    have hd := Tile.Construction.Passes.Fan.ExcursionReceivers.adjacent_opposite w j hbound
    rw [hidx] at hd
    rw [← hd,← hn,nbr_nbr_opposite]

theorem previous_occupied (w : Output) (i : Fin (excursionPoints w).length) :
    nbr (atPos w i.val) (toward (excursionPoint w i) (predecessor w i)) ∈ occupied w i.val := by
  rw [previous_position]
  by_cases hz : i.val = 0
  · simp [hz,occupied]
  · simp only [hz,↓reduceIte]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i.val - 1,by simp only [Finset.mem_range]; omega,rfl⟩

theorem occupied_succ (w : Output) (n : Nat) :
    occupied w (n + 1) = insert (atPos w n) (occupied w n) := by
  have hr : Finset.range (n + 1) = insert n (Finset.range n) := by
    ext j
    simp only [Finset.mem_range,Finset.mem_insert]
    omega
  simp [occupied,hr,Finset.insert_comm]

/-- Bounded suffix induction retains the final handoff as a checked sentinel. -/
theorem range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (n k : Nat) (hbound : k + n ≤ (excursionPoints (output s b)).length + 1) :
    RouteOK S (canonicalIndex S.tileSet) (occupied (output s b) k)
      ((List.range' k n).map (move p s b)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet) (occupied (output s b) k)
        ⟨move p s b k,out,move p s b (k + 1)⟩) ∧ _
      constructor
      · have hk : k < (excursionPoints (output s b)).length := by omega
        exact ⟨_,source_localStep S hstock hpos p s b ⟨k,hk⟩⟩
      · have hb : k + 1 + (n + 1) ≤ (excursionPoints (output s b)).length + 1 := by omega
        have h := ih (k + 1) hb
        simpa only [occupied_succ,List.range'_succ,List.map_cons,move] using h

/-- Complete excursion route with its native return-entry sentinel checked. -/
theorem excursionPiece_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 2 (storedY (output s b).1) 0}
      (excursionPiece p s b ++
        [(pos 3 (storedY (output s b).1) 0,changedReturnTile p s b (firstReturnIndex p s b))]) := by
  let len := (excursionPoints (output s b)).length
  have h := range_route S hstock hpos p s b (len + 1) 0 (by omega)
  have heq : (List.range' 0 (len + 1)).map (move p s b) =
      excursionPiece p s b ++
        [(pos 3 (storedY (output s b).1) 0,changedReturnTile p s b (firstReturnIndex p s b))] := by
    apply List.ext_getElem
    · simp [excursionPiece,len]
    · intro i h₁ h₂
      by_cases hi : i < len
      · simp [List.getElem_append,excursionPiece,move,atPos,hi,len] at *
      · have he : i = len := by simp at h₁; omega
        subst i
        simp [List.getElem_append,excursionPiece,move,atPos,len]
  simpa only [heq,occupied,Finset.range_zero,Finset.image_empty,Finset.insert_empty] using h

end Tile.Construction.Passes.Fan.ExcursionRoute



end

-- source: Tile.Construction.Passes.Fan.NorthRunReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.NorthRunReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

/-- The source run length ends exactly one row below the terminal. -/
theorem run_end (b w : Bool) :
    sourceStartY b + 1 + (northRunCount b w : Int) = sourceStoreY w := by
  cases b <;> cases w <;> decide

/-- Every run index is below the native insertion threshold. -/
theorem run_below (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    (runPos p b i.val) 1 < sourceStoreY (output s b).1 := by
  change sourceStartY b + 1 + (i.val : Int) < sourceStoreY (output s b).1
  have hi : (i.val : Int) < (northRunCount b (output s b).1 : Int) := by exact_mod_cast i.isLt
  have he := run_end b (output s b).1
  omega

/-- North17 shifts no run-row position. -/
theorem shift_run (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    northShift (sourceStoreY (output s b).1) (runPos p b i.val) = runPos p b i.val := by
  have hn := not_le.mpr (run_below p s b i)
  change pos (storeX p)
    (sourceStartY b + 1 + (i.val : Int) +
      if sourceStoreY (output s b).1 ≤ sourceStartY b + 1 + (i.val : Int) then 1 else 0) 2 = _
  change ¬sourceStoreY (output s b).1 ≤ sourceStartY b + 1 + (i.val : Int) at hn
  simp [hn,runPos]

end Tile.Construction.Passes.Fan.NorthRunReceivers



end

-- source: Tile.Construction.Passes.Fan.ExcursionEntrance
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ExcursionReceivers

open Tile.Construction.Passes.Fan.ExcursionEntranceExclusion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- The source excursion begins immediately below the patched DST. -/
theorem first_point (w : Output) :
    excursionPoint w (firstIndex w) = (2,storedY w.1,-1) := by decide +revert

end Tile.Construction.Passes.Fan.ExcursionEntrance



end

-- source: Tile.Construction.Passes.Fan.StoreRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.NorthRunReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- Start rows lie below every native patch threshold. -/
theorem expand_start (p : Parity) (s : State) (b : Bool) :
    (startMoves p s b).flatMap (expandMove p s b) = startMoves p s b := by
  cases hw : (output s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,storeX,
      sourceStartY,sourceStoreY,pos,hw]

/-- Each run row is below the bridge insertion, retaining its outgoing patch. -/
theorem expand_run (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    expandMove p s b (rawRunMove p s b i) = [nativeRunMove p s b i] := by
  have hb : (rawRunMove p s b i).1 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    have ht := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  change runPos p b i.val ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 at hb
  simp only [expandMove,hb,↓reduceIte,patchMove,rawRunMove,shift_run,nativeRunMove]

/-- Exactly the first terminal occurrence inserts the store bridge. -/
theorem expand_terminal (p : Parity) (s : State) (b : Bool) :
    (if p then oddTerminal p s b else evenTerminal p s b).flatMap (expandMove p s b) =
      storeBridge p s b :: terminalMoves p s b := by
  cases p <;> simp [terminalMoves,evenTerminal,oddTerminal,expandMove,storeX,pos]

/-- Native source grammar split into the previously certified route components. -/
theorem nativeStore_decomposition (p : Parity) (s : State) (b : Bool) :
    nativeStorePiece p s b = startMoves p s b ++
      ((List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b)) ++
      storeBridge p s b :: terminalMoves p s b := by
  change ((startMoves p s b ++
      (List.finRange (northRunCount b (output s b).1)).map (rawRunMove p s b)) ++
      (if p then oddTerminal p s b else evenTerminal p s b)).flatMap (expandMove p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (output s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- The native terminal list is exactly the source rows used by the checked
entry, two interior steps, and bounded suffix route. -/
theorem terminal_decomposition (p : Parity) (s : State) (b : Bool) :
    terminalMoves p s b =
      Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers.terminalMove p s b ::
      Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove p s b ::
      (List.range' 0 (Tile.Construction.Passes.Fan.TerminalTailReceivers.count p + 1)).map
        (Tile.Construction.Passes.Fan.TerminalTail.currentMove p s b) := by
  cases hw : (output s b).1 <;> cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,patchMove,
      Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers.terminalMove,
      Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers.terminalTile,
      Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,
      Tile.Construction.Passes.Fan.TerminalFirstReceivers.rawNextMove,
      Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove,
      Tile.Construction.Passes.Fan.TerminalSecondReceivers.rawNextMove,
      Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
      Tile.Construction.Passes.Fan.TerminalTail.currentMove,
      Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
      Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
      List.range',northShift,changedStoreTile,storeX,sourceStoreY,hw,pos,transitionOf]
  all_goals funext e; simp [tile2]; split_ifs <;> rfl

end Tile.Construction.Passes.Fan.StoreRoute



end

-- source: Tile.Construction.Passes.Fan.StoreExcursionCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreExcursionCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StoreRoute

open Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem terminal_split (p : Parity) (s : State) (b : Bool) :
    terminalMoves p s b = (terminalMoves p s b).dropLast ++ [storeLast p s b] := by
  rw [terminal_decomposition]
  cases p <;> rfl

/-- The source's final patched DST occurs once, at the end of the native store. -/
theorem nativeStore_split (p : Parity) (s : State) (b : Bool) :
    nativeStorePiece p s b =
      (nativeStorePiece p s b).dropLast ++ [storeLast p s b] := by
  let pre := startMoves p s b ++
    (List.finRange (northRunCount b (output s b).1)).map
      (Tile.Construction.Passes.Fan.NorthRunReceivers.nativeRunMove p s b) ++
    storeBridge p s b :: (terminalMoves p s b).dropLast
  have hshape : nativeStorePiece p s b = pre ++ [storeLast p s b] := by
    rw [nativeStore_decomposition,terminal_split]
    simp only [pre,List.append_assoc,List.cons_append]
  rw [hshape]
  simp

end Tile.Construction.Passes.Fan.StoreExcursionCompose



end

-- source: Tile.Construction.Passes.Fan.ExcursionCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Construction.Passes.Fan.ExcursionRoute

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReaderStoreExcursionCompose

open Tile.Construction.Passes.Fan.StoreExcursionCompose

theorem mem_occupiedAfter_iff (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) (q : Position 3) :
    q ∈ occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    rw [show occupiedAfter A (x :: xs) = occupiedAfter (insert x.1 A) xs by rfl]
    rw [ih]
    simp only [List.map_cons,List.mem_cons,Finset.mem_insert]
    tauto

theorem prefix_mem_iff (p : Parity) (s : State) (b : Bool) (q : Position 3) :
    q ∈ prefixOccupied p s b ↔
      q ∈ readerInitial b ∨ q ∈ Tile.Construction.Passes.Fan.Positions.readerPositions b ∨
        q ∈ Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b (output s b).1 := by
  simp only [prefixOccupied,mem_occupiedAfter_iff,List.map_append,List.mem_append]
  have hr : (readerPiece p s b).map Prod.fst =
      Tile.Construction.Passes.Fan.Positions.readerPositions b := rfl
  rw [hr,Tile.Construction.Passes.Fan.Positions.nativeStore_positions]

theorem excursion_negative (w : Output) :
    ∀ q ∈ Tile.Construction.Passes.Fan.Positions.excursionPositions w, q 2 < 0 := by
  have h : (Tile.Construction.Passes.Fan.Positions.excursionPositions w).all
      (fun q => decide (q 2 < 0)) = true := by
    rcases w with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem initial_nonnegative (b : Bool) (q : Position 3)
    (hq : q ∈ readerInitial b) : 0 ≤ q 2 := by
  cases b <;> simp [readerInitial,pos] at hq
  all_goals rcases hq with h | h <;> subst q <;> decide

theorem initial_ne_return (b w : Bool) :
    pos 3 (storedY w) 0 ∉ readerInitial b := by
  cases b <;> cases w <;> decide

theorem firstReturn_mem_positions (p : Parity) (s : State) (b : Bool) :
    pos 3 (storedY (output s b).1) 0 ∈
      Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p (output s b).1 := by
  have hm := firstReturn_mem_native p s b
  have hp := List.mem_map_of_mem (f := Prod.fst) hm
  rw [Tile.Construction.Passes.Fan.Positions.nativeReturn_positions] at hp
  exact hp

theorem excursion_fresh_prefix (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ excursionPiece p s b ++
      [(pos 3 (storedY (output s b).1) 0,
        changedReturnTile p s b (firstReturnIndex p s b))],
      m.1 ∉ prefixOccupied p s b := by
  intro m hm hp
  rw [prefix_mem_iff] at hp
  rcases List.mem_append.mp hm with he | hr
  · have hepos : m.1 ∈ Tile.Construction.Passes.Fan.Positions.excursionPositions (output s b) := by
      rw [← Tile.Construction.Passes.Fan.Positions.excursion_positions]
      exact List.mem_map_of_mem he
    rcases hp with hi | hp
    · have hn := excursion_negative (output s b) m.1 hepos
      have hnn := initial_nonnegative b m.1 hi
      omega
    · rcases hp with hp | hp
      · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.readerExcursionDisjoint
          p b (output s b))) hp hepos
      · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.storeExcursionDisjoint
          p b (output s b))) hp hepos
  · simp only [List.mem_singleton] at hr
    subst m
    rcases hp with hi | hp
    · exact initial_ne_return b (output s b).1 hi
    · rcases hp with hp | hp
      · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.readerReturnDisjoint p
          b (output s b)))
          hp (firstReturn_mem_positions p s b)
      · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.storeReturnDisjoint p b
          (output s b)))
          hp (firstReturn_mem_positions p s b)

theorem storeLast_mem_prefix (p : Parity) (s : State) (b : Bool) :
    (storeLast p s b).1 ∈ prefixOccupied p s b := by
  rw [prefix_mem_iff]
  right
  right
  rw [← Tile.Construction.Passes.Fan.Positions.nativeStore_positions]
  apply List.mem_map_of_mem
  have h := nativeStore_split p s b
  rw [h]
  simp

theorem storeLast_position (p : Parity) (s : State) (b : Bool) :
    (storeLast p s b).1 = pos 2 (storedY (output s b).1) 0 := by
  cases p <;> simp [storeLast,Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
    Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
        Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
    changedStoreTile,storeX,pos,northShift]
  all_goals cases (output s b).1 <;> rfl

/-- Source-order reader, native store, excursion, and first return sentinel. -/
theorem reader_store_excursion_route_proof (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        [(pos 3 (storedY (output s b).1) 0,
          changedReturnTile p s b (firstReturnIndex p s b))]) := by
  let sentinel := entryMove p s b
  let returnSentinel : PhysicalMove 3 Label :=
    (pos 3 (storedY (output s b).1) 0,
      changedReturnTile p s b (firstReturnIndex p s b))
  have hpre := reader_store_entry_route S hstock hpos p s b
  have hbase := excursionPiece_route S hstock hpos p s b
  have hext := route_addOccupied S (canonicalIndex S.tileSet)
    {pos 2 (storedY (output s b).1) 0} (prefixOccupied p s b)
    (excursionPiece p s b ++ [returnSentinel]) hbase
    (by simpa only [returnSentinel] using excursion_fresh_prefix p s b)
  have hsub : {pos 2 (storedY (output s b).1) 0} ⊆ prefixOccupied p s b := by
    have hm := storeLast_mem_prefix p s b
    rw [storeLast_position] at hm
    exact Finset.singleton_subset_iff.mpr hm
  rw [Finset.union_eq_right.mpr hsub] at hext
  have hentry : excursionPiece p s b = sentinel :: (excursionPiece p s b).drop 1 := by
    have hn : 0 < (excursionPiece p s b).length := by
      simpa only [excursionPiece,List.length_map,List.length_finRange] using
        length_pos (output s b)
    have hh : (excursionPiece p s b)[0] = sentinel := by
      simp only [excursionPiece,List.getElem_map,List.getElem_finRange]
      change (pos (excursionPoint (output s b) (firstIndex (output s b))).1
        (excursionPoint (output s b) (firstIndex (output s b))).2.1
        (excursionPoint (output s b) (firstIndex (output s b))).2.2,
        excursionTile p s b (firstIndex (output s b))) = sentinel
      rw [first_point]
      rfl
    cases hl : excursionPiece p s b with
    | nil => simp [hl] at hn
    | cons x xs =>
      have hx : x = sentinel := by simpa [hl] using hh
      subst x
      simp
  rw [hentry] at hext
  have h := route_splice S (canonicalIndex S.tileSet) (readerInitial b)
    (readerPiece p s b ++ nativeStorePiece p s b) sentinel
    ((excursionPiece p s b).drop 1 ++ [returnSentinel])
    (by simpa only [sentinel] using hpre)
    (by simpa only [prefixOccupied,sentinel,List.cons_append,List.append_assoc] using hext)
  have hshape : readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
      [(pos 3 (storedY (output s b).1) 0,
        changedReturnTile p s b (firstReturnIndex p s b))] =
      readerPiece p s b ++
        (nativeStorePiece p s b ++ sentinel ::
          ((excursionPiece p s b).drop 1 ++ [returnSentinel])) := by
    conv => lhs; rw [hentry]
    simp only [returnSentinel,List.append_assoc,List.cons_append]
  rw [hshape]
  exact h

end Tile.Construction.Passes.Fan.ExcursionCompose



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.ExcursionCompose in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.StructuralMachine in
open Tile.Construction.Passes.Fan.StructuralReader in
open Tile.Construction.Passes.Fan.ReaderJoint in
open Tile.Construction.Passes.Fan.Station in
open Tile.Construction.Passes.Fan.StructuralStore in
open Tile.Construction.Passes.Fan.StructuralExcursion in
open Tile.Construction.Passes.Fan.ExcursionEntrance in
open Tile.Construction.Passes.Fan.ExcursionExit in
open Tile.Construction.Passes.Fan.ExcursionRoute in
open Tile.Construction.Passes.Fan.RouteComposition in
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool),
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        [(pos 3 (storedY (output s b).1) 0,
          changedReturnTile p s b (firstReturnIndex p s b))]) :=
  @Tile.Construction.Passes.Fan.ExcursionCompose.reader_store_excursion_route_proof
end
