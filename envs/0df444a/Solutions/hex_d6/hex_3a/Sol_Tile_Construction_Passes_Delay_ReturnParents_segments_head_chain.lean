-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.ReturnParents.segments_head_chain
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:42:19.441801+00:00
-- url     : https://prove2.me/submissions/c2bd1817-95b7-490c-885b-8ce08575d84a

import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_ff.hex_d1.Def_Tile_Construction_Passes_Delay_HeadGeometry
import Definitions.hex_06.hex_b4.Def_Tile_Construction_Passes_Delay_ReturnParents
import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Passes.Delay.IndexedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IndexedRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

theorem rangeOccupied_succ {d : Nat} {Label : Type*}
    (B : Finset (Position d)) (move : Nat → PhysicalMove d Label) (k : Nat) :
    rangeOccupied B move (k+1) = insert (move k).1 (rangeOccupied B move k) := by
  ext q
  simp [rangeOccupied,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro (hB | ⟨j,hj,rfl⟩)
    · exact Or.inr (Or.inl hB)
    · by_cases he : j = k
      · subst j; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j,by omega,rfl⟩)
  · rintro (he | hB | ⟨j,hj,rfl⟩)
    · exact Or.inr ⟨k,by omega,he.symm⟩
    · exact Or.inl hB
    · exact Or.inr ⟨j,by omega,rfl⟩

/-- Consecutive local steps assemble a route at its accumulated prefix cut.
The occupied-set successor law states exactly which current cell is inserted;
no parity, fixed terminal length, or receiver identity enters the induction. -/
theorem indexed_range_route {d : Nat} {Label : Type*} [DecidableEq Label]
    (S : System d Label) (index : PortIndex d Label)
    (move : Nat → PhysicalMove d Label)
    (occupied : Nat → Finset (Position d)) (count : Nat)
    (hsucc : ∀ k, occupied (k+1) = insert (move k).1 (occupied k))
    (hstep : ∀ k, k+1 < count →
      ∃ out, LocalStepOK S index (occupied k) ⟨move k,out,move (k+1)⟩)
    (n k : Nat) (hbound : k+n ≤ count) :
    RouteOK S index (occupied k) ((List.range' k n).map move) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S index (occupied k)
        ⟨move k,out,move (k+1)⟩) ∧ _
      constructor
      · exact hstep k (by omega)
      · have h := ih (k+1) (by omega)
        simpa only [hsucc,List.range'_succ,List.map_cons] using h

end Tile.Construction.Passes.Delay.IndexedRoute



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Delay.West
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.West

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

theorem west_faces (μ : Mode) (p : Parity) (k : DKey) (i : Fin 30) :
    westTile μ p k i xp = some (label μ p k (incoming i)) ∧
    westTile μ p k i xm = some (label μ p k (outgoing i)) := by
  constructor <;> simp [westTile, xp, xm]

theorem west_edge_matches (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin 30) (hi : i.val + 1 < 30) :
    westTile μ p k i xm =
      westTile μ p k ⟨i.val + 1, hi⟩ xp := by
  rw [(west_faces μ p k i).2, (west_faces μ p k ⟨i.val + 1, hi⟩).1]
  simp [incoming, outgoing, hi]

theorem west_last_out (μ : Mode) (p : Parity) (k : DKey) :
    westTile μ p k ⟨29, by omega⟩ xm = some (label μ p k .arrive) := by
  simpa [outgoing] using (west_faces μ p k ⟨29, by omega⟩).2

end Tile.Construction.Passes.Delay.West



end

-- source: Tile.Construction.Passes.Delay.WestReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.WestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West

theorem incomingCode_incoming (i : Fin 30) :
    incomingCode (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming, incomingCode, hi]
  · simp [incoming, incomingCode, hi]
    omega

theorem incoming_injective : Function.Injective incoming := by
  intro i j h
  apply Fin.ext
  have hc := congrArg incomingCode h
  simpa only [incomingCode_incoming] using hc

end Tile.Construction.Passes.Delay.WestReceivers



end

-- source: Tile.Construction.Passes.Delay.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRouteRoles

theorem delayFamily_fibre_union (e : Direction 3)
    (p : GluePort Tile.Construction.Passes.Delay.Core.Label) :
    delayFamily.fibre e p =
      stationFamily.fibre e p ∪ routeFamily.fibre e p := by
  simp only [delayFamily, Tile.Construction.Family.Family.fibre_union]

end Tile.Construction.Passes.Delay.Inventory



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

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Every present serial face is its incoming label, an indexed internal
output, or the declared final output. This holds even before proving that
input and output directions differ. -/
theorem serialTile_face_cases (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) (e : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge finalPort i e = some g) :
    (e = toward (point xs i) (prior xs producer i) ∧
      (if i.val = 0 then incoming else edge (i.val-1)) = g) ∨
    (∃ h : i.val+1 < xs.length,
      e = toward (point xs i) (point xs ⟨i.val+1,h⟩) ∧ edge i.val = g) ∨
    (¬i.val+1 < xs.length ∧ finalPort = some (e,g)) := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · left
    refine ⟨he,?_⟩
    simpa only [serialTile,he,↓reduceIte,Option.some.injEq] using hf
  · simp only [serialTile,he,↓reduceIte] at hf
    by_cases hn : i.val+1 < xs.length
    · simp only [hn,dite_true] at hf
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val+1,hn⟩)
      · right; left
        refine ⟨hn,hd,?_⟩
        simpa only [hd,↓reduceIte,Option.some.injEq] using hf
      · simp only [hd,↓reduceIte] at hf
        contradiction
    · simp only [hn,dite_false] at hf
      cases hfinal : finalPort with
      | none => simp only [hfinal] at hf; contradiction
      | some pair =>
        obtain ⟨d,l⟩ := pair
        by_cases hd : e = d
        · right; right
          refine ⟨hn,?_⟩
          have hg : l = g := by simpa only [hfinal,hd,↓reduceIte,Option.some.injEq] using hf
          simpa only [hd,hg] using hfinal
        · simp only [hfinal,hd,↓reduceIte] at hf
          contradiction

/-- The incoming face is always the source incoming label at zero, and
otherwise the immediately preceding indexed edge. -/
theorem serialTile_incoming_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (prior xs producer i)) =
      some (if i.val = 0 then incoming else edge (i.val-1)) := by
  simp [serialTile]

/-- With distinct ports, the internal output agrees with the source
constructor's outgoing assignment. -/
theorem serialTile_internal_out (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val+1 < xs.length)
    (hno : toward (point xs i) (prior xs producer i) ≠
      toward (point xs i) (point xs ⟨i.val+1,hn⟩)) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (point xs ⟨i.val+1,hn⟩)) = some (edge i.val) := by
  simp [serialTile,hn,hno.symm]

/-- The final outgoing assignment is unmasked when its face differs from
incoming. This is the terminal source-fidelity condition. -/
theorem serialTile_final_out (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : ¬i.val+1 < xs.length) (d : Direction 3) (g : Label)
    (hfinal : finalPort = some (d,g))
    (hno : toward (point xs i) (prior xs producer i) ≠ d) :
    serialTile xs producer incoming edge finalPort i d = some g := by
  simp [serialTile,hn,hfinal,hno.symm]

end Tile.Construction.Passes.Delay.SerialClassifier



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

/-- Incoming and outgoing ports never coincide, including the entry and west boundary. -/
theorem lower_ports_distinct (first : Bool) :
    ∀ i, lowerIncoming first i ≠ lowerOutgoing first i := by
  cases first <;> decide

/-- Every internal edge is a unit lattice move with opposite receiver face. -/
theorem lower_internal_geometry (first : Bool) :
    ∀ i : Fin (lowerPoints 31 0 first).length,
      ∀ h : i.val+1 < (lowerPoints 31 0 first).length,
        nbr (lowerPosition first i) (lowerOutgoing first i) =
          lowerPosition first ⟨i.val+1,h⟩ ∧
        lowerIncoming first ⟨i.val+1,h⟩ = (lowerOutgoing first i).opposite := by
  cases first <;> decide

theorem segmentPiece_positions (μ : Mode) (p : Parity) (k : DKey) (first : Bool) :
    (segmentPiece μ p k first 31 0).map Prod.fst = segmentPositions first := by
  simp [segmentPiece,lowerPiece,westPiece,segmentPositions,lowerPosition,
    List.map_map,Function.comp_def]

/-- The complete segment plus either selected next-piece entry has no repeated site. -/
theorem segment_exit_nodup (first final : Bool) :
    (segmentPositions first ++ [if final then pos (-1) 8 6 else pos (-1) 8 4]).Nodup := by
  cases first <;> cases final <;> decide

end Tile.Construction.Passes.Delay.SegmentGeometry



end

-- source: Tile.Construction.Passes.Delay.StationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

@[simp] theorem north_ne_forbidden (μ : Mode) (port : NorthPort) (w : ForbiddenLabel) :
    Label.north μ port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem guide_ne_forbidden (μ : Mode) (p : Parity) (s : DState)
    (port : GuidePort) (w : ForbiddenLabel) :
    Label.guide μ p s port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem reset_ne_forbidden (μ : Mode) (p : Parity) (k : ResetToken)
    (w : ForbiddenLabel) :
    Label.resetStart μ p k ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

theorem noForbidden_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : ∀ w, g₁ ≠ forbiddenLabel w) (h₂ : ∀ w, g₂ ≠ forbiddenLabel w) :
    NoForbidden (tile2 d₁ g₁ d₂ g₂) := by
  intro e w
  simp only [tile2]
  split_ifs <;> simp_all

theorem noForbidden_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) (μ : Mode) :
    NoForbidden (tile2 d₁ (.north μ g₁) d₂ (.north μ g₂)) := by
  apply noForbidden_tile2
  · intro w; simp
  · intro w; simp

theorem noForbidden_readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : Tile.Construction.Passes.Delay.Reader.Role) : NoForbidden (readerTile μ p s b r) := by
  intro e w
  cases r <;> simp [readerTile] <;> try split_ifs <;> simp_all

theorem noForbidden_readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ readerPiece μ p s b) : NoForbidden x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForbidden_readerTile μ p s b r

theorem noForbidden_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoForbidden (guideTile μ p s i) := by
  intro e w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noForbidden_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoForbidden x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForbidden_guideTile μ p s i

theorem noForbidden_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startTile μ p s b) := by
  cases p <;> exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startSecondTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (bridgeStartTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (northCornerTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoForbidden (northRunTile μ p s b i) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoForbidden x.2 := by
  cases p
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_bridgeStartTile,
      noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .even s b i
    · exact noForbidden_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_startSecondTile,
      noForbidden_bridgeStartTile, noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .odd s b i
    · exact noForbidden_oddTerminal μ .odd s b (a, t) h

theorem noForbidden_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) :
    NoForbidden (changedStoreTile μ p s b q t) := by
  intro e w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoForbidden t := noForbidden_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_north_tile2 _ _ _ _ μ
    · simpa only [hbridge] using noForbidden_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noForbidden_changedStoreTile μ p s b q t ht

theorem noForbidden_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (returnTile μ p s b i) := by
  intro e w
  simp only [returnTile]
  split_ifs <;> simp

theorem noForbidden_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (changedReturnTile μ p s b i) := by
  intro e w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForbidden_returnTile μ p s b i e w

theorem noForbidden_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) : NoForbidden (changedLoTile μ p s b q t) := by
  intro e w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_changedReturnTile μ p s b i
    · exact noForbidden_north_tile2 _ _ _ _ μ
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForbidden_changedReturnTile μ p s b i

theorem noForbidden_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForbidden_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoForbidden t := by
      cases p
      · exact noForbidden_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noForbidden_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noForbidden_changedLoTile μ p s b q t ht

theorem noForbidden_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (forkTile μ p s b) := by
  intro e w
  simp only [forkTile]
  split_ifs <;> simp_all

theorem noForbidden_nativeStationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStationPiece μ p s b) : NoForbidden x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  · rcases List.mem_append.mp hfront with hreader | hstore
    · exact noForbidden_readerPiece μ p s b x hreader
    · exact noForbidden_nativeStorePiece μ p s b x hstore
  · exact noForbidden_nativeReturnPiece μ p s b x hreturn

theorem noForbidden_stationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ p s b) : NoForbidden x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact noForbidden_nativeStationPiece μ p s b x hnative
    · exact noForbidden_guidePiece μ p (delta s b).2 x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noForbidden_forkTile μ p s b

theorem stationFamily_noForbidden (e : Direction 3)
    (w : ForbiddenLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (forbiddenLabel w) := by
  obtain ⟨μ,p,s,b,q,hmem⟩ := (mem_stationFamily_stock_iff t).mp ht
  exact noForbidden_stationPiece μ p s b (q,t) hmem e w

end Tile.Construction.Passes.Delay.StationExclusion



end

-- source: Tile.Construction.Passes.Delay.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

theorem stationFamily_noWest (e : Direction 3)
    (w : Tile.Construction.Passes.Delay.West.WestLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.west w) := by
  exact Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden e (.west w) t ht

/-- Route labels occur only in reset-route tiles, never in a station tile. -/
theorem stationFamily_noRoute (e : Direction 3) (μ : Mode) (p : Parity)
    (k : DKey) (port : RoutePort) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.route μ p k port) := by
  exact Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden e
      (.route μ p k port) t ht

end Tile.Construction.Passes.Delay.StructuralWestExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.West

open Tile.Construction.Passes.Delay.WestReceivers

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Construction.Passes.Delay.Inventory

theorem incoming_ne_arrive (i : Fin 30) : incoming i ≠ .arrive := by
  intro h
  have hc : i.val = 30 := by
    calc
      i.val = incomingCode (incoming i) := (incomingCode_incoming i).symm
      _ = incomingCode .arrive := congrArg incomingCode h
      _ = 30 := rfl
  exact (Nat.ne_of_lt i.isLt) hc

theorem role_receiver_west_or_middle (μ μ' : Mode) (p p' : Parity)
    (k k' : DKey) (port : WestPort) (r : Role k')
    (hface : roleTile μ' p' k' r xp =
      some (.west (label μ p k port))) :
    (∃ (h : continuing k' = true) (j : Fin 30), r = .west h j) ∨
      (∃ h : continuing k' = true, r = .middleFork h) := by
  cases r with
  | west h j => exact Or.inl ⟨h,j,rfl⟩
  | «prefix» j =>
      have h := serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
        (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
        (prefixFinal μ' p' k') j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; cases k' <;> simp [prefixEdge])
        (by
          intro d l hf hd
          cases k' with
          | idle phase =>
              simp [prefixFinal] at hf
              cases hf
              subst l
              simp
          | deposit phase bit first final =>
              cases final <;> simp [prefixFinal] at hf <;>
                cases hf <;> subst l <;> simp
          | dormant => simp [prefixFinal] at hf)
      exact False.elim (h hface)
  | tailFork h => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | lowerFirst h j =>
      have hn := serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
        (.route μ' p' k' (.lowerStart true))
        (fun n => .route μ' p' k' (.lowerEdge true n))
        (some (xm, .west (label μ' p' k' .entrance))) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
      exact False.elim (hn hface)
  | lowerMiddle h j =>
      have hn := serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
        (.route μ' p' k' (.lowerStart false))
        (fun n => .route μ' p' k' (.lowerEdge false n))
        (some (xm, .west (label μ' p' k' .entrance))) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
      exact False.elim (hn hface)
  | middleFork h => exact Or.inr ⟨h,rfl⟩
  | head h j =>
      have hn := serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
        (.route μ' p' k' .upperStart)
        (fun n => .route μ' p' k' (.headEdge n))
        (some (zp, nextLaunch μ' p' k')) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,zp] using hd))
      exact False.elim (hn hface)

theorem role_receiver_west (μ μ' : Mode) (p p' : Parity)
    (k k' : DKey) (i : Fin 30) (r : Role k')
    (hface : roleTile μ' p' k' r xp =
      some (.west (label μ p k (incoming i)))) :
    ∃ (h : continuing k' = true) (j : Fin 30), r = .west h j := by
  obtain hwest | ⟨h,hr⟩ := role_receiver_west_or_middle μ μ' p p' k k' (incoming i) r hface
  · exact hwest
  · subst r
    simp [roleTile,middleForkTile,xp,xm,zm,zp] at hface
    have hp : incoming i = .arrive := (congrArg WestLabel.port hface).symm
    exact False.elim (incoming_ne_arrive i hp)

theorem routeFamily_west_fibre (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    routeFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming i)))) =
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile μ' p' (keyOf s'.val) r = t at hr
    rw [← hr] at hface ⊢
    obtain ⟨h,j,hrole⟩ := role_receiver_west μ μ' p p'
      (keyOf s) (keyOf s'.val) i r hface
    subst r
    have hwest : label μ' p' (keyOf s'.val) (incoming j) =
        label μ p (keyOf s) (incoming i) := by
      simpa only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile,
        (west_faces μ' p' (keyOf s'.val) j).1, Option.map_some,
        Option.some.injEq, Tile.Construction.Passes.Delay.Core.Label.west.injEq] using hface
    have hμ : μ' = μ := congrArg WestLabel.mode hwest
    have hp : p' = p := congrArg WestLabel.parity hwest
    have hk : keyOf s'.val = keyOf s := congrArg WestLabel.key hwest
    have hj : j = i := incoming_injective (congrArg WestLabel.port hwest)
    subst μ'; subst p'; subst j
    change Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s'.val)
        i ∈
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i}
    simp [hk]
  · intro ht
    have ht' : t = Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s)
        i := by
      simpa using ht
    subst t
    have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [continuing, DKey.live]
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeFamily
      (⟨(μ,p,⟨s,hlive⟩),.west hs i⟩),
      by simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile,
        (west_faces μ p (keyOf s) i).1, Option.map_some]⟩

theorem delayFamily_west_fibre (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    delayFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming i)))) =
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i} := by
  have hstation : stationFamily.fibre xp
      (some (.west (label μ p (keyOf s) (incoming i)))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨hstock,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    exact stationFamily_noWest xp (label μ p (keyOf s) (incoming i)) t hstock hface
  rw [delayFamily_fibre_union, hstation,
    routeFamily_west_fibre μ p s i hs]
  simp

end Tile.Construction.Passes.Delay.StructuralWestJoint



end

-- source: Tile.Construction.Passes.Delay.SegmentReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.SegmentGeometry

/-- An indexed lower label occurs only as the preceding input or current
output of the same keyed lower path. The statement covers both lower shapes. -/
theorem lowerEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (i : Nat)
    (j : Fin (lowerPoints 31 0 first').length) (e : Direction 3)
    (hf : lowerTile μ' p' k' first' 31 0 j e =
      some (.route μ p k (.lowerEdge first i))) :
    μ' = μ ∧ p' = p ∧ k' = k ∧ first' = first ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = lowerIncoming first' j) ∨
       (j.val+1 < (lowerPoints 31 0 first').length ∧ j.val = i ∧
        e = lowerOutgoing first' j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (lowerPoints 31 0 first') (31,8,5)
    (.route μ' p' k' (.lowerStart first'))
    (fun n => .route μ' p' k' (.lowerEdge first' n))
    (some (xm, .west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j e
    (.route μ p k (.lowerEdge first i)) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · simp [hz] at hg
    · simp only [hz,↓reduceIte,Label.route.injEq,RoutePort.lowerEdge.injEq] at hg
      obtain ⟨hμ,hp,hk,hfirst,hi⟩ := hg
      exact ⟨hμ,hp,hk,hfirst,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    simp only [Label.route.injEq,RoutePort.lowerEdge.injEq] at hg
    obtain ⟨hμ,hp,hk,hfirst,hi⟩ := hg
    exact ⟨hμ,hp,hk,hfirst,Or.inr ⟨hn,hi,by simpa [lowerOutgoing,hn] using he⟩⟩
  · simp at hfinal

/-- At the receiving face of an internal edge, the emitting source index
is impossible; the source tile must be the next cell of this exact path. -/
theorem lowerEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length)
    (j : Fin (lowerPoints 31 0 first').length)
    (hf : lowerTile μ' p' k' first' 31 0 j (lowerOutgoing first i).opposite =
      some (.route μ p k (.lowerEdge first i.val))) :
    lowerTile μ' p' k' first' 31 0 j =
      lowerTile μ p k first 31 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hfirst,hin | hout⟩ :=
    lowerEdge_face_source μ μ' p p' k k' first first' i.val j _ hf
  · subst μ'; subst p'; subst k'; subst first'
    have hj : j = ⟨i.val+1,hi⟩ := by
      apply Fin.ext
      change j.val = i.val+1
      omega
    subst j
    rfl
  · subst μ'; subst p'; subst k'; subst first'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- All other route roles are excluded by source label constructors. -/
theorem role_lowerEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) (r : Role k')
    (hf : roleTile μ' p' k' r (lowerOutgoing first i).opposite =
      some (.route μ p k (.lowerEdge first i.val))) :
    roleTile μ' p' k' r = lowerTile μ p k first 31 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | lowerFirst h j => exact lowerEdge_receiver_eq μ μ' p p' k k' first true i hi j hf
  | lowerMiddle h j => exact lowerEdge_receiver_eq μ μ' p p' k k' first false i hi j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
      (prefixFinal μ' p' k') j (.route μ p k (.lowerEdge first i.val))
      (lowerOutgoing first i).opposite (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> simp_all
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> simp_all
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> simp_all
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k (.lowerEdge first i.val))
      (lowerOutgoing first i).opposite (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd
    cases hfinal
    simp [nextLaunch]

/-- Lift source-role uniqueness and station exclusion to the joint family.
The positive member must be an actual route-family tile, not an arbitrary key. -/
theorem delayFamily_fibre_singleton (e : Direction 3) (g : Label)
    (target : PhysicalTile 3 Label)
    (hstation : ∀ t ∈ stationFamily.stock, t e ≠ some g)
    (hrole : ∀ (μ : Mode) (p : Parity) (k : DKey) (r : Role k),
      roleTile μ p k r e = some g → roleTile μ p k r = target)
    (hmem : target ∈ routeFamily.stock) (hface : target e = some g) :
    delayFamily.fibre e (some g) = {target} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    rw [mem_delayFamily_stock_iff] at ht
    rcases ht with ht | ht
    · exact False.elim (hstation t ht hf)
    · obtain ⟨⟨⟨μ,p,s⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile μ p (keyOf s.val) r = t at hr
      rw [← hr] at hf ⊢
      simpa only [Finset.mem_singleton] using hrole μ p (keyOf s.val) r hf
  · intro ht
    have heq : t = target := by simpa using ht
    subst t
    exact ⟨(mem_delayFamily_stock_iff _).mpr (Or.inr hmem),hface⟩

/-- The entire operational family has exactly the next source lower tile
at an internal receiving face; station exclusion is consumed here. -/
theorem delayFamily_lowerEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) :
    delayFamily.fibre (lowerOutgoing first i).opposite
      (some (.route μ p (keyOf s) (.lowerEdge first i.val))) =
      {lowerTile μ p (keyOf s) first 31 0 ⟨i.val+1,hi⟩} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute _ μ p (keyOf s) (.lowerEdge first i.val) t ht
  · intro μ' p' k' r hf
    exact role_lowerEdge_receiver_eq μ μ' p p' (keyOf s) k' first i hi r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    cases first
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerMiddle hs ⟨i.val+1,hi⟩⟩
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerFirst hs ⟨i.val+1,hi⟩⟩
  · rw [← (lower_internal_geometry first i hi).2]
    simpa [lowerTile,lowerIncoming,Tile.Construction.Passes.Delay.West.label] using
        serialTile_incoming_face
      (lowerPoints 31 0 first) (31,8,5)
      (.route μ p (keyOf s) (.lowerStart first))
      (fun n => .route μ p (keyOf s) (.lowerEdge first n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance)))
          ⟨i.val+1,hi⟩

/-- The last west tile is received by the keyed middle fork. The generic
west classifier simultaneously excludes every serial source role. -/
theorem delayFamily_west_arrive_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre xp
      (some (.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive))) =
      {middleForkTile μ p (keyOf s)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noWest xp _ t ht
  · intro μ' p' k' r hf
    obtain ⟨h,j,hr⟩ | ⟨h,hr⟩ :=
      Tile.Construction.Passes.Delay.StructuralWestJoint.role_receiver_west_or_middle μ μ' p p'
          (keyOf s) k' .arrive r hf
    · subst r
      have hw : Tile.Construction.Passes.Delay.West.label μ' p' k'
          (Tile.Construction.Passes.Delay.West.incoming j) =
          Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive := by
        simpa only [roleTile,westTile,(Tile.Construction.Passes.Delay.West.west_faces μ' p' k' j).1,
          Option.map_some,Option.some.injEq,Label.west.injEq] using hf
      exact False.elim (Tile.Construction.Passes.Delay.StructuralWestJoint.incoming_ne_arrive j
        (congrArg Tile.Construction.Passes.Delay.West.WestLabel.port hw))
    · subst r
      have hw : Tile.Construction.Passes.Delay.West.label μ' p' k' .arrive =
          Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive := by
        simpa [roleTile,middleForkTile,xp,xm,zm,zp,Tile.Construction.Passes.Delay.West.label] using
            hf
      have hμ : μ' = μ := congrArg Tile.Construction.Passes.Delay.West.WestLabel.mode hw
      have hp : p' = p := congrArg Tile.Construction.Passes.Delay.West.WestLabel.parity hw
      have hk : k' = keyOf s := congrArg Tile.Construction.Passes.Delay.West.WestLabel.key hw
      subst μ'; subst p'
      simpa only [roleTile,hk]
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily ⟨(μ,p,⟨s,hlive⟩),.middleFork hs⟩
  · simp [middleForkTile,xp,xm,zm,zp,Tile.Construction.Passes.Delay.West.label]

end Tile.Construction.Passes.Delay.SegmentReceivers



end

-- source: Tile.Construction.Passes.Delay.SegmentRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory

/-- The source no-reversal certificate ensures the outgoing assignment is
not masked by the serial constructor's incoming-face test. -/
theorem lower_output_face (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) :
    (lowerMove μ p k first i).2 (lowerOutgoing first i) =
      some (.route μ p k (.lowerEdge first i.val)) := by
  simp only [lowerMove,lowerTile,lowerOutgoing,hi,dite_true]
  apply Tile.Construction.Passes.Delay.SerialClassifier.serialTile_internal_out
  simpa [lowerIncoming,lowerOutgoing,hi] using lower_ports_distinct first i

/-- The final source edge to the west chain is also free of input clobber. -/
theorem lower_final_output (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length)
    (hi : ¬i.val+1 < (lowerPoints 31 0 first).length) :
    (lowerMove μ p k first i).2 xm =
      some (.west (Tile.Construction.Passes.Delay.West.label μ p k .entrance)) := by
  simp only [lowerMove,lowerTile,Tile.Construction.Passes.Delay.West.label]
  apply Tile.Construction.Passes.Delay.SerialClassifier.serialTile_final_out _ _ _ _ _ i hi xm _ rfl
  simpa [lowerIncoming,lowerOutgoing,hi] using lower_ports_distinct first i

theorem lower_other_empty (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) (e : Direction 3)
    (hin : e ≠ lowerIncoming first i) (hout : e ≠ lowerOutgoing first i) :
    (lowerMove μ p k first i).2 e = none := by
  simp only [lowerIncoming] at hin
  by_cases hi : i.val+1 < (lowerPoints 31 0 first).length
  · simp only [lowerOutgoing,hi,dite_true] at hout
    simp [lowerMove,lowerTile,serialTile,hi,hin,hout]
  · simp only [lowerOutgoing,hi,dite_false] at hout
    simp [lowerMove,lowerTile,serialTile,hi,hin,hout]

end Tile.Construction.Passes.Delay.SegmentRoute



end

-- source: Tile.Construction.Passes.Delay.SegmentStarts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentStarts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- A glue excluded from every internal and final output can occur only
at serial index zero, as the declared incoming label. -/
theorem serial_start_source (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (j : Fin xs.length) (e : Direction 3) (g : Label)
    (hedge : ∀ n, edge n ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g)
    (hf : serialTile xs producer incoming edge finalPort j e = some g) :
    j.val = 0 ∧ incoming = g := by
  obtain ⟨he,hg⟩ | ⟨hn,he,hg⟩ | ⟨hn,hg⟩ :=
    serialTile_face_cases xs producer incoming edge finalPort j e g hf
  · by_cases hz : j.val = 0
    · exact ⟨hz,by simpa only [hz,↓reduceIte] using hg⟩
    · exact False.elim (hedge _ (by simpa only [hz,↓reduceIte] using hg))
  · exact False.elim (hedge _ hg)
  · exact False.elim (hfinal e g hg rfl)

theorem lowerStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (j : Fin (lowerPoints 31 0 first').length)
    (hf : lowerTile μ' p' k' first' 31 0 j zp =
      some (.route μ p k (.lowerStart first))) :
    lowerTile μ' p' k' first' 31 0 j = lowerTile μ p k first 31 0 (lowerZero first) := by
  obtain ⟨hj,hg⟩ := serial_start_source (lowerPoints 31 0 first') (31,8,5)
    (.route μ' p' k' (.lowerStart first'))
    (fun n => .route μ' p' k' (.lowerEdge first' n))
    (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j zp
    (.route μ p k (.lowerStart first)) (by intro n; simp)
    (by intro d l h; cases h; simp) hf
  simp only [Label.route.injEq,RoutePort.lowerStart.injEq] at hg
  obtain ⟨hμ,hp,hk,hfirst⟩ := hg
  subst μ'; subst p'; subst k'; subst first'
  have hidx : j = lowerZero first := Fin.ext hj
  subst j
  rfl

/-- Only the lower source's zero index receives a lowerStart glue on zp. -/
theorem role_lowerStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (r : Role k')
    (hf : roleTile μ' p' k' r zp = some (.route μ p k (.lowerStart first))) :
    roleTile μ' p' k' r = lowerTile μ p k first 31 0 (lowerZero first) := by
  cases r with
  | lowerFirst h j => exact lowerStart_receiver_eq μ μ' p p' k k' first true j hf
  | lowerMiddle h j => exact lowerStart_receiver_eq μ μ' p p' k k' first false j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k') (prefixFinal μ' p' k') j
      (.route μ p k (.lowerStart first)) zp (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h => simp [roleTile,tailForkTile,zp,xp,zm] at hf
  | middleFork h => simp [roleTile,middleForkTile,zp,xp,zm] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,zp,xp,xm] at hf
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k (.lowerStart first)) zp
      (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd
    cases hfinal
    simp [nextLaunch]

theorem delayFamily_lowerStart_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (first : Bool) :
    delayFamily.fibre zp (some (.route μ p (keyOf s) (.lowerStart first))) =
      {lowerTile μ p (keyOf s) first 31 0 (lowerZero first)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute zp μ p (keyOf s) (.lowerStart first) t ht
  · intro μ' p' k' r hf
    exact role_lowerStart_receiver_eq μ μ' p p' (keyOf s) k' first r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    cases first
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerMiddle hs (lowerZero false)⟩
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerFirst hs (lowerZero true)⟩
  · have hin : lowerIncoming first (lowerZero first) = zp := by cases first <;> decide
    rw [← hin]
    simpa [lowerTile,lowerIncoming,lowerZero,Tile.Construction.Passes.Delay.West.label] using
      serialTile_incoming_face (lowerPoints 31 0 first) (31,8,5)
        (.route μ p (keyOf s) (.lowerStart first))
        (fun n => .route μ p (keyOf s) (.lowerEdge first n))
        (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance)))
            (lowerZero first)

/-- Both lower shapes exclude the upper-start glue by keyed port tags. -/
theorem lower_ne_upperStart (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (j : Fin (lowerPoints 31 0 first).length) :
    lowerTile μ' p' k' first 31 0 j zm ≠ some (.route μ p k .upperStart) := by
  apply serialTile_ne_face (lowerPoints 31 0 first) (31,8,5)
    (.route μ' p' k' (.lowerStart first))
    (fun n => .route μ' p' k' (.lowerEdge first n))
    (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
    (.route μ p k .upperStart) zm (by simp) (by intro n; simp)
  intro d l h hd
  cases h
  simp

/-- Only head zero receives the final fork's upper-start glue on zm. -/
theorem role_upperStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (r : Role k')
    (hf : roleTile μ' p' k' r zm = some (.route μ p k .upperStart)) :
    roleTile μ' p' k' r = headTile μ p k (nextLaunch μ p k) (-1) 0 headZero := by
  cases r with
  | lowerFirst h j => exact False.elim (lower_ne_upperStart μ μ' p p' k k' true j hf)
  | lowerMiddle h j => exact False.elim (lower_ne_upperStart μ μ' p p' k k' false j hf)
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k') (prefixFinal μ' p' k') j
      (.route μ p k .upperStart) zm (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h => simp [roleTile,tailForkTile,zp,xp,zm] at hf
  | middleFork h => simp [roleTile,middleForkTile,zp,xp,zm] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,zm,xp,xm] at hf
  | head h j =>
    obtain ⟨hj,hg⟩ := serial_start_source (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j zm (.route μ p k .upperStart)
      (by intro n; simp) (by intro d l h; cases h; simp [nextLaunch]) hf
    simp only [Label.route.injEq] at hg
    obtain ⟨hμ,hp,hk,hport⟩ := hg
    subst μ'; subst p'; subst k'
    have hidx : j = headZero := Fin.ext hj
    subst j
    rfl

theorem delayFamily_upperStart_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre zm (some (.route μ p (keyOf s) .upperStart)) =
      {headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 headZero} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute zm μ p (keyOf s) .upperStart t ht
  · intro μ' p' k' r hf
    exact role_upperStart_receiver_eq μ μ' p p' (keyOf s) k' r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.head hs headZero⟩
  · have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point (headPoints (-1) 0) headZero)
        (prior (headPoints (-1) 0) (-1,8,5) headZero) = zm := by decide
    rw [← hin]
    simpa [headTile,headZero] using serialTile_incoming_face
      (headPoints (-1) 0) (-1,8,5) (.route μ p (keyOf s) .upperStart)
      (fun n => .route μ p (keyOf s) (.headEdge n))
      (some (zp,nextLaunch μ p (keyOf s))) headZero

end Tile.Construction.Passes.Delay.SegmentStarts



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

theorem headPiece_positions (μ : Mode) (p : Parity) (k : DKey)
    (next : Tile.Construction.Passes.Delay.Core.Label) :
    (headPiece μ p k next (-1) 0).map Prod.fst = headGeom := by
  simp [headPiece,headGeom,pointPosition,List.map_map,Function.comp_def]

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.SegmentIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts

theorem sourceMoves_length (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    (sourceMoves μ p s first final).length = 79 := by
  simp [sourceMoves,segmentPiece,lowerPiece,westPiece,lower_length]

/-- The induction enumerates precisely the source list, including its exit. -/
theorem sourceMoves_eq_range (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMoves μ p s first final = (List.range 79).map (sourceMove μ p s first final) := by
  apply List.ext_getElem
  · simp [sourceMoves_length]
  · intro n hn hm
    simp only [List.getElem_map,List.getElem_range]
    simp [sourceMove,List.getElem?_eq_getElem,hn]

theorem map_getD {α β : Type*} (f : α → β) (xs : List α) (n : Nat) (d : α) :
    f ((xs[n]?).getD d) = (((xs.map f)[n]?).getD (f d)) := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem sourceMove_position (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) :
    (sourceMove μ p s first final n).1 = segmentPosition first final n := by
  unfold sourceMove
  rw [map_getD Prod.fst]
  simp only [sourceMoves,List.map_append,segmentPiece_positions,List.map_singleton]
  cases final <;> rfl

/-- Source-index lookup for all lower cells at once. -/
theorem sourceMove_lower (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    sourceMove μ p s first final i.val = lowerMove μ p (keyOf s) first i := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,List.finRange,List.getElem?_ofFn,i.isLt,lowerMove,lowerPosition]

theorem sourceMove_west (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (i : Fin 30) :
    sourceMove μ p s first final (47+i.val) =
      (pos (29-(i.val : Int)) 8 5,westTile μ p (keyOf s) i) := by
  have h47 : ¬47+i.val < 47 := by omega
  have h77 : 47+i.val < 77 := by omega
  have h78 : 47+i.val < 78 := by omega
  have hlow : (lowerPiece μ p (keyOf s) first 31 0).length = 47 := by
    simp [lowerPiece,lower_length]
  have hwest : (westPiece μ p (keyOf s) 31 0).length = 30 := by simp [westPiece]
  simp only [sourceMove,sourceMoves,segmentPiece,List.getElem?_append,
    List.length_append,List.length_cons,List.length_nil,hlow,hwest]
  simp only [show 47+30+1 = 78 by decide,show 47+30 = 77 by decide,
    h78,h77,h47,↓reduceIte,Nat.add_sub_cancel_left]
  simp only [westPiece,List.getElem?_map,List.finRange,List.getElem?_ofFn,
    i.isLt,↓reduceDIte,Option.map_some,Option.getD_some]
  rfl

theorem sourceMove_fork (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMove μ p s first final 77 = (pos (-1) 8 5,middleForkTile μ p (keyOf s)) := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,lower_length]

theorem sourceMove_exit (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMove μ p s first final 78 = segmentExitMove μ p s final := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,lower_length]

/-- The exact source list and selected exit inherit the coordinate Nodup
certificate; no separate abstract position list is supplied by the caller. -/
theorem sourceMoves_nodup (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    ((sourceMoves μ p s first final).map Prod.fst).Nodup := by
  simp only [sourceMoves,List.map_append,segmentPiece_positions,List.map_singleton]
  have he : (segmentExitMove μ p s final).1 =
      (if final then pos (-1) 8 6 else pos (-1) 8 4) := by cases final <;> rfl
  rw [he]
  exact segment_exit_nodup first final

/-- Distinct valid indices cannot collide in the actual source route. -/
theorem sourceMove_position_injective (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (i j : Nat) (hi : i < 79) (hj : j < 79)
    (heq : (sourceMove μ p s first final i).1 = (sourceMove μ p s first final j).1) :
    i = j := by
  have hi' : i < (sourceMoves μ p s first final).length := by simpa [sourceMoves_length] using hi
  have hj' : j < (sourceMoves μ p s first final).length := by simpa [sourceMoves_length] using hj
  simp only [sourceMove,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj',Option.getD_some]
      at heq
  have hnodup := sourceMoves_nodup μ p s first final
  apply (hnodup.getElem_inj_iff (hi := by simpa only [List.length_map] using hi')
    (hj := by simpa only [List.length_map] using hj')).mp
  rw [List.getElem_map,List.getElem_map]
  exact heq

end Tile.Construction.Passes.Delay.SegmentIndexed



end

-- source: Tile.Construction.Passes.Delay.HeadGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

/-- The source incoming and outgoing assignments never mask one another. -/
theorem head_ports_distinct : ∀ i, headIncoming i ≠ headOutgoing i := by decide

/-- Every internal source edge reaches the next head cell on its receiving face. -/
theorem head_internal_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    ∀ h : i.val+1 < (headPoints (-1) 0).length,
      nbr (headPosition i) (headOutgoing i) = headPosition ⟨i.val+1,h⟩ ∧
      headIncoming ⟨i.val+1,h⟩ = (headOutgoing i).opposite := by decide

/-- An incoming neighbor is exactly the declared parent or predecessor. -/
theorem head_predecessor_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    (i.val = 0 → nbr (headPosition i) (headIncoming i) = pos (-1) 8 5) ∧
    (∀ h : 0 < i.val,
      nbr (headPosition i) (headIncoming i) = headPosition ⟨i.val-1,by omega⟩) := by decide

/-- The final source cell exposes the reader directly above it. -/
theorem head_final_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    ¬i.val+1 < (headPoints (-1) 0).length →
      headPosition i = pos (-1) 18 0 ∧ headOutgoing i = zp ∧
      nbr (headPosition i) (headOutgoing i) = pos (-1) 18 1 := by decide

/-- The head plus the next-generation LU has no repeated position. -/
theorem head_exit_nodup : (headGeom ++ [pos (-1) 18 1]).Nodup := by decide

end Tile.Construction.Passes.Delay.HeadGeometry



end

-- source: Tile.Construction.Passes.Delay.SegmentIndexedGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentIndexedGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentIndexed

theorem segmentPosition_eq (first final : Bool) (n : Nat) (hn : n < 79) :
    segmentPosition first final n = indexedPosition first final n := by
  -- Projection is independent of control; instantiate the universal source
  -- lookup theorem once, then discard its tile component.
  rw [← sourceMove_position .D .even Tile.Construction.Passes.Delay.Control.initial first final n]
  by_cases hl : n < (lowerPoints 31 0 first).length
  · rw [sourceMove_lower .D .even Tile.Construction.Passes.Delay.Control.initial first final ⟨n,hl⟩]
    simp only [Tile.Construction.Passes.Delay.SegmentRoute.lowerMove,indexedPosition,hl,dite_true]
  · have hn47 : ¬n < 47 := by simpa only [lower_length] using hl
    by_cases hw : n < 77
    · have hi : n-47 < 30 := by omega
      have he : 47+(n-47) = n := by omega
      have hlookup := sourceMove_west .D .even Tile.Construction.Passes.Delay.Control.initial first
          final ⟨n-47,hi⟩
      simp only [he] at hlookup
      rw [hlookup]
      simp only [indexedPosition,hl,dite_false,hw,ite_true]
    · have hc : n = 77 ∨ n = 78 := by omega
      rcases hc with rfl | rfl
      · rw [sourceMove_fork]
        simp [indexedPosition,lower_length]
      · rw [sourceMove_exit]
        cases final <;> simp [indexedPosition,lower_length,segmentExitMove]

theorem lower_edge_geometry (first final : Bool) :
    ∀ n : Fin 47,
      nbr (indexedPosition first final n.val) (segmentOutput first final n.val) =
        indexedPosition first final (n.val+1) ∧
      nbr (indexedPosition first final n.val) (segmentInput first n.val) =
        (if n.val = 0 then pos 31 8 5 else indexedPosition first final (n.val-1)) := by
  cases first <;> cases final <;> decide

theorem west_fork_edge_geometry (first final : Bool) :
    ∀ n : Fin 31,
      nbr (indexedPosition first final (47+n.val)) (segmentOutput first final (47+n.val)) =
        indexedPosition first final (47+n.val+1) ∧
      nbr (indexedPosition first final (47+n.val)) (segmentInput first (47+n.val)) =
        indexedPosition first final (47+n.val-1) := by
  cases first <;> cases final <;> decide

/-- Every edge of the exact indexed source list has its intended unit
neighbor and occupied predecessor, including the selected exit. -/
theorem segment_edge_geometry (first final : Bool) (n : Nat) (hn : n < 78) :
    nbr (segmentPosition first final n) (segmentOutput first final n) =
      segmentPosition first final (n+1) ∧
    nbr (segmentPosition first final n) (segmentInput first n) =
      (if n = 0 then pos 31 8 5 else segmentPosition first final (n-1)) := by
  rw [segmentPosition_eq first final n (by omega),
    segmentPosition_eq first final (n+1) (by omega),
    segmentPosition_eq first final (n-1) (by omega)]
  by_cases hl : n < 47
  · exact lower_edge_geometry first final ⟨n,hl⟩
  · have hw : n-47 < 31 := by omega
    have he : 47+(n-47) = n := by omega
    simpa only [he,show n ≠ 0 by omega,↓reduceIte] using
      west_fork_edge_geometry first final ⟨n-47,hw⟩

theorem lower_initial_vacant (first final : Bool) :
    ∀ n : Fin 47, indexedPosition first final n.val ∉ segmentInitial final := by
  cases first <;> cases final <;> decide

theorem west_fork_exit_initial_vacant (first final : Bool) :
    ∀ n : Fin 32, indexedPosition first final (47+n.val) ∉ segmentInitial final := by
  cases first <;> cases final <;> decide

theorem segment_initial_vacant (first final : Bool) (n : Nat) (hn : n < 79) :
    segmentPosition first final n ∉ segmentInitial final := by
  rw [segmentPosition_eq first final n hn]
  by_cases hl : n < 47
  · exact lower_initial_vacant first final ⟨n,hl⟩
  · have hw : n-47 < 32 := by omega
    have he : 47+(n-47) = n := by omega
    simpa only [he] using west_fork_exit_initial_vacant first final ⟨n-47,hw⟩

end Tile.Construction.Passes.Delay.SegmentIndexedGeometry



end

-- source: Tile.Construction.Passes.Delay.HeadReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.HeadGeometry Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- A head edge can occur only as the preceding input or current output
of the same mode/parity/key and source index. -/
theorem headEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Nat) (j : Fin (headPoints (-1) 0).length) (e : Direction 3)
    (hf : headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j e =
      some (.route μ p k (.headEdge i))) :
    μ' = μ ∧ p' = p ∧ k' = k ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = headIncoming j) ∨
       (j.val+1 < (headPoints (-1) 0).length ∧ j.val = i ∧ e = headOutgoing j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (headPoints (-1) 0) (-1,8,5) (.route μ' p' k' .upperStart)
    (fun n => .route μ' p' k' (.headEdge n))
    (some (zp,nextLaunch μ' p' k')) j e (.route μ p k (.headEdge i)) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · simp [hz] at hg
    · simp only [hz,↓reduceIte,Label.route.injEq,RoutePort.headEdge.injEq] at hg
      obtain ⟨hμ,hp,hk,hi⟩ := hg
      exact ⟨hμ,hp,hk,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    simp only [Label.route.injEq,RoutePort.headEdge.injEq] at hg
    obtain ⟨hμ,hp,hk,hi⟩ := hg
    exact ⟨hμ,hp,hk,Or.inr ⟨hn,hi,by simpa [headOutgoing,hn] using he⟩⟩
  · simp [nextLaunch] at hfinal

/-- The opposite receiving face excludes the source sender itself. -/
theorem headEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length)
    (j : Fin (headPoints (-1) 0).length)
    (hf : headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j (headOutgoing i).opposite =
      some (.route μ p k (.headEdge i.val))) :
    headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j =
      headTile μ p k (nextLaunch μ p k) (-1) 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hin | hout⟩ := headEdge_face_source μ μ' p p' k k' i.val j _ hf
  · subst μ'; subst p'; subst k'
    have hj : j = ⟨i.val+1,hi⟩ := by apply Fin.ext; change j.val = i.val+1; omega
    subst j
    rfl
  · subst μ'; subst p'; subst k'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

/-- All other source route roles have disjoint keyed port tags. -/
theorem role_headEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length)
    (r : Role k')
    (hf : roleTile μ' p' k' r (headOutgoing i).opposite =
      some (.route μ p k (.headEdge i.val))) :
    roleTile μ' p' k' r = headTile μ p k (nextLaunch μ p k) (-1) 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | head h j => exact headEdge_receiver_eq μ μ' p p' k k' i hi j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
      (prefixFinal μ' p' k') j (.route μ p k (.headEdge i.val))
      (headOutgoing i).opposite (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle ph => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit ph bit first final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | lowerFirst h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ' p' k' (.lowerStart true)) (fun n => .route μ' p' k' (.lowerEdge true n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k (.headEdge i.val)) (headOutgoing i).opposite
      (by simp) (by intro n; simp) ?_ hf
    intro d l hf hd; cases hf; simp
  | lowerMiddle h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ' p' k' (.lowerStart false)) (fun n => .route μ' p' k' (.lowerEdge false n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k (.headEdge i.val)) (headOutgoing i).opposite
      (by simp) (by intro n; simp) ?_ hf
    intro d l hf hd; cases hf; simp
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> simp_all
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> simp_all
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> simp_all

/-- Every actual continuing key has exactly the next head tile in the full
DELAY operational fibre. This consumes station and all-role exclusions. -/
theorem delayFamily_headEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length) :
    delayFamily.fibre (headOutgoing i).opposite (some (.route μ p (keyOf s) (.headEdge i.val))) =
      {headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 ⟨i.val+1,hi⟩} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute _ μ p (keyOf s) (.headEdge i.val) t ht
  · intro μ' p' k' r hf
    exact role_headEdge_receiver_eq μ μ' p p' (keyOf s) k' i hi r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.head hs ⟨i.val+1,hi⟩⟩
  · rw [← (head_internal_geometry i hi).2]
    simpa [headTile,headIncoming] using serialTile_incoming_face (headPoints (-1) 0)
      (-1,8,5) (.route μ p (keyOf s) .upperStart)
      (fun n => .route μ p (keyOf s) (.headEdge n))
      (some (zp,nextLaunch μ p (keyOf s))) ⟨i.val+1,hi⟩

end Tile.Construction.Passes.Delay.HeadReceivers



end

-- source: Tile.Construction.Passes.Delay.SegmentConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.Construction.Passes.Delay.SegmentIndexedGeometry

open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.Inventory

/-- Every future source position is vacant at the current driver cut. -/
theorem source_future_vacant (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n m : Nat) (hnm : n ≤ m) (hm : m < 79) :
    (sourceMove μ p s first final m).1 ∉ segmentOccupied μ p s first final n := by
  intro h
  rcases Finset.mem_union.mp h with hinit | hprefix
  · rw [sourceMove_position] at hinit
    exact segment_initial_vacant first final m hm hinit
  · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hprefix
    have hjn : j < n := Finset.mem_range.mp hj
    have hidx := sourceMove_position_injective μ p s first final j m (by omega) hm heq
    omega

/-- The input neighbor is the initial fork parent or the immediately
preceding source cell, already present in the accumulated cut. -/
theorem source_predecessor_occupied (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    nbr (sourceMove μ p s first final n).1 (segmentInput first n) ∈
      segmentOccupied μ p s first final n := by
  rw [sourceMove_position,(segment_edge_geometry first final n hn).2]
  by_cases hz : n = 0
  · simp only [hz,ite_true]
    apply Finset.mem_union.mpr
    left
    simp [segmentInitial]
  · simp only [hz,ite_false]
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_image.mpr
    refine ⟨n-1,Finset.mem_range.mpr (by omega),?_⟩
    exact sourceMove_position μ p s first final (n-1)

/-- Indexed incoming sets are the family fibre when the source face has
positive glue strength. -/
theorem indexedIncoming_singleton (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (tile target : PhysicalTile 3 Label) (out : Direction 3) (g : Label)
    (hface : tile out = some g)
    (hfibre : delayFamily.fibre out.opposite (some g) = {target}) :
    indexedIncoming S (canonicalIndex S.tileSet) tile out = {target} := by
  simp only [indexedIncoming,hface,hpositive,↓reduceIte]
  ext t
  rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
    (canonicalIndex_checkB S.tileSet) (out.opposite,some g) t]
  rw [hstock,← Tile.Construction.Family.Family.mem_fibre,hfibre]

/-- Every source output has exactly its indexed next tile as receiver.
The internal ranges share one proof each; only the three source splices
and selected fork exit require boundary cases. -/
theorem source_edge_receiver (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    ∃ g : Label,
      (sourceMove μ p s first final n).2 (segmentOutput first final n) = some g ∧
      delayFamily.fibre (segmentOutput first final n).opposite (some g) =
        {(sourceMove μ p s first final (n+1)).2} := by
  by_cases hl : n < (lowerPoints 31 0 first).length
  · let i : Fin (lowerPoints 31 0 first).length := ⟨n,hl⟩
    have hout : segmentOutput first final n = lowerOutgoing first i := by
      simp [segmentOutput,hl,i]
    rw [hout,sourceMove_lower μ p s first final i]
    by_cases hnext : n+1 < (lowerPoints 31 0 first).length
    · rw [sourceMove_lower μ p s first final ⟨n+1,hnext⟩]
      exact ⟨.route μ p (keyOf s) (.lowerEdge first n),
        lower_output_face μ p (keyOf s) first i hnext,
        delayFamily_lowerEdge_fibre μ p s hs first i hnext⟩
    · have hn46 : n = 46 := by have hlen := lower_length first; omega
      have hdir : lowerOutgoing first i = xm := by simp [lowerOutgoing,i,hnext]
      rw [hdir]
      have hnextMove := sourceMove_west μ p s first final ⟨0,by decide⟩
      simp only [Nat.add_zero] at hnextMove
      rw [hn46,hnextMove]
      refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance),
        lower_final_output μ p (keyOf s) first i hnext,?_⟩
      simpa [Tile.Construction.Passes.Delay.West.incoming,xm,xp,Direction.opposite,
          AxisSign.opposite] using
        Tile.Construction.Passes.Delay.StructuralWestJoint.delayFamily_west_fibre μ p s
            ⟨0,by decide⟩ hs
  · have hn47 : 47 ≤ n := by have hlen := lower_length first; omega
    by_cases hw : n < 77
    · let i : Fin 30 := ⟨n-47,by omega⟩
      have he : n = 47+i.val := by dsimp [i]; omega
      have hout : segmentOutput first final n = xm := by simp [segmentOutput,hl,hw]
      rw [hout,he,sourceMove_west μ p s first final i]
      by_cases hi : i.val+1 < 30
      · have hadd : 47+i.val+1 = 47+(i.val+1) := by omega
        rw [hadd,sourceMove_west μ p s first final ⟨i.val+1,hi⟩]
        refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s)
          (Tile.Construction.Passes.Delay.West.incoming ⟨i.val+1,hi⟩)),?_,?_⟩
        · have hf := (Tile.Construction.Passes.Delay.West.west_edge_matches μ p (keyOf s) i
            hi).trans
            (Tile.Construction.Passes.Delay.West.west_faces μ p (keyOf s) ⟨i.val+1,hi⟩).1
          simp only [westTile,hf,Option.map_some]
        · simpa [xm,xp,Direction.opposite,AxisSign.opposite] using
            Tile.Construction.Passes.Delay.StructuralWestJoint.delayFamily_west_fibre
            μ p s ⟨i.val+1,hi⟩ hs
      · have hi29 : i = ⟨29,Nat.lt_succ_self 29⟩ := by
          apply Fin.ext
          change i.val = 29
          have h := i.isLt
          omega
        simp only [hi29,Fin.val_mk]
        rw [show (47 : Nat)+29+1 = 77 by omega,sourceMove_fork]
        refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive),?_,?_⟩
        · simp only [westTile,Tile.Construction.Passes.Delay.West.west_last_out,Option.map_some]
        · simpa [xm,xp,Direction.opposite,AxisSign.opposite] using delayFamily_west_arrive_fibre μ p
            s hs
    · have hn77 : n = 77 := by omega
      subst n
      rw [sourceMove_fork,sourceMove_exit]
      cases final
      · refine ⟨.route μ p (keyOf s) (.lowerStart false),?_,?_⟩
        · simp [segmentOutput,lower_length,middleForkTile,xp,zm,zp]
        · simpa [segmentOutput,lower_length,segmentExitMove,zm,zp,Direction.opposite,
            AxisSign.opposite] using
            delayFamily_lowerStart_fibre μ p s hs false
      · refine ⟨.route μ p (keyOf s) .upperStart,?_,?_⟩
        · simp [segmentOutput,lower_length,middleForkTile,xp,zm,zp]
        · simpa [segmentOutput,lower_length,segmentExitMove,zm,zp,Direction.opposite,
            AxisSign.opposite] using
            delayFamily_upperStart_fibre μ p s hs

/-- Every nonselected face is empty or blocked by the exact accumulated
cut. At the middle fork, the carried guard blocks its unselected exit. -/
theorem source_other_blocked (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n < 78) (d : Direction 3)
    (hout : d ≠ segmentOutput first final n) :
    nbr (sourceMove μ p s first final n).1 d ∈ segmentOccupied μ p s first final n ∨
      (sourceMove μ p s first final n).2 d = none := by
  by_cases hin : d = segmentInput first n
  · left; subst d
    exact source_predecessor_occupied μ p s first final n hn
  · by_cases hl : n < (lowerPoints 31 0 first).length
    · right
      rw [sourceMove_lower μ p s first final ⟨n,hl⟩]
      apply lower_other_empty
      · simpa only [segmentInput,hl,dite_true] using hin
      · simpa only [segmentOutput,hl,dite_true] using hout
    · have hn47 : 47 ≤ n := by have hlen := lower_length first; omega
      have hxp : d ≠ xp := by simpa only [segmentInput,hl,dite_false] using hin
      by_cases hw : n < 77
      · right
        let i : Fin 30 := ⟨n-47,by omega⟩
        have he : 47+i.val = n := by dsimp [i]; omega
        have hm := sourceMove_west μ p s first final i
        rw [he] at hm
        rw [hm]
        have hxm : d ≠ xm := by simpa only [segmentOutput,hl,dite_false,hw,ite_true] using hout
        simp [westTile,Tile.Construction.Passes.Delay.West.westTile,hxp,hxm]
      · have hn77 : n = 77 := by omega
        subst n
        rw [sourceMove_fork]
        have hsel : d ≠ (if final then zp else zm) := by
          simpa [segmentOutput,lower_length] using hout
        by_cases hguard : d = (if final then zm else zp)
        · left
          subst d
          have hg : nbr (pos (-1) 8 5) (if final then zm else zp) =
              (if final then pos (-1) 8 4 else pos (-1) 8 6) := by cases final <;> decide
          rw [hg]
          apply Finset.mem_union.mpr
          left
          simp [segmentInitial]
        · right
          cases final <;> simp_all [middleForkTile]

/-- One local step for an arbitrary source segment index, with all cut
premises discharged by actual prefix occupancy. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    LocalStepOK S (canonicalIndex S.tileSet) (segmentOccupied μ p s first final n)
      ⟨sourceMove μ p s first final n,segmentOutput first final n,
        sourceMove μ p s first final (n+1)⟩ := by
  refine ⟨?_,source_future_vacant μ p s first final n (n+1) (by omega) (by omega),?_,?_⟩
  · simpa only [sourceMove_position] using (segment_edge_geometry first final n hn).1
  · obtain ⟨g,hface,hfibre⟩ := source_edge_receiver μ p s hs first final n hn
    exact indexedIncoming_singleton S hstock hpositive _ _ _ g hface hfibre
  · intro d hd
    obtain hblocked | hempty := source_other_blocked μ p s first final n hn d hd
    · exact Or.inl hblocked
    · right
      simp [indexedIncoming,hempty]

/-- The complete actual reset segment, including its selected exit, is a
route from the exact parent/guard cut. One indexed induction covers all 79
placements; no external vacancy, Nodup or receiver premises are carried. -/
theorem segment_route_ok (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (segmentInitial final)
      (segmentPiece μ p (keyOf s) first 31 0 ++ [segmentExitMove μ p s final]) := by
  change RouteOK S (canonicalIndex S.tileSet) (segmentInitial final)
    (sourceMoves μ p s first final)
  rw [sourceMoves_eq_range]
  have h := indexed_range_route S (canonicalIndex S.tileSet)
    (sourceMove μ p s first final) (segmentOccupied μ p s first final) 79
    (fun k => rangeOccupied_succ _ _ k)
    (fun k hk => ⟨segmentOutput first final k,
      source_localStep S hstock hpositive μ p s hs first final k (by omega)⟩)
    79 0 (by omega)
  have hzero : segmentOccupied μ p s first final 0 = segmentInitial final := by
    simp [segmentOccupied,rangeOccupied]
  have hrange : List.range' 0 79 = List.range 79 := by decide
  simpa only [hzero,hrange] using h

end Tile.Construction.Passes.Delay.SegmentConsumer



end

-- source: Tile.Construction.Passes.Delay.ExitReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ExitReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute

open Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.StructuralRouteEntry

theorem exitWireLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isExitWire l = false) (hg : isExitWire g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem exitWireLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isExitWire l = false)
    (hg : isExitWire g = true) : False :=
  exitWireLabel_ne l g hl hg (Option.some.inj he)

theorem noExitWire_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isExitWire g₁ = false) (h₂ : isExitWire g₂ = false) :
    NoExitWire (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noExitWire_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoExitWire (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoExitWire x.2 := by
  cases p
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_bridgeStartTile,
      noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .even s b i
    · exact noExitWire_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_startSecondTile,
      noExitWire_bridgeStartTile, noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .odd s b i
    · exact noExitWire_oddTerminal μ .odd s b (a, t) h

theorem noExitWire_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoExitWire t) :
    NoExitWire (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noExitWire_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExitWire t := noExitWire_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noExitWire_tile2 <;> simp [isExitWire]
    · simpa only [hbridge] using noExitWire_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExitWire_changedStoreTile μ p s b q t ht

theorem noExitWire_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction

theorem noExitWire_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact noExitWire_returnTile μ p s b i e g hg he

theorem noExitWire_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExitWire_changedReturnTile μ p s b i
    · apply noExitWire_tile2 <;> simp [isExitWire]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noExitWire_changedReturnTile μ p s b i

theorem noExitWire_guideTile (μ : Mode) (p : Parity)
    (s : DState) (i : Fin 63) : NoExitWire (guideTile μ p s i) := by
  intro e g hg hf
  simp only [guideTile] at hf
  split_ifs at hf <;> first
    | exact exitWireLabel_false hf rfl hg
    | contradiction

theorem nativeReturn_exit_blank (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPiece μ p s b) (e : Direction 3)
    (he : e = zm ∨ e = ym) (g : Label) (hg : isExitWire g = true) :
    x.2 e ≠ some g := by
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hp | ht
  · exact noExitWire_nativeReturnPath μ p s b x hp e g hg
  · obtain ⟨⟨q,t⟩,hr,rfl⟩ := List.mem_map.mp ht
    cases p <;> simp [evenLoTail,oddLoTail] at hr
    · rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases he with rfl | rfl <;> simp [changedLoTile,tile2,zm,ym,xm,xp,zp]
    · rcases hr with ⟨rfl,rfl⟩
      rcases he with rfl | rfl <;> simp [changedLoTile,tile2,zm,ym,xm,xp,zp]

theorem noExitWire_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k)
    (hn : ∀ i, r ≠ .prefix i) (e : Direction 3)
    (he : e = zm ∨ e = ym) (g : Label) (hg : isExitWire g = true) :
    roleTile μ p k r e ≠ some g := by
  have exclude : ∀ l, isExitWire l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i => exact False.elim (hn i rfl)
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact exitWireLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      rcases he with rfl | rfl <;> simp [zm,ym,zp] at hd

/-- On an exit-receiver face, the complete family reduces to reader roles
or keyed prefix roles. Other station/route sources are excluded structurally. -/
theorem exit_wire_source (t : PhysicalTile 3 Label) (ht : t ∈ delayFamily.stock)
    (e : Direction 3) (he : e = zm ∨ e = ym) (g : Label)
    (hg : isExitWire g = true) (hf : t e = some g) :
    (∃ μ p s b r, t = readerTile μ p s b r) ∨
    (∃ (μ : Mode) (p : Parity) (u : Tile.Construction.Passes.Delay.StructuralRouteRoles.LiveState),
      ∃ i, t = prefixTile μ p (keyOf u.val) 31 0 i) := by
  rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨μ,p,s,b,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
    simp only [stationPiece,nativeStationPiece,List.mem_append,List.mem_singleton] at hq
    rcases hq with (((hr | hs) | ht) | hg₀) | hfork
    · obtain ⟨r,_,heq⟩ := List.mem_map.mp hr
      exact Or.inl ⟨μ,p,s,b,r,(congrArg Prod.snd heq).symm⟩
    · exact False.elim (noExitWire_nativeStorePiece μ p s b (q,t) hs e g hg hf)
    · exact False.elim (nativeReturn_exit_blank μ p s b (q,t) ht e he g hg hf)
    · obtain ⟨i,_,heq⟩ := List.mem_map.mp hg₀
      exact False.elim (noExitWire_guideTile μ p (delta s b).2 i e g hg
        ((congrFun (congrArg Prod.snd heq) e).trans hf))
    · have heq : t = forkTile μ p s b := congrArg Prod.snd hfork
      rw [heq] at hf
      rcases he with rfl | rfl <;> simp [forkTile,zm,ym,xm,zp,yp] at hf
  · obtain ⟨⟨⟨μ,p,u⟩,r⟩,heq⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf u.val) r = t at heq
    by_cases hp : ∃ i, r = .prefix i
    · obtain ⟨i,rfl⟩ := hp
      exact Or.inr ⟨μ,p,u,i,heq.symm⟩
    · exact False.elim (noExitWire_roleTile μ p (keyOf u.val) r
        (by intro i hi; exact hp ⟨i,hi⟩) e he g hg ((congrFun heq e).trans hf))

theorem prefix_no_launch (μ ν : Mode) (p q : Parity)
    (k : DKey) (next : DState) (i : Fin (prefixPoints 31 0 k).length)
    (e : Direction 3) :
    prefixTile μ p k 31 0 i e ≠ some (.north ν (.lo q next 3)) := by
  apply serialTile_ne_face
  · intro h; cases h
  · intro n; cases k <;> intro h <;> cases h
  · intro d l hf hd
    cases k with
    | idle ph => simp [prefixFinal] at hf; rcases hf with ⟨rfl,rfl⟩; intro h; cases h
    | deposit ph bit first final =>
      cases final <;> simp [prefixFinal] at hf <;> rcases hf with ⟨rfl,rfl⟩ <;> intro h <;> cases h
    | dormant => simp [prefixFinal] at hf

/-- The next-reader launch fibre in the complete operational stock. Every
control state has its reader tile, independent of predecessor reachability. -/
theorem delayFamily_launch_fibre (μ : Mode) (p : Parity) (next : DState) :
    delayFamily.fibre zm (some (.north μ (.lo p next 3))) =
      {Tile.Construction.Passes.Delay.Driver.luTile μ p next} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    have hs := exit_wire_source t ht zm (Or.inl rfl) _ rfl hf
    rcases hs with ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
    · cases r <;> simp [readerTile,zm,xm,xp,ym,yp,zp] at hf
      case branchBack =>
        cases b <;> simp [zm, ym, yp] at hf
      rcases hf with ⟨rfl,rfl,rfl⟩
      exact Finset.mem_singleton.mpr rfl
    · exact False.elim (prefix_no_launch ν μ q p (keyOf u.val) next i zm hf)
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      left
      apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,next,false,readerPos false .lu,?_⟩
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨.lu,by simp,rfl⟩
    · simp [Tile.Construction.Passes.Delay.Driver.luTile,readerTile]

end Tile.Construction.Passes.Delay.ExitReceivers



end

-- source: Tile.Construction.Passes.Delay.HeadIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.StageGeometry

theorem sourceMoves_length (μ : Mode) (p : Parity) (s : DState) :
    (sourceMoves μ p s).length = 52 := by simp [sourceMoves,headPiece,head_length]

theorem sourceMoves_eq_range (μ : Mode) (p : Parity) (s : DState) :
    sourceMoves μ p s = (List.range 52).map (sourceMove μ p s) := by
  apply List.ext_getElem
  · simp [sourceMoves_length]
  · intro n hn hm
    simp only [List.getElem_map,List.getElem_range]
    simp [sourceMove,List.getElem?_eq_getElem,hn]

theorem map_getD {α β : Type*} (f : α → β) (xs : List α) (n : Nat) (d : α) :
    f ((xs[n]?).getD d) = (((xs.map f)[n]?).getD (f d)) := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem sourceMove_position (μ : Mode) (p : Parity) (s : DState) (n : Nat) :
    (sourceMove μ p s n).1 = routePosition n := by
  unfold sourceMove
  rw [map_getD Prod.fst]
  simp only [sourceMoves,List.map_append,headPiece_positions,List.map_singleton]
  rfl

theorem sourceMove_head (μ : Mode) (p : Parity) (s : DState)
    (i : Fin (headPoints (-1) 0).length) :
    sourceMove μ p s i.val =
      (headPosition i,headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 i) := by
  simp [sourceMove,sourceMoves,headPiece,List.getElem?_append,
    List.finRange,List.getElem?_ofFn,i.isLt,headPosition,pointPosition]

theorem sourceMove_exit (μ : Mode) (p : Parity) (s : DState) :
    sourceMove μ p s 51 = headExit μ p s := by
  simp [sourceMove,sourceMoves,headPiece,List.getElem?_append,head_length]

theorem sourceMoves_nodup (μ : Mode) (p : Parity) (s : DState) :
    ((sourceMoves μ p s).map Prod.fst).Nodup := by
  simp only [sourceMoves,List.map_append,headPiece_positions,List.map_singleton]
  exact head_exit_nodup

/-- Distinct valid indices cannot collide in the actual source route. -/
theorem sourceMove_position_injective (μ : Mode) (p : Parity) (s : DState)
    (i j : Nat) (hi : i < 52) (hj : j < 52)
    (heq : (sourceMove μ p s i).1 = (sourceMove μ p s j).1) :
    i = j := by
  have hi' : i < (sourceMoves μ p s).length := by simpa [sourceMoves_length] using hi
  have hj' : j < (sourceMoves μ p s).length := by simpa [sourceMoves_length] using hj
  simp only [sourceMove,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj',Option.getD_some]
      at heq
  have hnodup := sourceMoves_nodup μ p s
  apply (hnodup.getElem_inj_iff (hi := by simpa only [List.length_map] using hi')
    (hj := by simpa only [List.length_map] using hj')).mp
  rw [List.getElem_map,List.getElem_map]
  exact heq

/-- The route never revisits its initially occupied fork parent. -/
theorem route_initial_vacant : ∀ n : Fin 52, routePosition n.val ≠ pos (-1) 8 5 := by
  decide

end Tile.Construction.Passes.Delay.HeadIndexed



end

-- source: Tile.Construction.Passes.Delay.HeadConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.HeadIndexed Tile.Construction.Passes.Delay.HeadReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.IndexedRoute

open Tile.Construction.Passes.Delay.SerialClassifier

/-- Nodup of the actual source list supplies every future-cell vacancy. -/
theorem source_future_vacant (μ : Mode) (p : Parity) (s : DState)
    (n m : Nat) (hnm : n ≤ m) (hm : m < 52) :
    (sourceMove μ p s m).1 ∉ headOccupied μ p s n := by
  intro h
  rcases Finset.mem_union.mp h with hinit | hprefix
  · rw [sourceMove_position] at hinit
    exact route_initial_vacant ⟨m,hm⟩ (Finset.mem_singleton.mp hinit)
  · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hprefix
    have hjn : j < n := Finset.mem_range.mp hj
    have := sourceMove_position_injective μ p s j m (by omega) hm heq
    omega

/-- The incoming face looks at the fork parent or an earlier source cell. -/
theorem head_predecessor_occupied (μ : Mode) (p : Parity) (s : DState)
    (i : Fin (headPoints (-1) 0).length) :
    nbr (headPosition i) (headIncoming i) ∈ headOccupied μ p s i.val := by
  by_cases hz : i.val = 0
  · rw [(head_predecessor_geometry i).1 hz]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · rw [(head_predecessor_geometry i).2 (by omega)]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨i.val-1,Finset.mem_range.mpr (by omega),?_⟩
    rw [sourceMove_head μ p s ⟨i.val-1,by omega⟩]

/-- Head outputs are unmasked by the incoming-face assignment. -/
theorem head_output_face (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length) :
    headTile μ p k (nextLaunch μ p k) (-1) 0 i (headOutgoing i) =
      some (.route μ p k (.headEdge i.val)) := by
  simp only [headTile,headOutgoing,hi,dite_true]
  apply serialTile_internal_out
  simpa [headIncoming,headOutgoing,hi] using head_ports_distinct i

/-- At the last head cell the outgoing face launches the next reader. -/
theorem head_final_output (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : ¬i.val+1 < (headPoints (-1) 0).length) :
    headTile μ p k (nextLaunch μ p k) (-1) 0 i zp = some (nextLaunch μ p k) := by
  simp only [headTile]
  apply serialTile_final_out _ _ _ _ _ i hi zp _ rfl
  simpa [headIncoming,headOutgoing,hi] using head_ports_distinct i

/-- No third head face carries glue. -/
theorem head_other_empty (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin (headPoints (-1) 0).length) (e : Direction 3)
    (hin : e ≠ headIncoming i) (hout : e ≠ headOutgoing i) :
    headTile μ p k (nextLaunch μ p k) (-1) 0 i e = none := by
  simp only [headIncoming] at hin
  by_cases hi : i.val+1 < (headPoints (-1) 0).length
  · simp only [headOutgoing,hi,dite_true] at hout
    simp [headTile,serialTile,hi,hin,hout]
  · simp only [headOutgoing,hi,dite_false] at hout
    simp [headTile,serialTile,hi,hin,hout]

/-- A shared internal/final local step reaches the exact next source move. -/
theorem head_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (i : Fin (headPoints (-1) 0).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (headOccupied μ p s i.val)
      ⟨sourceMove μ p s i.val,headOutgoing i,sourceMove μ p s (i.val+1)⟩ := by
  have hn : i.val < 51 := by have := i.isLt; have := head_length; omega
  refine ⟨?_,source_future_vacant μ p s i.val (i.val+1) (by omega) (by omega),?_,?_⟩
  · rw [sourceMove_head μ p s i]
    by_cases hi : i.val+1 < (headPoints (-1) 0).length
    · rw [sourceMove_head μ p s ⟨i.val+1,hi⟩]
      exact (head_internal_geometry i hi).1
    · have he : i.val+1 = 51 := by have := head_length; omega
      rw [he,sourceMove_exit]
      exact (head_final_geometry i hi).2.2
  · rw [sourceMove_head μ p s i]
    by_cases hi : i.val+1 < (headPoints (-1) 0).length
    · rw [sourceMove_head μ p s ⟨i.val+1,hi⟩]
      have hf := head_output_face μ p (keyOf s) i hi
      simp only [indexedIncoming,hf,hpositive,↓reduceIte]
      ext t
      rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
        (canonicalIndex_checkB S.tileSet) (_,_) t]
      rw [hstock,← Tile.Construction.Family.Family.mem_fibre,
          delayFamily_headEdge_fibre μ p s hs i hi]
    · have he : i.val+1 = 51 := by have := head_length; omega
      rw [he,sourceMove_exit,(head_final_geometry i hi).2.1]
      have hf := head_final_output μ p (keyOf s) i hi
      simp only [indexedIncoming,hf,hpositive,↓reduceIte]
      ext t
      rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
        (canonicalIndex_checkB S.tileSet) (_,_) t]
      rw [hstock,← Tile.Construction.Family.Family.mem_fibre]
      change t ∈ delayFamily.fibre zm (some (.north μ (.lo p.flip (nextState (keyOf s)) 3))) ↔ _
      rw [Tile.Construction.Passes.Delay.ExitReceivers.delayFamily_launch_fibre]
      rfl
  · intro d hd
    rw [sourceMove_head μ p s i]
    by_cases hin : d = headIncoming i
    · left; subst d; exact head_predecessor_occupied μ p s i
    · right
      have hf := head_other_empty μ p (keyOf s) i d hin hd
      simp [indexedIncoming,hf]

/-- All 51 head cells, followed by the next reader, form a source route
from the single fork-parent cut. No geometric or receiver premise remains. -/
theorem head_route_ok (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    RouteOK S (canonicalIndex S.tileSet) {pos (-1) 8 5}
      (headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 ++ [headExit μ p s]) := by
  change RouteOK S (canonicalIndex S.tileSet) {pos (-1) 8 5} (sourceMoves μ p s)
  rw [sourceMoves_eq_range]
  have h := indexed_range_route S (canonicalIndex S.tileSet)
    (sourceMove μ p s) (headOccupied μ p s) 52
    (fun k => rangeOccupied_succ _ _ k)
    (fun k hk => ⟨headOutgoing ⟨k,by rw [head_length]; omega⟩,
      head_localStep S hstock hpositive μ p s hs ⟨k,by rw [head_length]; omega⟩⟩)
    52 0 (by omega)
  have hzero : headOccupied μ p s 0 = {pos (-1) 8 5} := by
    simp [headOccupied,rangeOccupied]
  have hrange : List.range' 0 52 = List.range 52 := by decide
  simpa only [hzero,hrange] using h

end Tile.Construction.Passes.Delay.HeadConsumer



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_tileSet : refDly.tileSet = delayFamily.stock := rfl

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



end

-- source: Tile.Construction.Passes.Lift.PaintChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- The prefix of a chain is a chain. -/
theorem BondChain.of_append_left (ys : List SMove) :
    ∀ xs : List SMove, BondChain (xs ++ ys) → BondChain xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨h.1, BondChain.of_append_left ys (b :: rest) h.2⟩

/-- **Chains glue along a bonded seam.** -/
theorem BondChain.append_of_seam : ∀ (xs ys : List SMove), BondChain xs → BondChain ys →
    (∀ a b, xs.getLast? = some a → ys.head? = some b → Bonds a b) → BondChain (xs ++ ys)
  | [], ys, _, hy, _ => hy
  | [a], ys, _, hy, hs => by
      cases ys with
      | nil => trivial
      | cons b B => exact ⟨hs a b rfl rfl, hy⟩
  | a :: a' :: rest, ys, hx, hy, hs =>
      ⟨hx.1, BondChain.append_of_seam (a' :: rest) ys hx.2 hy
        (fun x y hx' hy' => hs x y (by rw [List.getLast?_cons_cons]; exact hx') hy')⟩

/-- The last move of a chain `X ++ [m]` bonds to `m`. -/
theorem BondChain.last_bonds (m : SMove) : ∀ (xs : List SMove) (a : SMove),
    BondChain (xs ++ [m]) → xs.getLast? = some a → Bonds a m
  | [], _, _, h => by cases h
  | [x], a, h, ha => by
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      exact h.1
  | x :: y :: rest, a, h, ha => by
      rw [List.getLast?_cons_cons] at ha
      exact BondChain.last_bonds m (y :: rest) a h.2 ha

end Tile.Construction.Passes.Lift.PaintChain

namespace Tile.Construction.Passes.Lift.PaintChain.MoveMap

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- A positive bond of the source glue between adjacent moves is carried. -/
theorem bonds (F : MoveMap G) (a b : PhysicalMove 3 L) (e : Direction 3)
    (hpos : nbr a.1 e = b.1) (hb : 0 < bondStrength G.interactionLaw a.2 b.2 e) :
    Bonds (F.apply a) (F.apply b) :=
  ⟨F.dir e, by rw [apply_fst, apply_fst, ← F.nbr_eq, hpos], F.bond_pos a.2 b.2 e hb⟩

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

end Good

end Tile.Construction.Passes.Lift.PaintChain



end

-- source: Tile.Construction.Passes.Delay.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationParents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun NativeFrame SourcePiece Engine columnOrigin delayTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

noncomputable section

/-- One checked station step supplies the *positive source bond*. It is
obtained from indexedIncoming and canonical index soundness, not merely
from adjacency, or from a fabricated GoodStep certificate. -/
theorem localStep_positive
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    {B : Finset (Position 3)} {a b : PhysicalMove 3 L}
    {out : Direction 3}
    (h : LocalStepOK S index B ⟨a, out, b⟩) :
    ∃ e : Direction 3,
      nbr a.1 e = b.1 ∧
      0 < bondStrength S.glue.interactionLaw a.2 b.2 e := by
  obtain ⟨hpos, _, hrecv, _⟩ := h
  refine ⟨out, hpos, ?_⟩
  have hm : b.2 ∈ incomingTiles S a.2 out := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex a.2 out]
    rw [hrecv]
    exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  rw [← bondStrength_reverse]
  simpa only [bondStrength, Direction.opposite_opposite] using hb

/-- Generic RouteOK recursion, preserving its source occupancy update.
Each adjacent source step is mapped by a genuine positive-bond MoveMap. -/
theorem routeOK_bondChain
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    (F : Tile.Construction.Passes.Lift.PaintChain.MoveMap S.glue) :
    ∀ (B : Finset (Position 3)) (route : List (PhysicalMove 3 L)),
      RouteOK S index B route →
      Tile.Construction.Passes.Lift.PaintChain.BondChain (route.map F.apply)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | B, a :: b :: rest, h => by
      obtain ⟨out, hstep⟩ := h.1
      obtain ⟨e, hp, hb⟩ :=
        localStep_positive S index hindex hstep
      exact ⟨F.bonds a b e hp hb,
        routeOK_bondChain S index hindex F
          (insert a.1 B) (b :: rest) h.2⟩

end

end Tile.Construction.Passes.Delay.StationParents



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

/-- The *exact head*, omitting the subsequent generation's reader.
All internal head bonds follow from its checked route with that reader. -/
theorem head_internal_chain
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (F : MoveMap refDly.glue) :
    BondChain
      ((headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s))
        (-1) 0).map F.apply) := by
  have hr := Tile.Construction.Passes.Delay.HeadConsumer.head_route_ok
    refDly refDly_tileSet refDly_pos μ p s hs
  have hc :
      BondChain
        ((headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s))
           (-1) 0 ++ [Tile.Construction.Passes.Delay.HeadIndexed.headExit μ p s]).map F.apply) :=
    Tile.Construction.Passes.Delay.StationParents.routeOK_bondChain
      refDly (canonicalIndex refDly.tileSet)
      (canonicalIndex_checkB refDly.tileSet) F _ _ hr
  have hh :
      BondChain
        ((headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s))
           (-1) 0).map F.apply ++
          [F.apply (Tile.Construction.Passes.Delay.HeadIndexed.headExit μ p s)]) := by
    simpa only [List.map_append, List.map_singleton] using hc
  exact BondChain.of_append_left _ _ hh

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

open Tile.Construction.Passes.Delay.StationParents (routeOK_bondChain)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

theorem preShift_apply (F : MoveMap refDly.glue)
    (v : Position 3) (a : DM) :
    (preShift F v).apply a =
      F.apply (translateMove v a) := rfl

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

theorem lowerPiece_head (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    (lowerPiece μ p k first x 0).head? =
      some (pos x 8 4,
        lowerTile μ p k first x 0 (lowZero first x)) := by
  have hh : 0 < (lowerPoints x 0 first).length := (lowZero first x).isLt
  have hr : (List.finRange (lowerPoints x 0 first).length).head? =
      some (lowZero first x) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
      simpa only [List.length_finRange] using hh)]
    simp only [List.getElem_finRange]
    rfl
  have hp : point (lowerPoints x 0 first) (lowZero first x) = (x,8,4) := by
    cases first <;> rfl
  rw [lowerPiece, List.head?_map, hr]
  simp only [Option.map_some, hp]

theorem segmentPiece_head (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (j : Nat) :
    (segmentPiece μ p k first (xcol j) 0).head? =
      some (lowFirst μ p k first j) := by
  simp only [segmentPiece, List.head?_append]
  rw [lowerPiece_head]
  rfl

theorem headPiece_head (μ : Mode) (p : Parity) (k : DKey) :
    (headPiece μ p k (nextLaunch μ p k) (-1) 0).head? =
      some (hdFirst μ p k) := by
  have hh : 0 < (headPoints (-1) 0).length :=
    Tile.Construction.Passes.Delay.SegmentStarts.headZero.isLt
  have hr : (List.finRange (headPoints (-1) 0).length).head? =
      some Tile.Construction.Passes.Delay.SegmentStarts.headZero := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
      simpa only [List.length_finRange] using hh)]
    simp only [List.getElem_finRange]
    rfl
  rw [headPiece, List.head?_map, hr]
  rfl

theorem segmentPiece_last (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (j : Nat) :
    (segmentPiece μ p k first (xcol j) 0).getLast? =
      some (pos (xcol j-32) 8 5,middleForkTile μ p k) := by
  simp only [segmentPiece, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, zero_add]

/-- Key equality of the *entire next tile* when the segment has more to go.
    It uses the installed, checked lowerTile_eq at the new x. -/
theorem nonfinal_exit_full (μ : Mode) (p : Parity) (s : DState)
    (j : Nat) (hj : 1 < j) :
    translateMove (off j)
      (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s false) =
      lowFirst μ p (keyOf s) false (j-1) := by
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove, off, xcol,
      lowFirst, Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove,
      Position.translate_apply, pos] <;> omega
  · change
      lowerTile μ p (keyOf s) false 31 0
        (Tile.Construction.Passes.Delay.SegmentStarts.lowerZero false) =
      lowerTile μ p (keyOf s) false (xcol (j-1)) 0
        (lowZero false (xcol (j-1)))
    exact (lowerTile_eq μ p (keyOf s) false (xcol (j-1))
      (lowZero false (xcol (j-1)))).symm

/-- The final exit is EXACTLY the emitted first head tile. -/
theorem final_exit_full (μ : Mode) (p : Parity) (s : DState) :
    translateMove (off 1)
      (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s true) =
      hdFirst μ p (keyOf s) := by
  simp [off, xcol, translateMove, hdFirst,
    Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove, Position.translate, pos]

theorem segments_succ (μ : Mode) (p : Parity) (k : DKey)
    (L m : Nat) :
    segments μ p k L (m+1) =
      seg μ p k L (m+1) ++ segments μ p k L m := by
  unfold segments
  simp only [List.range_succ,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.flatMap_cons]

theorem segment_extended_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L j : Nat) (hj : 0 < j) (hjL : j ≤ L) (final : Bool) :
    BondChain ((seg μ p (keyOf s) L j ++
      [translateMove (off j)
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s final)]).map
            F.apply) := by
  let F' := preShift F (off j)
  have hr := Tile.Construction.Passes.Delay.SegmentConsumer.segment_route_ok
    refDly refDly_tileSet refDly_pos μ p s hs (decide (j=L)) final
  have hc := routeOK_bondChain refDly (canonicalIndex refDly.tileSet)
    (canonicalIndex_checkB refDly.tileSet) F' _ _ hr
  change BondChain ((segmentPiece μ p (keyOf s) (decide (j=L)) 31 0 ++
    [Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s final]).map
      (fun m => F.apply (translateMove (off j) m))) at hc
  have hj' : (j : Int) - 1 + 1 = j := by omega
  have he : xcol j - 31 = 32*((j : Int)-1) := by unfold xcol; ring
  have hseg := segmentPiece_shift μ p (keyOf s) (decide (j=L)) (xcol j)
  change BondChain
    ((segmentPiece μ p (keyOf s) (decide (j=L)) (xcol j) 0 ++
      [translateMove (off j) (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s
          final)]).map
        F.apply)
  rw [hseg]
  simpa only [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves, List.map_append,
    List.map_singleton, List.map_map, F', preShift_apply,
    Function.comp_def, off] using hc

theorem head_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    BondChain ((hd μ p (keyOf s)).map F.apply) := by
  exact head_internal_chain μ p s hs F

theorem seg_fork_last (μ : Mode) (p : Parity) (k : DKey)
    (L j : Nat) :
    (seg μ p k L j).getLast? =
      some (pos (xcol j - 32) 8 5,middleForkTile μ p k) :=
  segmentPiece_last μ p k _ _

theorem seg_first (μ : Mode) (p : Parity) (k : DKey)
    (L j : Nat) :
    (seg μ p k L j).head? =
      some (lowFirst μ p k (decide (j=L)) j) :=
  segmentPiece_head μ p k _ _

/-- Extract the actual bond from the checked extra-exit route.
    The last *emitted* move is a middle fork. -/
theorem seg_exit_bonds (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L j : Nat) (hj : 0 < j) (hjL : j ≤ L)
    (final : Bool) :
    Bonds
      (F.apply (pos (xcol j-32) 8 5,middleForkTile μ p (keyOf s)))
      (F.apply (translateMove (off j)
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s final))) := by
  have hc := segment_extended_chain F μ p s hs L j hj hjL final
  have hlast :
      ((seg μ p (keyOf s) L j).map F.apply).getLast? =
        some (F.apply (pos (xcol j-32) 8 5,
          middleForkTile μ p (keyOf s))) := by
    rw [List.getLast?_map,seg_fork_last]
    rfl
  have hc' : BondChain ((seg μ p (keyOf s) L j).map F.apply ++
      [F.apply (translateMove (off j)
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s final))]) := by
    simpa only [List.map_append,List.map_singleton] using hc
  exact BondChain.last_bonds _ _ _ hc' hlast

theorem segments_seam (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L m : Nat) (hm : m+1 ≤ L)
    (hfirst : (segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).head? =
      some (if m=0 then hdFirst μ p (keyOf s)
        else lowFirst μ p (keyOf s) (decide (m=L)) m)) :
    ∀ a b,
      ((seg μ p (keyOf s) L (m+1)).map F.apply).getLast? = some a →
      ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply).head? = some b →
      Bonds a b := by
  intro a b ha hb
  rw [List.getLast?_map,seg_fork_last] at ha
  have ha' : a = F.apply
      (pos (xcol (m+1)-32) 8 5,middleForkTile μ p (keyOf s)) := by
    simpa using ha.symm
  have hfirst' :
      ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply).head? =
        some (F.apply
          (if m=0 then hdFirst μ p (keyOf s)
          else lowFirst μ p (keyOf s) (decide (m=L)) m)) := by
    rw [List.head?_map,hfirst]
    rfl
  rw [hfirst'] at hb
  have hb' : b = F.apply
      (if m=0 then hdFirst μ p (keyOf s)
      else lowFirst μ p (keyOf s) (decide (m=L)) m) := by
    simpa using hb.symm
  subst a
  subst b
  cases m with
  | zero =>
      have h := seg_exit_bonds F μ p s hs L 1 (by omega) hm true
      rw [final_exit_full] at h
      exact h
  | succ m =>
      have hneq : decide (m+1=L) = false := by
        simp only [decide_eq_false_iff_not]
        omega
      have h := seg_exit_bonds F μ p s hs L (m+2) (by omega) hm false
      rw [nonfinal_exit_full μ p s (m+2) (by omega)] at h
      rw [show m+2-1=m+1 by omega] at h
      simpa only [hneq, Nat.succ_ne_zero, if_false] using h

theorem segments_head (μ : Mode) (p : Parity) (k : DKey)
    (L m : Nat) :
    (segments μ p k L m ++ hd μ p k).head? =
      some (if m=0 then hdFirst μ p k
        else lowFirst μ p k (decide (m=L)) m) := by
  cases m with
  | zero =>
      simp only [segments,List.range_zero,List.reverse_nil,List.flatMap_nil,List.nil_append]
      simpa only [hd,if_true] using headPiece_head μ p k
  | succ m =>
      rw [segments_succ,List.append_assoc,List.head?_append,seg_first]
      simp only [Option.some_or,Nat.add_eq_zero,Nat.one_ne_zero,and_false,if_false]

theorem segments_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (L : Nat) :
    ∀ m : Nat, m ≤ L →
      BondChain ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply) := by
  intro m
  induction m with
  | zero =>
      intro hm
      simpa only [segments,List.range_zero,List.reverse_nil,List.flatMap_nil,List.nil_append]
        using head_chain F μ p s hs
  | succ m ih =>
      intro hm
      have hrest := ih (by omega)
      have h := segment_extended_chain F μ p s hs
        L (m+1) (by omega) hm (decide (m=0))
      rw [List.map_append,List.map_singleton] at h
      have hchunk := BondChain.of_append_left
        [F.apply (translateMove (off (m+1))
          (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s (decide (m=0))))]
        ((seg μ p (keyOf s) L (m+1)).map F.apply) h
      have hlink := segments_seam F μ p s hs L m hm
        (segments_head μ p (keyOf s) L m)
      have hjoined := BondChain.append_of_seam
        ((seg μ p (keyOf s) L (m+1)).map F.apply)
        ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply)
        hchunk hrest hlink
      rw [segments_succ,List.append_assoc,List.map_append]
      exact hjoined

theorem segments_head_chain_proof (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L m : Nat) (hm : m ≤ L) :
    BondChain ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply) ∧
    (segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).head? =
      some (if m=0 then hdFirst μ p (keyOf s)
        else lowFirst μ p (keyOf s) (decide (m=L)) m) :=
  ⟨segments_chain F μ p s hs L m hm,segments_head μ p (keyOf s) L m⟩

end

end Tile.Construction.Passes.Delay.ReturnParents



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.ReturnParents in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.StructuralRoutePrefix in
open Tile.Construction.Passes.Delay.StructuralRouteContinuation in
open Tile.Construction.Passes.Delay.Stage.J in
open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece) in
open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap) in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
open Tile.Construction.Passes.Delay.StructuralRouteTranslate in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile) in
theorem solution :
    ∀ (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L m : Nat) (hm : m ≤ L),
    BondChain ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply) ∧
    (segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).head? =
      some (if m=0 then hdFirst μ p (keyOf s)
        else lowFirst μ p (keyOf s) (decide (m=L)) m) :=
  @Tile.Construction.Passes.Delay.ReturnParents.segments_head_chain_proof
end
