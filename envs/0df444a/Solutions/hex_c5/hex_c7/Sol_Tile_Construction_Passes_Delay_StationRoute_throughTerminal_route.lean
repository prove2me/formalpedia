-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.StationRoute.throughTerminal_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:21:13.141714+00:00
-- url     : https://prove2.me/submissions/da1e0709-bf99-4dec-8145-04402a97479d

import Definitions.hex_08.hex_7e.Def_Tile_Construction_Passes_Delay_StoreRoute
import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_89.hex_12.Def_Tile_Construction_Passes_Delay_TerminalIndexed
import Definitions.hex_ee.hex_cc.Def_Tile_Construction_Passes_Delay_StationRoute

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

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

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

theorem mem_occupiedAfter {d : Nat} {Label : Type*}
    (A : Finset (Position d)) (xs : List (PhysicalMove d Label)) (q : Position d) :
    q ∈ occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    simpa [occupiedAfter,ih,Finset.mem_insert,or_assoc,or_left_comm,or_comm]
      using ih (insert x.1 A)

/-- Join source routes at their common current tile and exact prefix occupancy. -/
theorem route_splice {d : Nat} {Label : Type*} [DecidableEq Label]
    (S : System d Label) (index : PortIndex d Label) (A : Finset (Position d))
    (pre : List (PhysicalMove d Label)) (current : PhysicalMove d Label)
    (post : List (PhysicalMove d Label))
    (hpre : RouteOK S index A (pre ++ [current]))
    (hpost : RouteOK S index (occupiedAfter A pre) (current :: post)) :
    RouteOK S index A (pre ++ current :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons c rest => exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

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

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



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

-- source: Tile.Construction.Passes.Delay.ReaderReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReaderReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

theorem readerLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isReaderLabel l = false) (hg : isReaderLabel g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem readerLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isReaderLabel l = false)
    (hg : isReaderLabel g = true) : False :=
  readerLabel_ne l g hl hg (Option.some.inj he)

theorem noReader_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isReaderLabel g₁ = false) (h₂ : isReaderLabel g₂ = false) :
    NoReader (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noReader_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoReader (guideTile μ p s i) := by
  intro e g hg
  intro he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction

theorem noReader_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoReader x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noReader_guideTile μ p s i

theorem noReader_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoReader (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoReader x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoReader x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoReader x.2 := by
  cases p
  · simp [rawStorePiece, noReader_startTile, noReader_bridgeStartTile,
      noReader_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReader_northRunTile μ .even s b i
    · exact noReader_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noReader_startTile, noReader_startSecondTile,
      noReader_bridgeStartTile, noReader_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReader_northRunTile μ .odd s b i
    · exact noReader_oddTerminal μ .odd s b (a, t) h

theorem noReader_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoReader t) :
    NoReader (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact readerLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noReader_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoReader t := noReader_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noReader_tile2 <;> simp [isReaderLabel]
    · simpa only [hbridge] using noReader_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noReader_changedStoreTile μ p s b q t ht

theorem noReader_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoReader (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction

theorem noReader_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoReader (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact readerLabel_false he rfl hg } <;> try contradiction
  exact noReader_returnTile μ p s b i e g hg he

theorem noReader_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoReader t) : NoReader (changedLoTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact readerLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noReader_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoReader x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoReader x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noReader_changedReturnTile μ p s b i
    · apply noReader_tile2 <;> simp [isReaderLabel]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noReader_changedReturnTile μ p s b i

theorem noReader_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noReader_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoReader t := by
      cases p
      · exact noReader_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noReader_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noReader_changedLoTile μ p s b q t ht

theorem noReader_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction

/-- The LN incoming face fixes mode, parity and state; its read bit is unused. -/
theorem reader_receiver_ln (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role)
    (h : readerTile μ' p' s' b r xm = some (.north μ (.ln p s 0))) :
    readerTile μ' p' s' b r = readerTile μ p s false .ln := by
  cases r <;> cases b <;>
    simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
  all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Membership is decomposed by the native station source pieces. -/
theorem station_receiver_ln (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ' p' s' b)
    (h : x.2 xm = some (.north μ (.ln p s 0))) :
    x.2 = readerTile μ p s false .ln := by
  simp only [stationPiece, nativeStationPiece, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with (((hr | hs) | ht) | hg) | hf
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    exact reader_receiver_ln μ μ' p p' s s' b r h
  · exact False.elim (noReader_nativeStorePiece μ' p' s' b x hs xm (.north μ (.ln p s 0)) rfl h)
  · exact False.elim (noReader_nativeReturnPiece μ' p' s' b x ht xm (.north μ (.ln p s 0)) rfl h)
  · exact False.elim (noReader_guidePiece μ' p' (delta s' b).2 x hg xm (.north μ (.ln p s 0)) rfl h)
  · subst x
    exact False.elim (noReader_forkTile μ' p' s' b xm (.north μ (.ln p s 0)) rfl h)

/-- The PB incoming face fixes mode, parity and state; its read bit is unused. -/
theorem reader_receiver_pb (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role)
    (h : readerTile μ' p' s' b r xm = some (.north μ (.ln p s 1))) :
    readerTile μ' p' s' b r = readerTile μ p s false .pb := by
  cases r <;> cases b <;>
    simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
  all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Membership is decomposed by the native station source pieces. -/
theorem station_receiver_pb (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ' p' s' b)
    (h : x.2 xm = some (.north μ (.ln p s 1))) :
    x.2 = readerTile μ p s false .pb := by
  simp only [stationPiece, nativeStationPiece, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with (((hr | hs) | ht) | hg) | hf
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    exact reader_receiver_pb μ μ' p p' s s' b r h
  · exact False.elim (noReader_nativeStorePiece μ' p' s' b x hs xm (.north μ (.ln p s 1)) rfl h)
  · exact False.elim (noReader_nativeReturnPiece μ' p' s' b x ht xm (.north μ (.ln p s 1)) rfl h)
  · exact False.elim (noReader_guidePiece μ' p' (delta s' b).2 x hg xm (.north μ (.ln p s 1)) rfl h)
  · subst x
    exact False.elim (noReader_forkTile μ' p' s' b xm (.north μ (.ln p s 1)) rfl h)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Inventory

/-- Keyed route source roles have no reader-internal label. -/
theorem noReader_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
        NoReader (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isReaderLabel l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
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
      exact readerLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- The complete typed operational DELAY stock has exactly the native LN
receiver on the LU output glue. This is the fibre used by the driver step. -/
theorem delayFamily_reader_ln_fibre (μ : Mode) (p : Parity) (s : DState) :
    delayFamily.fibre xm (some (.north μ (.ln p s 0))) =
      {readerTile μ p s false .ln} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨μ', p', s', b, q, hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      exact Finset.mem_singleton.mpr (station_receiver_ln μ μ' p p' s s' b (q,t) hq hf)
    · obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile μ' p' (keyOf s'.val) r = t at hr
      subst t
      exact False.elim (noReader_roleTile μ' p' (keyOf s'.val) r xm (.north μ (.ln p s 0)) rfl hf)
  · intro ht
    have ht' : t = readerTile μ p s false .ln := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,false,readerPos false .ln,?_⟩
      simp [stationPiece, nativeStationPiece, readerPiece]
    · simp [readerTile, xm]

/-- The complete typed operational DELAY stock has exactly the native PB
receiver on the LN output glue. This is the fibre used by the driver step. -/
theorem delayFamily_reader_pb_fibre (μ : Mode) (p : Parity) (s : DState) :
    delayFamily.fibre xm (some (.north μ (.ln p s 1))) =
      {readerTile μ p s false .pb} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨μ', p', s', b, q, hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      exact Finset.mem_singleton.mpr (station_receiver_pb μ μ' p p' s s' b (q,t) hq hf)
    · obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile μ' p' (keyOf s'.val) r = t at hr
      subst t
      exact False.elim (noReader_roleTile μ' p' (keyOf s'.val) r xm (.north μ (.ln p s 1)) rfl hf)
  · intro ht
    have ht' : t = readerTile μ p s false .pb := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,false,readerPos false .pb,?_⟩
      simp [stationPiece, nativeStationPiece, readerPiece]
    · simp [readerTile, xm]

/-- Any reader-role classifier lifts to the complete typed DELAY inventory:
every other source piece excludes all reader-internal labels. -/
theorem delayFamily_reader_fibre (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role)
    (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hg : isReaderLabel g = true)
    (hface : readerTile μ p s b r e = some g)
    (hunique : ∀ μ' p' s' b' r', readerTile μ' p' s' b' r' e = some g →
      readerTile μ' p' s' b' r' = readerTile μ p s b r) :
    delayFamily.fibre e (some g) = {readerTile μ p s b r} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨μ',p',s',b',q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      simp only [stationPiece, nativeStationPiece, List.mem_append,
        List.mem_singleton] at hq
      rcases hq with (((hr | hs) | ht) | hg') | hfork
      · obtain ⟨r', _, heq⟩ := List.mem_map.mp hr
        have heqt := congrArg Prod.snd heq
        change readerTile μ' p' s' b' r' = t at heqt
        subst t
        exact Finset.mem_singleton.mpr (hunique μ' p' s' b' r' hf)
      · exact False.elim (noReader_nativeStorePiece μ' p' s' b' (q,t) hs e g hg hf)
      · exact False.elim (noReader_nativeReturnPiece μ' p' s' b' (q,t) ht e g hg hf)
      · exact False.elim (noReader_guidePiece μ' p' (delta s' b').2 (q,t) hg' e g hg hf)
      · have heqt := congrArg Prod.snd hfork
        change t = forkTile μ' p' s' b' at heqt
        subst t
        exact False.elim (noReader_forkTile μ' p' s' b' e g hg hf)
    · obtain ⟨⟨⟨μ',p',s'⟩,r'⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile μ' p' (keyOf s'.val) r' = t at hr
      subst t
      exact False.elim (noReader_roleTile μ' p' (keyOf s'.val) r' e g hg hf)
  · intro ht
    have ht' := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), hface⟩
    apply (mem_stationFamily_stock_iff _).mpr
    refine ⟨μ,p,s,b,readerPos b r,?_⟩
    have hr : (readerPos b r, readerTile μ p s b r) ∈ readerPiece μ p s b := by
      cases r <;> simp [readerPiece]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hr)))

/-- Complete typed DELAY receiver fibre for the source `bl` reader role. -/
theorem delayFamily_reader_bl_fibre (μ : Mode) (p : Parity) (s : DState) :
    delayFamily.fibre zp (some (.north μ (.bi p s))) =
      {readerTile μ p s false .bl} := by
  apply delayFamily_reader_fibre μ p s false .bl zp (.north μ (.bi p s)) rfl
  · rfl
  · intro μ' p' s' b' r' h
    cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Complete typed DELAY receiver fibre for the source `en` reader role. -/
theorem delayFamily_reader_en_fibre (μ : Mode) (p : Parity) (s : DState) :
    delayFamily.fibre xm (some (.north μ (.cp p s))) =
      {readerTile μ p s false .en} := by
  apply delayFamily_reader_fibre μ p s false .en xm (.north μ (.cp p s)) rfl
  · rfl
  · intro μ' p' s' b' r' h
    cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Complete typed DELAY receiver fibre for the source `branch` reader role. -/
theorem delayFamily_reader_branch_fibre (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    delayFamily.fibre (if b then ym else yp) (some (.north μ (.branch p s b))) =
      {readerTile μ p s b .branch} := by
  apply delayFamily_reader_fibre μ p s b .branch (if b then ym else yp) (.north μ (.branch p s b))
      rfl
  · cases b <;> rfl
  · intro μ' p' s' b' r' h
    cases b <;> cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Complete typed DELAY receiver fibre for the source `branchBack` reader role. -/
theorem delayFamily_reader_branchBack_fibre (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    delayFamily.fibre xp (some (.north μ (.q p s b))) =
      {readerTile μ p s b .branchBack} := by
  apply delayFamily_reader_fibre μ p s b .branchBack xp (.north μ (.q p s b)) rfl
  · cases b <;> rfl
  · intro μ' p' s' b' r' h
    cases b <;> cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Complete typed DELAY receiver fibre for the source `branchLow` reader role. -/
theorem delayFamily_reader_branchLow_fibre (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    delayFamily.fibre (if b then ym else yp) (some (.north μ (.d p s b))) =
      {readerTile μ p s b .branchLow} := by
  apply delayFamily_reader_fibre μ p s b .branchLow (if b then ym else yp) (.north μ (.d p s b)) rfl
  · cases b <;> rfl
  · intro μ' p' s' b' r' h
    cases b <;> cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

end Tile.Construction.Passes.Delay.ReaderReceivers



end

-- source: Tile.Construction.Passes.Delay.StoreReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

theorem saLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isSALabel l = false) (hg : isSALabel g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem saLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isSALabel l = false)
    (hg : isSALabel g = true) : False :=
  saLabel_ne l g hl hg (Option.some.inj he)

theorem noSA_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isSALabel g₁ = false) (h₂ : isSALabel g₂ = false) :
    NoSA (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noSA_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoSA (guideTile μ p s i) := by
  intro e g hg
  intro he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact saLabel_false he rfl hg
    | contradiction

theorem noSA_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoSA x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noSA_guideTile μ p s i

theorem noSA_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoSA (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noSA_tile2 <;> simp [isSALabel]

theorem noSA_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoSA (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noSA_tile2 <;> simp [isSALabel]

theorem noSA_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoSA (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noSA_tile2 <;> simp [isSALabel]

theorem noSA_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoSA (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noSA_tile2 <;> simp [isSALabel]

theorem noSA_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoSA x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> simp [isSALabel]

theorem noSA_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoSA x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> simp [isSALabel]

theorem noSA_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoSA (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact saLabel_false he rfl hg
    | contradiction

theorem noSA_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoSA (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact saLabel_false he rfl hg } <;> try contradiction
  exact noSA_returnTile μ p s b i e g hg he

theorem noSA_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoSA t) : NoSA (changedLoTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact saLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noSA_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoSA x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> simp [isSALabel]

theorem noSA_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoSA x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noSA_tile2 <;> simp [isSALabel]

theorem noSA_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoSA x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noSA_changedReturnTile μ p s b i
    · apply noSA_tile2 <;> simp [isSALabel]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noSA_changedReturnTile μ p s b i

theorem noSA_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoSA x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noSA_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoSA t := by
      cases p
      · exact noSA_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noSA_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noSA_changedLoTile μ p s b q t ht

theorem noSA_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoSA (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact saLabel_false he rfl hg
    | contradiction

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Inventory

/-- Keyed route source roles have no store-entry label. -/
theorem noSA_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) : NoSA (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isSALabel l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact saLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact saLabel_false he rfl hg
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
      exact saLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- The raw store source has one entry occurrence; all other source roles
exclude SA on every face. The position is retained for the north17 patch. -/
theorem rawStore_origin (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ rawStorePiece μ p s b) :
    x = (pos 0 (sourceStartY b) 0, startTile μ p s b) ∨ NoSA x.2 := by
  simp only [rawStorePiece, List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterm
  · rcases hstart with (hfirst | hsecond) | hrest
    · exact Or.inl (by simpa only [List.mem_singleton] using hfirst)
    · right
      cases p
      · simp at hsecond
      · simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hsecond
        subst x
        exact noSA_startSecondTile μ .odd s b
    · right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
      rcases hrest with rfl | rfl
      · exact noSA_bridgeStartTile μ p s b
      · exact noSA_northCornerTile μ p s b
  · right
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrun
    exact noSA_northRunTile μ p s b i
  · right
    cases p
    · exact noSA_evenTerminal μ .even s b x (by simpa using hterm)
    · exact noSA_oddTerminal μ .odd s b x (by simpa using hterm)

/-- North17 edits affect only vertical faces, so the SA receiver face is
unchanged at every raw store position. -/
theorem changedStore_xp (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    changedStoreTile μ p s b q t xp = t xp := by
  simp [changedStoreTile, xp, yp, ym]

/-- The entry cell lies on layer zero; the north17 store patch acts on
layer two. Thus the entire physical entry tile is preserved. -/
theorem changedStore_entry (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    changedStoreTile μ p s b (pos 0 (sourceStartY b) 0) (startTile μ p s b) =
      startTile μ p s b := by
  have hne (x y : Int) : pos 0 (sourceStartY b) 0 ≠ pos x y 2 := by
    intro he
    have hz := congrFun he 2
    change (0 : Int) = 2 at hz
    omega
  funext e
  simp [changedStoreTile, hne]

/-- The SA source wire retains the complete current station parameters. -/
theorem start_receiver_sa (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b b' : Bool)
    (hf : startTile μ' p' s' b' xp = some (.north μ (.sa p s b))) :
    μ' = μ ∧ p' = p ∧ s' = s ∧ b' = b := by
  have h : some (Tile.Construction.Passes.Delay.Core.Label.north μ' (.sa p' s' b')) =
      some (.north μ (.sa p s b)) := by
    cases p' <;> simpa [startTile, tile2, xp] using hf
  simpa using h

/-- Classification of a translated raw member uses the retained layer-zero
position to remove the native patch after the SA face fixes its parameters. -/
theorem translatedStore_receiver_sa (μ μ' : Mode) (p p' : Parity)
    (s s' : DState) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hraw : (q,t) ∈ rawStorePiece μ' p' s' b')
    (hf : changedStoreTile μ' p' s' b' q t xp = some (.north μ (.sa p s b))) :
    changedStoreTile μ' p' s' b' q t = startTile μ p s b := by
  rw [changedStore_xp] at hf
  rcases rawStore_origin μ' p' s' b' (q,t) hraw with he | hn
  · have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos 0 (sourceStartY b') 0 at hq
    change t = startTile μ' p' s' b' at ht
    subst q; subst t
    obtain ⟨rfl,rfl,rfl,rfl⟩ := start_receiver_sa μ μ' p p' s s' b b' hf
    exact changedStore_entry _ _ _ _
  · exact False.elim (hn xp (.north μ (.sa p s b)) rfl hf)

/-- Native bridge insertion does not add SA receivers. -/
theorem nativeStore_receiver_sa (μ μ' : Mode) (p p' : Parity)
    (s s' : DState) (b b' : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStorePiece μ' p' s' b')
    (hf : x.2 xp = some (.north μ (.sa p s b))) : x.2 = startTile μ p s b := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p') (sourceStoreY (delta s' b').1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, xp, ym, yp] at hf
    · exact translatedStore_receiver_sa μ μ' p p' s s' b b' _ t (by simpa only [hbridge] using hraw)
        hf
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    exact translatedStore_receiver_sa μ μ' p p' s s' b b' q t hraw hf

/-- Reader SA labels are emitted on xm and never received on xp. -/
theorem reader_noSA_xp (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b b' : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role) :
    readerTile μ' p' s' b' r xp ≠ some (.north μ (.sa p s b)) := by
  cases b' <;> cases r <;> simp [readerTile, xp, xm, ym, yp, zp, zm]

/-- Only the native store component of a station receives SA on xp. -/
theorem station_receiver_sa (μ μ' : Mode) (p p' : Parity)
    (s s' : DState) (b b' : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ' p' s' b')
    (hf : x.2 xp = some (.north μ (.sa p s b))) : x.2 = startTile μ p s b := by
  simp only [stationPiece, nativeStationPiece, List.mem_append, List.mem_singleton] at hx
  rcases hx with (((hr | hs) | ht) | hg) | hfork
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    exact False.elim (reader_noSA_xp μ μ' p p' s s' b b' r hf)
  · exact nativeStore_receiver_sa μ μ' p p' s s' b b' x hs hf
  · exact False.elim (noSA_nativeReturnPiece μ' p' s' b' x ht xp _ rfl hf)
  · exact False.elim (noSA_guidePiece μ' p' (delta s' b').2 x hg xp _ rfl hf)
  · subst x
    exact False.elim (noSA_forkTile μ' p' s' b' xp _ rfl hf)

/-- The unchanged entry tile occurs in the native store path. -/
theorem startTile_mem_nativeStore (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∃ q, (q, startTile μ p s b) ∈ nativeStorePiece μ p s b := by
  refine ⟨northShift (sourceStoreY (delta s b).1) (pos 0 (sourceStartY b) 0), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(pos 0 (sourceStartY b) 0, startTile μ p s b), ?_, ?_⟩
  · simp [rawStorePiece]
  · simp only [changedStore_entry]
    split_ifs <;> simp

/-- The complete typed joint DELAY family has exactly the source startTile
receiver for the reader-to-store SA wire. -/
theorem delayFamily_store_sa_fibre (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    delayFamily.fibre xp (some (.north μ (.sa p s b))) = {startTile μ p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨μ',p',s',b',q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      exact Finset.mem_singleton.mpr (station_receiver_sa μ μ' p p' s s' b b' (q,t) hq hf)
    · obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile μ' p' (keyOf s'.val) r = t at hr
      subst t
      exact False.elim (noSA_roleTile μ' p' (keyOf s'.val) r xp _ rfl hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      obtain ⟨q,hq⟩ := startTile_mem_nativeStore μ p s b
      refine ⟨μ,p,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · cases p <;> simp [startTile, tile2, xp]

end Tile.Construction.Passes.Delay.StoreReceivers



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

theorem nativeStorePositions_nodup (p : Parity) (b w : Bool) :
    (nativeStorePositions p b w).Nodup := by
  cases p <;> cases b <;> cases w <;>
    decide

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

/-- Four parity/write coordinate cases, with no state or tile labels. -/
theorem nativeReturnPositions_nodup (p : Parity) (w : Bool) :
    (nativeReturnPositions p w).Nodup := by
  cases p <;> cases w <;>
    decide

theorem localMoves_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst =
      stationPositions p b (delta s b).1 := by
  simp only [localMoves, stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, nativeReturn_positions]
  rfl

theorem readerCells_nodup (b : Bool) :
    (readerPositions b).Nodup := by
  cases b <;> decide

theorem guideCells_nodup : guidePositions.Nodup := by
  decide

theorem guideForkPositions_nodup :
    (guidePositions ++ [pos 31 1 0]).Nodup := by
  apply List.Nodup.append guideCells_nodup (by simp)
  apply List.disjoint_left.mpr
  intro q hq hsingle
  simp only [List.mem_singleton] at hsingle
  subst q
  exact (by decide : pos 31 1 0 ∉ guidePositions) hq

theorem readerStore_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeStorePositions p b w) := by
  have hall : (readerPositions b).all (fun q =>
      decide (q ∉ nativeStorePositions p b w)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ nativeStorePositions p b w := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hall q hq
  exact hnot hq'

theorem disjoint_of_all {xs ys : List (Position 3)}
    (h : xs.all (fun q => decide (q ∉ ys)) = true) :
    List.Disjoint xs ys := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ ys := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq
  exact hnot hq'

theorem readerReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem readerGuideFork_disjoint (b : Bool) :
    List.Disjoint (readerPositions b) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases b <;> decide

theorem storeReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem storePositions_x_upper (p : Parity) (b w : Bool) :
    ∀ q ∈ nativeStorePositions p b w, q 0 ≤ 2 := by
  have h : (nativeStorePositions p b w).all (fun q => decide (q 0 ≤ 2)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem returnPositions_x_upper (p : Parity) (w : Bool) :
    ∀ q ∈ nativeReturnPositions p w, q 0 ≤ 7 := by
  have h : (nativeReturnPositions p w).all (fun q => decide (q 0 ≤ 7)) = true := by
    cases p <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem guideFork_x_lower :
    ∀ q ∈ guidePositions ++ [pos 31 1 0], 8 ≤ q 0 := by
  have h : (guidePositions ++ [pos 31 1 0]).all (fun q => decide (8 ≤ q 0)) = true := by
    decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem storeGuideFork_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hstore hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := storePositions_x_upper p b w q hstore
  omega

theorem returnGuideFork_disjoint (p : Parity) (w : Bool) :
    List.Disjoint (nativeReturnPositions p w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hreturn hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := returnPositions_x_upper p w q hreturn
  omega

theorem stationPositions_nodup (p : Parity) (b w : Bool) :
    (stationPositions p b w).Nodup := by
  simp only [stationPositions, List.append_assoc]
  apply List.Nodup.append (readerCells_nodup b)
  · apply List.Nodup.append (nativeStorePositions_nodup p b w)
    · apply List.Nodup.append (nativeReturnPositions_nodup p w)
        guideForkPositions_nodup (returnGuideFork_disjoint p w)
    · apply List.disjoint_left.mpr
      intro q hstore htail
      rcases List.mem_append.mp htail with hreturn | hguide
      · exact (List.disjoint_left.mp (storeReturn_disjoint p b w)) hstore hreturn
      · exact (List.disjoint_left.mp (storeGuideFork_disjoint p b w)) hstore hguide
  · apply List.disjoint_left.mpr
    intro q hreader htail
    rcases List.mem_append.mp htail with hstore | htail
    · exact (List.disjoint_left.mp (readerStore_disjoint p b w)) hreader hstore
    rcases List.mem_append.mp htail with hreturn | hguide
    · exact (List.disjoint_left.mp (readerReturn_disjoint p b w)) hreader hreturn
    · exact (List.disjoint_left.mp (readerGuideFork_disjoint b)) hreader hguide

/-- The complete station's actual source positions satisfy the driver Nodup
premise without evaluating any tile stock or control-state table. -/
theorem localMoves_positions_nodup
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((localMoves μ p s b).map Prod.fst).Nodup := by
  rw [localMoves_positions]
  exact stationPositions_nodup p b (delta s b).1

end Tile.Construction.Passes.Delay.Positions



end

-- source: Tile.Construction.Passes.Delay.ReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReaderRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.ReaderReceivers

open Tile.Construction.Passes.Delay.StoreReceivers

open Tile.Construction.Passes.Delay.Store

/-- Convert one source face-fibre equation and its occupied side faces into
the canonical route check used by the actual pass driver. -/
theorem localStep_of_fibre (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (occupied : Finset (Position 3))
    (current next : PhysicalMove 3 Label) (out : Direction 3)
    (glue : Label)
    (hpos : nbr current.1 out = next.1)
    (hvacant : next.1 ∉ occupied)
    (hface : current.2 out = some glue)
    (hfibre : delayFamily.fibre out.opposite (some glue) = {next.2})
    (hside : ∀ d, d ≠ out →
      nbr current.1 d ∈ occupied ∨ current.2 d = none) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨current, out, next⟩ := by
  refine ⟨hpos, hvacant, ?_, ?_⟩
  · simp only [indexedIncoming, hface, hpositive, ↓reduceIte]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (out.opposite, some glue) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, hfibre]
  · intro d hne
    rcases hside d hne with hblocked | hblank
    · exact Or.inl hblocked
    · exact Or.inr (by simp [indexedIncoming, hblank])

theorem lu_ln_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ occupied)
    (hln : pos 0 1 1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .lu, readerTile μ p s b .lu), xp,
        (readerPos b .ln, readerTile μ p s b .ln)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change nbr (pos (-1) 1 1) xp = pos 0 1 1
    decide
  · simpa [readerPos] using hln
  · change indexedIncoming S (canonicalIndex S.tileSet)
      (readerTile μ p s b .lu) xp = {readerTile μ p s b .ln}
    have hface : readerTile μ p s b .lu xp =
        some (.north μ (.ln p s 0)) := by simp [readerTile, xp, zm]
    have hop : xp.opposite = xm := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (xm, some (.north μ (.ln p s 0))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_reader_ln_fibre]
    simp [readerTile]
  · intro direction hne
    by_cases hz : direction = zm
    · left
      subst direction
      change nbr (pos (-1) 1 1) zm ∈ occupied
      have hgeom : nbr (pos (-1) 1 1) zm = pos (-1) 1 0 := by decide
      rw [hgeom]
      exact hparent
    · right
      simp [indexedIncoming, readerTile, hne, hz]

/-- The second reader edge uses the other serial LN label; its previous
source cell blocks the back direction. -/
theorem ln_pb_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos (-1) 1 1 ∈ occupied)
    (hpb : pos 1 1 1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .ln, readerTile μ p s b .ln), xp,
        (readerPos b .pb, readerTile μ p s b .pb)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change nbr (pos 0 1 1) xp = pos 1 1 1
    decide
  · simpa [readerPos] using hpb
  · change indexedIncoming S (canonicalIndex S.tileSet)
      (readerTile μ p s b .ln) xp = {readerTile μ p s b .pb}
    have hface : readerTile μ p s b .ln xp =
        some (.north μ (.ln p s 1)) := by simp [readerTile, xp, xm]
    have hop : xp.opposite = xm := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (xm, some (.north μ (.ln p s 1))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_reader_pb_fibre]
    simp [readerTile]
  · intro direction hne
    by_cases hxm : direction = xm
    · left
      subst direction
      change nbr (pos 0 1 1) xm ∈ occupied
      have hgeom : nbr (pos 0 1 1) xm = pos (-1) 1 1 := by decide
      rw [hgeom]
      exact hprev
    · right
      simp [indexedIncoming, readerTile, hne, hxm]

theorem pb_bl_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos 0 1 1 ∈ occupied)
    (hbl : pos 1 1 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .pb, readerTile μ p s b .pb), zm,
        (readerPos b .bl, readerTile μ p s b .bl)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .pb, readerTile μ p s b .pb)
    (readerPos b .bl, readerTile μ p s b .bl) zm (.north μ (.bi p s))
  · change nbr (pos 1 1 1) zm = pos 1 1 0
    decide
  · simpa [readerPos] using hbl
  · simp [readerTile, zm, xm]
  · simpa [readerTile, show zm.opposite = zp by decide] using
      delayFamily_reader_bl_fibre μ p s
  · intro d hne
    by_cases hxm : d = xm
    · left
      subst d
      change nbr (pos 1 1 1) xm ∈ occupied
      have hgeom : nbr (pos 1 1 1) xm = pos 0 1 1 := by decide
      rw [hgeom]
      exact hprev
    · right
      simp [readerTile, hne, hxm]

theorem bl_en_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos 1 1 1 ∈ occupied)
    (hen : pos 2 1 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .bl, readerTile μ p s b .bl), xp,
        (readerPos b .en, readerTile μ p s b .en)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .bl, readerTile μ p s b .bl)
    (readerPos b .en, readerTile μ p s b .en) xp (.north μ (.cp p s))
  · change nbr (pos 1 1 0) xp = pos 2 1 0
    decide
  · simpa [readerPos] using hen
  · simp [readerTile, xp, zp]
  · simpa [readerTile, show xp.opposite = xm by decide] using
      delayFamily_reader_en_fibre μ p s
  · intro d hne
    by_cases hzp : d = zp
    · left
      subst d
      change nbr (pos 1 1 0) zp ∈ occupied
      have hgeom : nbr (pos 1 1 0) zp = pos 1 1 1 := by decide
      rw [hgeom]
      exact hprev
    · right
      simp [indexedIncoming, readerTile, hne, hzp]

/-- The unchosen reader branch is occupied by the carried read guard. -/
theorem en_branch_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos 1 1 0 ∈ occupied)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ occupied)
    (hbranch : readerPos b .branch ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .en, readerTile μ p s b .en),
        (if b then yp else ym),
        (readerPos b .branch, readerTile μ p s b .branch)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .en, readerTile μ p s b .en)
    (readerPos b .branch, readerTile μ p s b .branch)
    (if b then yp else ym) (.north μ (.branch p s b))
  · change nbr (pos 2 1 0) (if b then yp else ym) =
      pos 2 (branchY b) 0
    cases b <;> decide
  · exact hbranch
  · cases b <;> simp [readerTile, ym, yp, xm]
  · simpa [readerTile, show (if b then yp else ym).opposite =
      (if b then ym else yp) by cases b <;> decide] using
      delayFamily_reader_branch_fibre μ p s b
  · intro d hne
    by_cases hxm : d = xm
    · left
      subst d
      change nbr (pos 2 1 0) xm ∈ occupied
      have hgeom : nbr (pos 2 1 0) xm = pos 1 1 0 := by decide
      rw [hgeom]
      exact hprev
    · by_cases hother : d = (if b then ym else yp)
      · left
        subst d
        have hgeom : nbr (readerPos b .en) (if b then ym else yp) =
            pos 2 (if b then 0 else 2) 0 := by cases b <;> decide
        rw [hgeom]
        exact hguard
      · right
        cases b with
        | false =>
            have hne' : d ≠ ym := by simpa using hne
            have hother' : d ≠ yp := by simpa using hother
            simp [readerTile, hxm, hne', hother']
        | true =>
            have hne' : d ≠ yp := by simpa using hne
            have hother' : d ≠ ym := by simpa using hother
            simp [readerTile, hxm, hne', hother']

/-- The selected branch turns west into its return cell. -/
theorem branch_back_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos 2 1 0 ∈ occupied)
    (hback : readerPos b .branchBack ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .branch, readerTile μ p s b .branch), xm,
        (readerPos b .branchBack, readerTile μ p s b .branchBack)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .branch, readerTile μ p s b .branch)
    (readerPos b .branchBack, readerTile μ p s b .branchBack)
    xm (.north μ (.q p s b))
  · change nbr (pos 2 (branchY b) 0) xm = pos 1 (branchY b) 0
    cases b <;> decide
  · exact hback
  · cases b <;> simp [readerTile, xm, ym, yp]
  · simpa [readerTile, show xm.opposite = xp by decide] using
      delayFamily_reader_branchBack_fibre μ p s b
  · intro d hne
    by_cases hother : d = (if b then ym else yp)
    · left
      subst d
      have hgeom : nbr (readerPos b .branch) (if b then ym else yp) =
          pos 2 1 0 := by cases b <;> decide
      rw [hgeom]
      exact hprev
    · right
      cases b with
      | false =>
          have hne' : d ≠ xm := by simpa using hne
          have hother' : d ≠ yp := by simpa using hother
          simp [readerTile, hne', hother']
      | true =>
          have hne' : d ≠ xm := by simpa using hne
          have hother' : d ≠ ym := by simpa using hother
          simp [readerTile, hne', hother']

/-- The return cell turns away from the selected branch. -/
theorem back_low_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : readerPos b .branch ∈ occupied)
    (hlow : readerPos b .branchLow ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .branchBack, readerTile μ p s b .branchBack),
        (if b then yp else ym),
        (readerPos b .branchLow, readerTile μ p s b .branchLow)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .branchBack, readerTile μ p s b .branchBack)
    (readerPos b .branchLow, readerTile μ p s b .branchLow)
    (if b then yp else ym) (.north μ (.d p s b))
  · change nbr (pos 1 (branchY b) 0) (if b then yp else ym) =
      pos 1 (if b then 3 else -1) 0
    cases b <;> decide
  · exact hlow
  · cases b <;> simp [readerTile, xm, xp, ym, yp]
  · simpa [readerTile, show (if b then yp else ym).opposite =
      (if b then ym else yp) by cases b <;> decide] using
      delayFamily_reader_branchLow_fibre μ p s b
  · intro d hne
    by_cases hxp : d = xp
    · left
      subst d
      have hgeom : nbr (readerPos b .branchBack) xp =
          readerPos b .branch := by cases b <;> decide
      rw [hgeom]
      exact hprev
    · right
      cases b with
      | false =>
          have hne' : d ≠ ym := by simpa using hne
          simp [readerTile, hxp, hne']
      | true =>
          have hne' : d ≠ yp := by simpa using hne
          simp [readerTile, hxp, hne']

/-- The last reader cell enters the native store at its source start. -/
theorem low_store_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : readerPos b .branchBack ∈ occupied)
    (hstart : pos 0 (sourceStartY b) 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .branchLow, readerTile μ p s b .branchLow), xm,
        (pos 0 (sourceStartY b) 0, startTile μ p s b)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .branchLow, readerTile μ p s b .branchLow)
    (pos 0 (sourceStartY b) 0, startTile μ p s b)
    xm (.north μ (.sa p s b))
  · change nbr (pos 1 (if b then 3 else -1) 0) xm =
      pos 0 (sourceStartY b) 0
    cases b <;> decide
  · exact hstart
  · cases b <;> simp [readerTile, xm, ym, yp]
  · simpa [readerTile, show xm.opposite = xp by decide] using
      delayFamily_store_sa_fibre μ p s b
  · intro d hne
    by_cases hother : d = (if b then ym else yp)
    · left
      subst d
      have hgeom : nbr (readerPos b .branchLow) (if b then ym else yp) =
          readerPos b .branchBack := by cases b <;> decide
      rw [hgeom]
      exact hprev
    · right
      cases b with
      | false =>
          have hne' : d ≠ xm := by simpa using hne
          have hother' : d ≠ yp := by simpa using hother
          simp [readerTile, hne', hother']

      | true =>
          have hne' : d ≠ xm := by simpa using hne
          have hother' : d ≠ ym := by simpa using hother
          simp [readerTile, hne', hother']

/-- The exact reader entry route, including its native store start. -/
theorem readerStore_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ occupied)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ occupied)
    (hreaderVac : ∀ r : Role, readerPos b r ∉ occupied)
    (hstartVac : pos 0 (sourceStartY b) 0 ∉ occupied) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      (readerStoreRoute μ p s b) := by
  have hln := hreaderVac .ln
  have hpb := hreaderVac .pb
  have hbl := hreaderVac .bl
  have hen := hreaderVac .en
  have hbranch := hreaderVac .branch
  have hback := hreaderVac .branchBack
  have hlow := hreaderVac .branchLow
  simp only [readerStoreRoute, RouteOK]
  refine ⟨⟨xp, lu_ln_localStep S hstock hpositive μ p s b occupied hparent hln⟩,
    ⟨⟨xp, ln_pb_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    ⟨⟨zm, pb_bl_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    ⟨⟨xp, bl_en_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    ⟨⟨if b then yp else ym,
      en_branch_localStep S hstock hpositive μ p s b _ ?_ ?_ ?_⟩,
    ⟨⟨xm, branch_back_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    ⟨⟨if b then yp else ym,
      back_low_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    ⟨⟨xm, low_store_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals
    simp only [Finset.mem_insert]
    cases b <;> simp_all [readerPos, branchY, sourceStartY, pos]

end Tile.Construction.Passes.Delay.ReaderRoute



end

-- source: Tile.Construction.Passes.Delay.StoreRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRoute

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

theorem storeWireLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isStoreWire l = false) (hg : isStoreWire g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem storeWireLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isStoreWire l = false)
    (hg : isStoreWire g = true) : False :=
  storeWireLabel_ne l g hl hg (Option.some.inj he)

theorem noStoreWire_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isStoreWire g₁ = false) (h₂ : isStoreWire g₂ = false) :
    NoStoreWire (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noStoreWire_readerTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role) :
    NoStoreWire (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact storeWireLabel_false he rfl hg
      | contradiction

theorem noStoreWire_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoStoreWire (guideTile μ p s i) := by
  intro e g hg he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact storeWireLabel_false he rfl hg
    | contradiction

theorem noStoreWire_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoStoreWire (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact storeWireLabel_false he rfl hg
    | contradiction

theorem noStoreWire_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoStoreWire (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact storeWireLabel_false he rfl hg } <;> try contradiction
  exact noStoreWire_returnTile μ p s b i e g hg he

theorem noStoreWire_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoStoreWire t) : NoStoreWire (changedLoTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact storeWireLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noStoreWire_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoStoreWire x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noStoreWire_tile2 <;> simp [isStoreWire]

theorem noStoreWire_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoStoreWire x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noStoreWire_tile2 <;> simp [isStoreWire]

theorem noStoreWire_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoStoreWire x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noStoreWire_changedReturnTile μ p s b i
    · apply noStoreWire_tile2 <;> simp [isStoreWire]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noStoreWire_changedReturnTile μ p s b i

theorem noStoreWire_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoStoreWire x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noStoreWire_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoStoreWire t := by
      cases p
      · exact noStoreWire_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noStoreWire_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noStoreWire_changedLoTile μ p s b q t ht

theorem noStoreWire_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoStoreWire (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact storeWireLabel_false he rfl hg
    | contradiction

theorem noStoreWire_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
        NoStoreWire (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isStoreWire l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact storeWireLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact storeWireLabel_false he rfl hg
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
      exact storeWireLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- A stock tile receiving a store-internal wire comes from a native store
piece. Source occurrence indices may alias the same physical tile. -/
theorem store_receiver_source (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ delayFamily.stock) (e : Direction 3)
    (g : Tile.Construction.Passes.Delay.Core.Label) (hg : isStoreWire g = true)
    (hf : t e = some g) :
    ∃ (μ : Mode) (p : Parity) (s : DState) (b : Bool)
      (q : Position 3),
      (q,t) ∈ nativeStorePiece μ p s b := by
  rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨μ,p,s,b,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
    simp only [stationPiece, nativeStationPiece, List.mem_append,
      List.mem_singleton] at hq
    rcases hq with (((hreader | hstore) | hreturn) | hguide) | hfork
    · obtain ⟨r, _, htile⟩ := List.mem_map.mp hreader
      have he : readerTile μ p s b r = t := congrArg Prod.snd htile
      rw [← he] at hf
      exact False.elim (noStoreWire_readerTile μ p s b r e g hg hf)
    · exact ⟨μ,p,s,b,q,hstore⟩
    · exact False.elim (noStoreWire_nativeReturnPiece μ p s b (q,t) hreturn e g hg hf)
    · obtain ⟨i,_,htile⟩ := List.mem_map.mp hguide
      have he : guideTile μ p (delta s b).2 i = t := congrArg Prod.snd htile
      rw [← he] at hf
      exact False.elim (noStoreWire_guideTile μ p (delta s b).2 i e g hg hf)
    · have he : t = forkTile μ p s b := congrArg Prod.snd hfork
      rw [he] at hf
      exact False.elim (noStoreWire_forkTile μ p s b e g hg hf)
  · obtain ⟨⟨⟨μ,p,s⟩,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf s.val) r = t at he
    rw [← he] at hf
    exact False.elim (noStoreWire_roleTile μ p (keyOf s.val) r e g hg hf)

end Tile.Construction.Passes.Delay.StoreRoute



end

-- source: Tile.Construction.Passes.Delay.StoreDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreReceivers

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreRoute

/-- The only data carried by the odd second-start incoming port is the
source mode and semantic transition. -/
theorem startSecond_saSa2_parameters (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (hf : startSecondTile μ p s b xp = some (.north μ₀ (.store tr₀ .saSa2))) :
    μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  simpa [startSecondTile, tile2, xp] using hf

theorem other_xp_any (μ μ₀ : Mode) (p : Parity) (s : DState) (b : Bool)
    (tr₀ : Transition) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t = startTile μ p s b ∨ t = bridgeStartTile μ p s b ∨
      t = northCornerTile μ p s b ∨
      (∃ i : Fin (northRunCount b (delta s b).1), t = northRunTile μ p s b i)) :
    t xp ≠ some (.north μ₀ (.store tr₀ .saSa2)) := by
  rcases ht with rfl | rfl | rfl | ⟨i,rfl⟩
  · cases p <;> simp [startTile, tile2, xp, xm, zp]
  all_goals simp [bridgeStartTile, northCornerTile, northRunTile,
      tile2, xp, xm, zm, yp, ym]

theorem even_terminal_xp_any (μ μ₀ : Mode) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ evenTerminal μ .even s b) :
    x.2 xp ≠ some (.north μ₀ (.store tr₀ .saSa2)) := by
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, xp, xm, zm, zp, ym]

theorem odd_terminal_xp_any (μ μ₀ : Mode) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ oddTerminal μ .odd s b) :
    x.2 xp ≠ some (.north μ₀ (.store tr₀ .saSa2)) := by
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, xp, xm, zm, zp, ym]

/-- A source `.saSa2` receiver keeps exactly the transition encoded by its
face, without assuming that it equals the queried station parameters. -/
theorem rawStore_saSa2_any (μ μ₀ : Mode) (p : Parity) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 xp = some (.north μ₀ (.store tr₀ .saSa2))) :
    p = .odd ∧ x = (pos (-1) (sourceStartY b) 0, startSecondTile μ p s b) ∧
      μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  cases p
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals exact False.elim (other_xp_any μ μ₀ .even s b tr₀ _ (by simp) hf)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_xp_any μ μ₀ .even s b tr₀ _
        (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (even_terminal_xp_any μ μ₀ s b tr₀ x hterm hf)
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp only [List.mem_append, beq_self_eq_true, ↓reduceIte,
        List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hstart
      rcases hstart with (hfirst | hsecond) | hthird | hfourth
      · subst x
        exact False.elim (other_xp_any μ μ₀ .odd s b tr₀ _ (Or.inl rfl) hf)
      · subst x
        obtain ⟨rfl, htr⟩ := startSecond_saSa2_parameters μ μ₀ .odd s b tr₀ hf
        exact ⟨rfl, rfl, rfl, htr⟩
      · subst x
        exact False.elim (other_xp_any μ μ₀ .odd s b tr₀ _
          (Or.inr (Or.inl rfl)) hf)
      · subst x
        exact False.elim (other_xp_any μ μ₀ .odd s b tr₀ _
          (Or.inr (Or.inr (Or.inl rfl))) hf)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_xp_any μ μ₀ .odd s b tr₀ _
        (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (odd_terminal_xp_any μ μ₀ s b tr₀ x hterm hf)

/-- The native bridge cannot create an extra `.saSa2` receiver; the
surviving tile and encoded transition come from the odd source start. -/
theorem nativeStore_saSa2_any (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 xp = some (.north μ₀ (.store tr₀ .saSa2))) :
    p = .odd ∧ x.2 = startSecondTile μ p s b ∧
      μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, xp, ym, yp] at hf
    · change changedStoreTile μ p s b _ t xp = _ at hf
      rw [changedStore_xp] at hf
      obtain ⟨hp, he, hm, htr⟩ := rawStore_saSa2_any μ μ₀ p s b tr₀
        (q,t) (by simpa only [hbridge] using hraw) hf
      have hq := congrArg Prod.fst he
      change q = pos (-1) (sourceStartY b) 0 at hq
      rw [hbridge] at hq
      have hz := congrFun hq 2
      change (2 : Int) = 0 at hz
      omega
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t xp = _ at hf
    rw [changedStore_xp] at hf
    obtain ⟨hp, he, hm, htr⟩ := rawStore_saSa2_any μ μ₀ p s b tr₀ (q,t) hraw hf
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (-1) (sourceStartY b) 0 at hq
    change t = startSecondTile μ p s b at ht
    subst q; subst t
    exact ⟨hp, by simp [changedStoreTile, pos, yp, ym], hm, htr⟩

/-- The source odd second start survives the native north17 translation. -/
theorem startSecond_mem_nativeStore (μ : Mode) (s : DState) (b : Bool) :
    ∃ q, (q, startSecondTile μ .odd s b) ∈ nativeStorePiece μ .odd s b := by
  let q := pos (-1) (sourceStartY b) 0
  let y := sourceStoreY (delta s b).1
  refine ⟨northShift y q, List.mem_flatMap.mpr ?_⟩
  refine ⟨(q, startSecondTile μ .odd s b), ?_, ?_⟩
  · simp [rawStorePiece, q]
  · simp [q, y, changedStoreTile, pos, yp, ym]

/-- Exact typed whole-family receiver fibre of the odd reader/store handoff.
The transition record itself fixes parity, current state and read bit. -/
theorem delayFamily_store_saSa2_fibre (μ : Mode) (s : DState) (b : Bool) :
    delayFamily.fibre xp (some (.north μ (.store (transitionOf .odd s b) .saSa2))) =
      {startSecondTile μ .odd s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht xp
      (.north μ (.store (transitionOf .odd s b) .saSa2)) rfl hf
    obtain ⟨hp,he,hm,htr⟩ := nativeStore_saSa2_any μ' μ p' s' b'
      (transitionOf .odd s b) (q,t) hq hf
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      obtain ⟨q,hq⟩ := startSecond_mem_nativeStore μ s b
      refine ⟨μ,.odd,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · simp [startSecondTile, tile2, xp]

/-- Source odd parity places the second start tile immediately west of the
first; the parent to the east blocks its other occupied face. -/
theorem odd_startSecond_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos 1 (sourceStartY b) 0 ∈ occupied)
    (hvacant : pos (-1) (sourceStartY b) 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 0 (sourceStartY b) 0, startTile μ .odd s b), xm,
        (pos (-1) (sourceStartY b) 0, startSecondTile μ .odd s b)⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos 0 (sourceStartY b) 0) xm = pos (-1) (sourceStartY b) 0
    cases b <;> decide
  · have hface : startTile μ .odd s b xm =
        some (.north μ (.store (transitionOf .odd s b) .saSa2)) := by
      simp [startTile, tile2, xm, xp]
    have hop : xm.opposite = xp := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (xp, some (.north μ (.store (transitionOf .odd s b) .saSa2))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_store_saSa2_fibre]
  · intro d hne
    by_cases hxp : d = xp
    · left
      subst d
      have hgeom : nbr (pos 0 (sourceStartY b) 0) xp =
          pos 1 (sourceStartY b) 0 := by
        cases b <;> decide
      rw [hgeom]
      exact hparent
    · right
      simp [indexedIncoming, startTile, tile2, hne, hxp]

end Tile.Construction.Passes.Delay.StoreDecoder



end

-- source: Tile.Construction.Passes.Delay.StorePrefix
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StorePrefix

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.StoreDecoder

open Tile.Construction.Passes.Delay.Inventory

/-- The tenth source placement is the odd second start tile. -/
theorem oddReaderStorePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ occupied)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ occupied)
    (hreaderVac : ∀ r : Role, readerPos b r ∉ occupied)
    (hstartVac : pos 0 (sourceStartY b) 0 ∉ occupied)
    (hsecondVac : pos (-1) (sourceStartY b) 0 ∉ occupied) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      (oddReaderStorePrefix μ s b) := by
  have hln := hreaderVac .ln
  have hpb := hreaderVac .pb
  have hbl := hreaderVac .bl
  have hen := hreaderVac .en
  have hbranch := hreaderVac .branch
  have hback := hreaderVac .branchBack
  have hlow := hreaderVac .branchLow
  simp only [oddReaderStorePrefix, readerStoreRoute, List.append, RouteOK]
  refine ⟨⟨xp, lu_ln_localStep S hstock hpositive μ .odd s b occupied hparent hln⟩,
    ⟨⟨xp, ln_pb_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨zm, pb_bl_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨xp, bl_en_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨if b then yp else ym,
      en_branch_localStep S hstock hpositive μ .odd s b _ ?_ ?_ ?_⟩,
    ⟨⟨xm, branch_back_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨if b then yp else ym,
      back_low_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨xm, low_store_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨xm, odd_startSecond_localStep S hstock hpositive μ s b _ ?_ ?_⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals
    simp only [Finset.mem_insert]
    cases b <;> simp_all [readerPos, branchY, sourceStartY, pos]

theorem readerRisePrefix_split (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (readerRisePrefix μ p s b).dropLast ++ [riseMove μ p s b] =
      readerRisePrefix μ p s b := by
  cases p <;> simp [readerRisePrefix,oddReaderStorePrefix,readerStoreRoute,riseMove,storeX]

/-- Reuse the reader route and the existing odd optional-cell proof. -/
theorem readerRisePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (A : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ A)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ A)
    (hreaderVac : ∀ r : Role, readerPos b r ∉ A)
    (hstartVac : pos 0 (sourceStartY b) 0 ∉ A)
    (hsecondVac : p = .odd → pos (-1) (sourceStartY b) 0 ∉ A) :
    RouteOK S (canonicalIndex S.tileSet) A (readerRisePrefix μ p s b) := by
  cases p with
  | even =>
    exact readerStore_route S hstock hpositive μ .even s b A
      hparent hguard hreaderVac hstartVac
  | odd =>
    exact oddReaderStorePrefix_route S hstock hpositive μ s b A
      hparent hguard hreaderVac hstartVac (hsecondVac rfl)

end Tile.Construction.Passes.Delay.StorePrefix



end

-- source: Tile.Construction.Passes.Delay.StoreBridge
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreBridge

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreRoute

open Tile.Construction.Passes.Delay.StoreReceivers

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreDecoder

theorem other_zm (μ μ₀ : Mode) (p : Parity) (s : DState) (b : Bool)
    (tr₀ : Transition) (t : PhysicalTile 3 Label)
    (ht : t = startTile μ p s b ∨ t = startSecondTile μ p s b ∨
      t = northCornerTile μ p s b ∨
      (∃ i : Fin (northRunCount b (delta s b).1), t = northRunTile μ p s b i)) :
    t zm ≠ some (.north μ₀ (.store tr₀ .saSb)) := by
  rcases ht with rfl | rfl | rfl | ⟨i,rfl⟩
  · cases p <;> simp [startTile, tile2, zm, xp, xm, zp]
  all_goals simp [startSecondTile, northCornerTile, northRunTile,
    tile2, zm, xp, xm, yp, ym, zp]

theorem even_terminal_zm (μ μ₀ : Mode) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ evenTerminal μ .even s b) :
    x.2 zm ≠ some (.north μ₀ (.store tr₀ .saSb)) := by
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, zm, xp, xm, zp, ym]

theorem odd_terminal_zm (μ μ₀ : Mode) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ oddTerminal μ .odd s b) :
    x.2 zm ≠ some (.north μ₀ (.store tr₀ .saSb)) := by
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, zm, xp, xm, zp, ym]

theorem changedStore_zm (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label) :
    changedStoreTile μ p s b q t zm = t zm := by
  simp [changedStoreTile, zm, yp, ym]

/-- Among a raw native store source path, only its bridge-start tile receives
an `.saSb` wire on zm, for either parity. -/
theorem rawStore_saSb_any (μ μ₀ : Mode) (p : Parity) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 zm = some (.north μ₀ (.store tr₀ .saSb))) :
    x = (pos (storeX p) (sourceStartY b) 1, bridgeStartTile μ p s b) ∧
      μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  cases p
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp at hstart
      rcases hstart with rfl | rfl | rfl
      · exact False.elim (other_zm μ μ₀ .even s b tr₀ _ (Or.inl rfl) hf)
      · have hkey : μ = μ₀ ∧ transitionOf .even s b = tr₀ := by
          simpa [bridgeStartTile, tile2, zm] using hf
        exact ⟨rfl,hkey.1,hkey.2⟩
      · exact False.elim (other_zm μ μ₀ .even s b tr₀ _
          (Or.inr (Or.inr (Or.inl rfl))) hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_zm μ μ₀ .even s b tr₀ _
        (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (even_terminal_zm μ μ₀ s b tr₀ x hterm hf)
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp only [List.mem_append, beq_self_eq_true, ↓reduceIte,
        List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hstart
      rcases hstart with (hfirst | hsecond) | hthird | hfourth
      · subst x
        exact False.elim (other_zm μ μ₀ .odd s b tr₀ _ (Or.inl rfl) hf)
      · subst x
        exact False.elim (other_zm μ μ₀ .odd s b tr₀ _
          (Or.inr (Or.inl rfl)) hf)
      · subst x
        have hkey : μ = μ₀ ∧ transitionOf .odd s b = tr₀ := by
          simpa [bridgeStartTile, tile2, zm] using hf
        exact ⟨rfl,hkey.1,hkey.2⟩
      · subst x
        exact False.elim (other_zm μ μ₀ .odd s b tr₀ _
          (Or.inr (Or.inr (Or.inl rfl))) hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_zm μ μ₀ .odd s b tr₀ _
        (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (odd_terminal_zm μ μ₀ s b tr₀ x hterm hf)

/-- The translated bridge-start retains its zm receiver; the inserted
vertical bridge has no zm store wire. -/
theorem nativeStore_saSb_any (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 zm = some (.north μ₀ (.store tr₀ .saSb))) :
    x.2 = bridgeStartTile μ p s b ∧ μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, zm, ym, yp] at hf
    · change changedStoreTile μ p s b _ t zm = _ at hf
      rw [changedStore_zm] at hf
      obtain ⟨he,hm,htr⟩ := rawStore_saSb_any μ μ₀ p s b tr₀
        (q,t) (by simpa only [hbridge] using hraw) hf
      have hq := congrArg Prod.fst he
      change q = pos (storeX p) (sourceStartY b) 1 at hq
      rw [hbridge] at hq
      have hz := congrFun hq 2
      change (2 : Int) = 1 at hz
      omega
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t zm = _ at hf
    rw [changedStore_zm] at hf
    obtain ⟨he,hm,htr⟩ := rawStore_saSb_any μ μ₀ p s b tr₀ (q,t) hraw hf
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (storeX p) (sourceStartY b) 1 at hq
    change t = bridgeStartTile μ p s b at ht
    subst q; subst t
    exact ⟨by simp [changedStoreTile, pos, yp, ym],hm,htr⟩

theorem bridgeStart_mem_nativeStore (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∃ q, (q, bridgeStartTile μ p s b) ∈ nativeStorePiece μ p s b := by
  let q := pos (storeX p) (sourceStartY b) 1
  let y := sourceStoreY (delta s b).1
  refine ⟨northShift y q, List.mem_flatMap.mpr ?_⟩
  refine ⟨(q,bridgeStartTile μ p s b), ?_, ?_⟩
  · cases p <;> simp [rawStorePiece, q]
  · simp [q,y,changedStoreTile,pos,yp,ym]

/-- The source bridge-start is the only typed-family zm receiver for this
semantic `.saSb` wire, for both parities. -/
theorem delayFamily_store_saSb_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre zm (some (.north μ (.store (transitionOf p s b) .saSb))) =
      {bridgeStartTile μ p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht zm
      (.north μ (.store (transitionOf p s b) .saSb)) rfl hf
    obtain ⟨he,hm,htr⟩ := nativeStore_saSb_any μ' μ p' s' b'
      (transitionOf p s b) (q,t) hq hf
    have hp : p' = p := congrArg Transition.parity htr
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      obtain ⟨q,hq⟩ := bridgeStart_mem_nativeStore μ p s b
      refine ⟨μ,p,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · simp [bridgeStartTile, tile2, zm]

/-- The next odd store move rises from the second start cell into the
shared bridge start; the previously placed first start blocks its xp face. -/
theorem rise_bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hfirst : pos (storeX p + 1) (sourceStartY b) 0 ∈ occupied)
    (hvacant : pos (storeX p) (sourceStartY b) 1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨riseMove μ p s b, zp,
        (pos (storeX p) (sourceStartY b) 1, bridgeStartTile μ p s b)⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos (storeX p) (sourceStartY b) 0) zp =
      pos (storeX p) (sourceStartY b) 1
    cases p <;> cases b <;> decide
  · have hface : (riseMove μ p s b).2 zp =
        some (.north μ (.store (transitionOf p s b) .saSb)) := by
      cases p <;> simp [riseMove,startTile,startSecondTile,tile2,zp,xp]
    have hop : zp.opposite = zm := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (zm, some (.north μ (.store (transitionOf p s b) .saSb))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_store_saSb_fibre]
  · intro d hne
    by_cases hxp : d = xp
    · left
      subst d
      have hgeom : nbr (pos (storeX p) (sourceStartY b) 0) xp =
          pos (storeX p + 1) (sourceStartY b) 0 := by
        cases p <;> cases b <;> decide
      change nbr (pos (storeX p) (sourceStartY b) 0) xp ∈ occupied
      rw [hgeom]
      exact hfirst
    · right
      cases p <;> simp [indexedIncoming,riseMove,startTile,startSecondTile,tile2,hne,hxp]

/-- Reuse the established reader/start route and append its common rise edge. -/
theorem readerBridgePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A (readerRisePrefix μ p s b))
    (hvacant : pos (storeX p) (sourceStartY b) 1 ∉ A) :
    RouteOK S (canonicalIndex S.tileSet) A (readerBridgePrefix μ p s b) := by
  let B := Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A
      (readerRisePrefix μ p s b).dropLast
  have hp : pos (storeX p + 1) (sourceStartY b) 0 ∈ B := by
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    right
    cases p <;> cases b <;>
      simp [readerRisePrefix,oddReaderStorePrefix,readerStoreRoute,readerPos,
        sourceStartY,branchY,storeX,pos]
  have hv : pos (storeX p) (sourceStartY b) 1 ∉ B := by
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    cases p <;> cases b <;>
      simp_all [readerRisePrefix,oddReaderStorePrefix,readerStoreRoute,readerPos,
        sourceStartY,branchY,storeX,pos]
  have hs := readerRisePrefix_split μ p s b
  rw [←hs] at hpre
  have hlocal := rise_bridge_localStep S hstock hpositive μ p s b B hp hv
  have h := Tile.Construction.Passes.Delay.IndexedRoute.route_splice S (canonicalIndex S.tileSet) A
    (readerRisePrefix μ p s b).dropLast (riseMove μ p s b)
    [(pos (storeX p) (sourceStartY b) 1,bridgeStartTile μ p s b)]
    hpre ⟨⟨zp,hlocal⟩,trivial⟩
  unfold readerBridgePrefix
  rw [←hs]
  simpa only [List.append_assoc,List.singleton_append] using h

end Tile.Construction.Passes.Delay.StoreBridge



end

-- source: Tile.Construction.Passes.Delay.StoreCorner
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreCorner

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreRoute

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreReceivers

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreDecoder

theorem other_zm (μ μ₀ : Mode) (p : Parity) (s : DState) (b : Bool)
    (tr₀ : Transition) (t : PhysicalTile 3 Label)
    (ht : t = startTile μ p s b ∨ t = startSecondTile μ p s b ∨
      t = bridgeStartTile μ p s b ∨
      (∃ i : Fin (northRunCount b (delta s b).1), t = northRunTile μ p s b i)) :
    t zm ≠ some (.north μ₀ (.store tr₀ .sbSc)) := by
  rcases ht with rfl | rfl | rfl | ⟨i,rfl⟩
  · cases p <;> simp [startTile, tile2, zm, xp, xm, zp]
  all_goals simp [startSecondTile, bridgeStartTile, northRunTile,
    tile2, zm, xp, xm, ym, yp, zp]

theorem even_terminal_zm (μ μ₀ : Mode) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ evenTerminal μ .even s b) :
    x.2 zm ≠ some (.north μ₀ (.store tr₀ .sbSc)) := by
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, zm, xp, xm, zp, ym]

theorem odd_terminal_zm (μ μ₀ : Mode) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ oddTerminal μ .odd s b) :
    x.2 zm ≠ some (.north μ₀ (.store tr₀ .sbSc)) := by
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, zm, xp, xm, zp, ym]

theorem changedStore_zm (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label) :
    changedStoreTile μ p s b q t zm = t zm := by
  simp [changedStoreTile, zm, yp, ym]

theorem startY_sep (b w : Bool) :
    sourceStartY b ≠ sourceStoreY w - 1 ∧
    sourceStartY b ≠ sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem rawStore_sbSc_any (μ μ₀ : Mode) (p : Parity) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 zm = some (.north μ₀ (.store tr₀ .sbSc))) :
    x = (pos (storeX p) (sourceStartY b) 2, northCornerTile μ p s b) ∧
      μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  cases p
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp at hstart
      rcases hstart with rfl | rfl | rfl
      · exact False.elim (other_zm μ μ₀ .even s b tr₀ _ (Or.inl rfl) hf)
      · exact False.elim (other_zm μ μ₀ .even s b tr₀ _
          (Or.inr (Or.inr (Or.inl rfl))) hf)
      · have hkey : μ = μ₀ ∧ transitionOf .even s b = tr₀ := by
          simpa [northCornerTile, tile2, zm] using hf
        exact ⟨rfl,hkey.1,hkey.2⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_zm μ μ₀ .even s b tr₀ _
        (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (even_terminal_zm μ μ₀ s b tr₀ x hterm hf)
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp only [List.mem_append, beq_self_eq_true, ↓reduceIte,
        List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hstart
      rcases hstart with (hfirst | hsecond) | hthird | hfourth
      · subst x
        exact False.elim (other_zm μ μ₀ .odd s b tr₀ _ (Or.inl rfl) hf)
      · subst x
        exact False.elim (other_zm μ μ₀ .odd s b tr₀ _
          (Or.inr (Or.inl rfl)) hf)
      · subst x
        exact False.elim (other_zm μ μ₀ .odd s b tr₀ _
          (Or.inr (Or.inr (Or.inl rfl))) hf)
      · subst x
        have hkey : μ = μ₀ ∧ transitionOf .odd s b = tr₀ := by
          simpa [northCornerTile, tile2, zm] using hf
        exact ⟨rfl,hkey.1,hkey.2⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_zm μ μ₀ .odd s b tr₀ _
        (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (odd_terminal_zm μ μ₀ s b tr₀ x hterm hf)

/-- The north corner survives the translated native store; the additional
vertical bridge at the terminal row has no `.sbSc` receiver. -/
theorem nativeStore_sbSc_any (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 zm = some (.north μ₀ (.store tr₀ .sbSc))) :
    x.2 = northCornerTile μ p s b ∧ μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, zm, ym, yp] at hf
    · change changedStoreTile μ p s b _ t zm = _ at hf
      rw [changedStore_zm] at hf
      obtain ⟨he,_,_⟩ := rawStore_sbSc_any μ μ₀ p s b tr₀
        (q,t) (by simpa only [hbridge] using hraw) hf
      have hq := congrArg Prod.fst he
      change q = pos (storeX p) (sourceStartY b) 2 at hq
      rw [hbridge] at hq
      have hy := congrFun hq 1
      change sourceStoreY (delta s b).1 = sourceStartY b at hy
      exact False.elim ((startY_sep b (delta s b).1).2 hy.symm)
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t zm = _ at hf
    rw [changedStore_zm] at hf
    obtain ⟨he,hm,htr⟩ := rawStore_sbSc_any μ μ₀ p s b tr₀ (q,t) hraw hf
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (storeX p) (sourceStartY b) 2 at hq
    change t = northCornerTile μ p s b at ht
    subst q; subst t
    have hsep := startY_sep b (delta s b).1
    exact ⟨by simp [changedStoreTile, pos, yp, ym, hsep.1, hsep.2],hm,htr⟩

theorem northCorner_mem_nativeStore (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∃ q, (q, northCornerTile μ p s b) ∈ nativeStorePiece μ p s b := by
  let q := pos (storeX p) (sourceStartY b) 2
  let y := sourceStoreY (delta s b).1
  refine ⟨northShift y q, List.mem_flatMap.mpr ?_⟩
  refine ⟨(q,northCornerTile μ p s b), ?_, ?_⟩
  · cases p <;> simp [rawStorePiece, q]
  · have hsep := startY_sep b (delta s b).1
    simp [q,y,changedStoreTile,pos,yp,ym,hsep.1,hsep.2]

theorem delayFamily_store_sbSc_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre zm (some (.north μ (.store (transitionOf p s b) .sbSc))) =
      {northCornerTile μ p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht zm
      (.north μ (.store (transitionOf p s b) .sbSc)) rfl hf
    obtain ⟨he,hm,htr⟩ := nativeStore_sbSc_any μ' μ p' s' b'
      (transitionOf p s b) (q,t) hq hf
    have hp : p' = p := congrArg Transition.parity htr
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      obtain ⟨q,hq⟩ := northCorner_mem_nativeStore μ p s b
      refine ⟨μ,p,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · simp [northCornerTile, tile2, zm]

/-- The odd bridge start rises into the north corner with its exact `.sbSc`
receiver; all other faces of the bridge start are blank or the input face. -/
theorem bridge_corner_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hsecond : pos (storeX p) (sourceStartY b) 0 ∈ occupied)
    (hvacant : pos (storeX p) (sourceStartY b) 2 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (storeX p) (sourceStartY b) 1, bridgeStartTile μ p s b), zp,
        (pos (storeX p) (sourceStartY b) 2, northCornerTile μ p s b)⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos (storeX p) (sourceStartY b) 1) zp =
      pos (storeX p) (sourceStartY b) 2
    cases p <;> cases b <;> decide
  · have hface : bridgeStartTile μ p s b zp =
        some (.north μ (.store (transitionOf p s b) .sbSc)) := by
      simp [bridgeStartTile, tile2, zp, zm]
    have hop : zp.opposite = zm := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (zm, some (.north μ (.store (transitionOf p s b) .sbSc))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_store_sbSc_fibre]
  · intro d hne
    by_cases hzm : d = zm
    · left
      subst d
      have hgeom : nbr (pos (storeX p) (sourceStartY b) 1) zm =
          pos (storeX p) (sourceStartY b) 0 := by
        cases p <;> cases b <;> decide
      rw [hgeom]
      exact hsecond
    · right
      have hn : d ≠ ({ axis := 2, sign := AxisSign.negative } : Direction 3) := by
        simpa only [zm] using hzm
      have hp : d ≠ ({ axis := 2, sign := AxisSign.positive } : Direction 3) := by
        simpa only [zp] using hne
      have hp' : d ≠ zp := by simpa only [zp] using hp
      simp [indexedIncoming, bridgeStartTile, tile2, hzm, hp']

theorem readerBridgePrefix_split (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (readerBridgePrefix μ p s b).dropLast ++
      [(pos (storeX p) (sourceStartY b) 1,bridgeStartTile μ p s b)] =
      readerBridgePrefix μ p s b := by
  simp [readerBridgePrefix]

/-- Append the common SB-to-SC edge without rebuilding the reader route. -/
theorem readerCornerPrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A (readerBridgePrefix μ p s b))
    (hvacant : pos (storeX p) (sourceStartY b) 2 ∉ A) :
    RouteOK S (canonicalIndex S.tileSet) A (readerCornerPrefix μ p s b) := by
  let B := Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A
      (readerBridgePrefix μ p s b).dropLast
  have hp : pos (storeX p) (sourceStartY b) 0 ∈ B := by
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    right
    cases p <;> cases b <;>
      simp [readerBridgePrefix,readerRisePrefix,oddReaderStorePrefix,readerStoreRoute,
        readerPos,sourceStartY,branchY,storeX,pos]
  have hv : pos (storeX p) (sourceStartY b) 2 ∉ B := by
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    cases p <;> cases b <;>
      simp_all [readerBridgePrefix,readerRisePrefix,oddReaderStorePrefix,readerStoreRoute,
        readerPos,sourceStartY,branchY,storeX,pos]
  have hs := readerBridgePrefix_split μ p s b
  rw [←hs] at hpre
  have hlocal := bridge_corner_localStep S hstock hpositive μ p s b B hp hv
  have h := Tile.Construction.Passes.Delay.IndexedRoute.route_splice S (canonicalIndex S.tileSet) A
    (readerBridgePrefix μ p s b).dropLast
    (pos (storeX p) (sourceStartY b) 1,bridgeStartTile μ p s b)
    [(pos (storeX p) (sourceStartY b) 2,northCornerTile μ p s b)]
    hpre ⟨⟨zp,hlocal⟩,trivial⟩
  unfold readerCornerPrefix
  rw [←hs]
  simpa only [List.append_assoc,List.singleton_append] using h

end Tile.Construction.Passes.Delay.StoreCorner



end

-- source: Tile.Construction.Passes.Delay.StoreNorth
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreNorth

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreRoute

theorem start_ym_ne (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition) (t : PhysicalTile 3 Label)
    (ht : t = startTile μ p s b ∨ t = startSecondTile μ p s b ∨
      t = bridgeStartTile μ p s b ∨ t = northCornerTile μ p s b) :
    t ym ≠ some (.north μ₀ (.northPath tr₀ 0)) := by
  rcases ht with rfl | rfl | rfl | rfl
  all_goals cases p <;> simp [startTile, startSecondTile,
    bridgeStartTile, northCornerTile, tile2, ym, xp, xm, zp, zm, yp]

theorem terminal_ym_ne (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b) :
    x.2 ym ≠ some (.north μ₀ (.northPath tr₀ 0)) := by
  cases p
  · simp only [BEq.beq, ↓reduceIte] at hx
    change x ∈ evenTerminal μ .even s b at hx
    simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals simp [tile2, ym, xp, xm, zp, zm]
    all_goals
      intro _ _ hzero
      exact (Nat.ne_of_gt (northRunCount_pos b (delta s b).1)) hzero
  · simp only [BEq.beq, ↓reduceIte] at hx
    change x ∈ oddTerminal μ .odd s b at hx
    simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [tile2, ym, xp, xm, zp, zm]
    all_goals
      intro _ _ hzero
      exact (Nat.ne_of_gt (northRunCount_pos b (delta s b).1)) hzero

theorem rawStore_northPath0_any (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.northPath tr₀ 0))) :
    x = (pos (storeX p) (sourceStartY b + 1) 2,
      firstNorthRunTile μ p s b) ∧ μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  simp only [rawStorePiece, List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals exact False.elim (start_ym_ne μ μ₀ .even s b tr₀ _
        (by simp) hf)
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals exact False.elim (start_ym_ne μ μ₀ .odd s b tr₀ _
        (by simp) hf)
  · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
    subst x
    have hkey : μ = μ₀ ∧ transitionOf p s b = tr₀ ∧ i.val = 0 := by
      simpa [northRunTile, tile2, ym] using hf
    have hi : i = ⟨0, northRunCount_pos b (delta s b).1⟩ :=
      Fin.ext hkey.2.2
    subst i
    exact ⟨by simp [firstNorthRunTile], hkey.1, hkey.2.1⟩
  · exact False.elim (terminal_ym_ne μ μ₀ p s b tr₀ x
      hterminal hf)

theorem firstY_sep (b w : Bool) :
    sourceStartY b + 1 ≠ sourceStoreY w - 1 ∧
    sourceStartY b + 1 ≠ sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem changedStore_ym_of_ne (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hq : q ≠ pos (storeX p) (sourceStoreY (delta s b).1) 2) :
    changedStoreTile μ p s b q t ym = t ym := by
  simp [changedStoreTile, ym, yp, hq]

theorem nativeStore_northPath0_any (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.northPath tr₀ 0))) :
    x.2 = firstNorthRunTile μ p s b ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, ym, yp] at hf
    · change changedStoreTile μ p s b _ t ym = _ at hf
      simp [changedStoreTile, hbridge, ym, yp] at hf
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t ym = _ at hf
    rw [changedStore_ym_of_ne μ p s b q t hbridge] at hf
    obtain ⟨he,hm,htr⟩ := rawStore_northPath0_any μ μ₀ p s b tr₀ (q,t) hraw hf
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (storeX p) (sourceStartY b + 1) 2 at hq
    change t = firstNorthRunTile μ p s b at ht
    subst q; subst t
    have hsep := firstY_sep b (delta s b).1
    exact ⟨by simp [changedStoreTile, pos, yp, ym, hsep.1, hsep.2], hm, htr⟩

theorem firstNorthRun_mem_nativeStore (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∃ q, (q, firstNorthRunTile μ p s b) ∈ nativeStorePiece μ p s b := by
  let q := pos (storeX p) (sourceStartY b + 1) 2
  let y := sourceStoreY (delta s b).1
  refine ⟨northShift y q, List.mem_flatMap.mpr ?_⟩
  refine ⟨(q, firstNorthRunTile μ p s b), ?_, ?_⟩
  · simp only [rawStorePiece, List.mem_append]
    left
    right
    apply List.mem_map.mpr
    refine ⟨⟨0, northRunCount_pos b (delta s b).1⟩, by simp, ?_⟩
    simp [q, firstNorthRunTile]
  · have hsep := firstY_sep b (delta s b).1
    simp [q,y,changedStoreTile,pos,yp,ym,hsep.1,hsep.2]

theorem delayFamily_northPath0_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre ym
      (some (.north μ (.northPath (transitionOf p s b) 0))) =
        {firstNorthRunTile μ p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht ym
      (.north μ (.northPath (transitionOf p s b) 0)) rfl hf
    obtain ⟨he,hm,htr⟩ := nativeStore_northPath0_any μ' μ p' s' b'
      (transitionOf p s b) (q,t) hq hf
    have hp : p' = p := congrArg Transition.parity htr
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      obtain ⟨q,hq⟩ := firstNorthRun_mem_nativeStore μ p s b
      refine ⟨μ,p,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · simp [firstNorthRunTile, northRunTile, tile2, ym]

/-- The corner rises north into the first run tile; its vertical input is
blocked by the already placed bridge start. -/
theorem corner_firstRun_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hbridge : pos (storeX p) (sourceStartY b) 1 ∈ occupied)
    (hvacant : pos (storeX p) (sourceStartY b + 1) 2 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (storeX p) (sourceStartY b) 2, northCornerTile μ p s b), yp,
        (pos (storeX p) (sourceStartY b + 1) 2,
          firstNorthRunTile μ p s b)⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos (storeX p) (sourceStartY b) 2) yp =
      pos (storeX p) (sourceStartY b + 1) 2
    cases p <;> cases b <;> decide
  · have hface : northCornerTile μ p s b yp =
        some (.north μ (.northPath (transitionOf p s b) 0)) := by
      simp [northCornerTile, tile2, yp, zm]
    have hop : yp.opposite = ym := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (ym, some (.north μ (.northPath (transitionOf p s b) 0))) t]
    rw [hstock]
    simp only [Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_northPath0_fibre]
  · intro d hne
    by_cases hzm : d = zm
    · left
      subst d
      have hgeom : nbr (pos (storeX p) (sourceStartY b) 2) zm =
          pos (storeX p) (sourceStartY b) 1 := by
        cases p <;> cases b <;> decide
      rw [hgeom]
      exact hbridge
    · right
      have hyp : d ≠ yp := by simpa only using hne
      simp [indexedIncoming, northCornerTile, tile2, hzm, hyp]

end Tile.Construction.Passes.Delay.StoreNorth



end

-- source: Tile.Construction.Passes.Delay.PassRouteNorth
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteNorth

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreNorth

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.StoreDecoder

open Tile.Construction.Passes.Delay.Inventory

/-- Append the first run cell to the checked common reader/store prefix. -/
theorem readerFirstRunPrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A (readerCornerPrefix μ p s b))
    (hvacant : pos (storeX p) (sourceStartY b + 1) 2 ∉ A) :
    RouteOK S (canonicalIndex S.tileSet) A (readerFirstRunPrefix μ p s b) := by
  let B := Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A
      (readerCornerPrefix μ p s b).dropLast
  have hp : pos (storeX p) (sourceStartY b) 1 ∈ B := by
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    right
    simp [readerCornerPrefix,readerBridgePrefix]
  have hv : pos (storeX p) (sourceStartY b + 1) 2 ∉ B := by
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    cases p <;> cases b <;>
      simp_all [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,oddReaderStorePrefix,
        readerStoreRoute,readerPos,sourceStartY,branchY,storeX,pos]
  have hs : (readerCornerPrefix μ p s b).dropLast ++
      [(pos (storeX p) (sourceStartY b) 2,northCornerTile μ p s b)] =
      readerCornerPrefix μ p s b := by simp [readerCornerPrefix]
  rw [←hs] at hpre
  have hlocal := corner_firstRun_localStep S hstock hpositive μ p s b B hp hv
  have h := Tile.Construction.Passes.Delay.IndexedRoute.route_splice S (canonicalIndex S.tileSet) A
    (readerCornerPrefix μ p s b).dropLast
    (pos (storeX p) (sourceStartY b) 2,northCornerTile μ p s b)
    [(pos (storeX p) (sourceStartY b + 1) 2,firstNorthRunTile μ p s b)]
    hpre ⟨⟨yp,hlocal⟩,trivial⟩
  unfold readerFirstRunPrefix
  rw [←hs]
  simpa only [List.append_assoc,List.singleton_append] using h

end Tile.Construction.Passes.Delay.PassRouteNorth



end

-- source: Tile.Construction.Passes.Delay.StoreBridge0
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreBridge0

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreRoute

theorem rawStore_no_bridge0_ym (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b z : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ rawStorePiece μ p s b) :
    x.2 ym ≠ some (.north μ₀ (.bridge tr₀ 0 z)) := by
  simp only [rawStorePiece, List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals simp [startTile, bridgeStartTile, northCornerTile,
        tile2, ym, xp, xm, yp, zp, zm]
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals simp [startTile, startSecondTile, bridgeStartTile,
        northCornerTile, tile2, ym, xp, xm, yp, zp, zm]
  · obtain ⟨i,_,heq⟩ := List.mem_map.mp hrun
    subst x
    simp [northRunTile, tile2, ym, yp]
  · cases p
    · change x ∈ evenTerminal μ .even s b at hterminal
      simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2, ym, xp, xm, yp, zp, zm]
    · change x ∈ oddTerminal μ .odd s b at hterminal
      simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2, ym, xp, xm, yp, zp, zm]

theorem nativeStore_bridge0_any (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.bridge tr₀ 0 false))) :
    x.2 = (storeBridge μ p s b).2 ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · have hkey : μ = μ₀ ∧ transitionOf p s b = tr₀ := by
        simpa [storeBridge, tile2, ym, yp] using hf
      exact ⟨rfl,hkey.1,hkey.2⟩
    · simp [changedStoreTile, hbridge, ym, yp] at hf
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    have heq : changedStoreTile μ p s b q t ym = t ym := by
      simp [changedStoreTile, hbridge, ym, yp]
    change changedStoreTile μ p s b q t ym = _ at hf
    rw [heq] at hf
    exact False.elim (rawStore_no_bridge0_ym μ μ₀ p s b false tr₀ (q,t) hraw hf)

theorem storeBridge_mem_nativeStore (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∃ q, (q, (storeBridge μ p s b).2) ∈ nativeStorePiece μ p s b := by
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  cases p
  · let q := pos 0 y 2
    let t := tile2 ym (.north μ (.northPath tr (northRunCount b (delta s b).1)))
      xp (.north μ (.evenJog tr 0))
    refine ⟨q, List.mem_flatMap.mpr ⟨(q,t), ?_, ?_⟩⟩
    · apply List.mem_append.mpr
      right
      simp [rawStorePiece, evenTerminal, q, t, y, tr]
    · simp [q,y,t,storeBridge,storeX]

  · let q := pos (-1) y 2
    let t := tile2 ym (.north μ (.northPath tr (northRunCount b (delta s b).1)))
      zm (.north μ (.oddRepair tr 0))
    refine ⟨q, List.mem_flatMap.mpr ⟨(q,t), ?_, ?_⟩⟩
    · apply List.mem_append.mpr
      right
      simp [rawStorePiece, oddTerminal, q, t, y, tr]
    · simp [q,y,t,storeBridge,storeX]

theorem firstTerminalRaw_mem (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (pos (storeX p) (sourceStoreY (delta s b).1) 2,
      firstTerminalRaw μ p s b) ∈ rawStorePiece μ p s b := by
  apply List.mem_append.mpr
  right
  cases p <;> simp [rawStorePiece, firstTerminalRaw,
    evenTerminal, oddTerminal, storeX]

theorem rawStore_terminal_at_pos (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (t : PhysicalTile 3 Label)
    (ht : (pos (storeX p) (sourceStoreY (delta s b).1) 2,t) ∈
      rawStorePiece μ p s b) :
    t = firstTerminalRaw μ p s b := by
  simp only [rawStorePiece, List.mem_append] at ht
  rcases ht with (hstart | hrun) | hterminal
  · have hsmall : sourceStartY b ≤ 3 := by cases b <;> decide
    have hlarge : 16 ≤ sourceStoreY (delta s b).1 := by
      cases hw : (delta s b).1 <;> simp [sourceStoreY, hw]
    cases p <;> simp [storeX, pos] at hstart <;> omega
  · obtain ⟨i,_,heq⟩ := List.mem_map.mp hrun
    have hy : sourceStartY b + 1 + (i.val : Int) =
        sourceStoreY (delta s b).1 := by
      have h := congrArg (fun x : Position 3 × PhysicalTile 3 Label => x.1 1) heq
      simpa [pos] using h
    have hi := i.isLt
    cases hw : (delta s b).1 <;>
      simp [sourceStoreY, northRunCount, hw] at hy hi <;>
      cases b <;> simp [sourceStartY, northRunCount] at hy hi <;> omega
  · cases p <;>
      simpa [evenTerminal, oddTerminal, firstTerminalRaw,
        storeX, pos] using hterminal

theorem firstTerminalNative_mem (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    firstTerminalNative μ p s b ∈ nativeStorePiece μ p s b := by
  apply List.mem_flatMap.mpr
  refine ⟨(pos (storeX p) (sourceStoreY (delta s b).1) 2,
      firstTerminalRaw μ p s b), firstTerminalRaw_mem μ p s b, ?_⟩
  cases hw : (delta s b).1 <;>
    simp [firstTerminalNative, northShift, pos, sourceStoreY, hw]

theorem nativeStore_bridge0_true_any (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.bridge tr₀ 0 true))) :
    x.2 = (firstTerminalNative μ p s b).2 ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hterminal : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hterminal, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, ym, yp] at hf
    · have ht := rawStore_terminal_at_pos μ p s b t (by simpa [hterminal] using hraw)
      subst t
      have hpos : pos (storeX p) (sourceStoreY (delta s b).1) 2 ≠
          pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 := by
        cases p <;> cases hw : (delta s b).1 <;> decide
      have hkey : μ = μ₀ ∧ transitionOf p s b = tr₀ := by
        cases p <;>
          simpa [changedStoreTile, firstTerminalRaw, ym, hpos] using hf
      exact ⟨by simp [firstTerminalNative], hkey.1, hkey.2⟩
  · simp only [hterminal, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    have heq : changedStoreTile μ p s b q t ym = t ym := by
      simp [changedStoreTile, hterminal, ym, yp]
    change changedStoreTile μ p s b q t ym = _ at hf
    rw [heq] at hf
    exact False.elim (rawStore_no_bridge0_ym μ μ₀ p s b true tr₀ (q,t) hraw hf)

theorem delayFamily_bridge0_true_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre ym
      (some (.north μ (.bridge (transitionOf p s b) 0 true))) =
        {(firstTerminalNative μ p s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht ym
      (.north μ (.bridge (transitionOf p s b) 0 true)) rfl hf
    obtain ⟨he,hm,htr⟩ := nativeStore_bridge0_true_any μ' μ p' s' b'
      (transitionOf p s b) (q,t) hq hf
    have hp : p' = p := congrArg Transition.parity htr
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,(firstTerminalNative μ p s b).1,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (firstTerminalNative_mem μ p s b))))
    · have hpos : pos (storeX p) (sourceStoreY (delta s b).1) 2 ≠
          pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 := by
        cases p <;> cases hw : (delta s b).1 <;> decide
      simp [firstTerminalNative, changedStoreTile, firstTerminalRaw,
        ym, hpos]

theorem delayFamily_storeBridge0_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre ym
      (some (.north μ (.bridge (transitionOf p s b) 0 false))) =
        {(storeBridge μ p s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht ym
      (.north μ (.bridge (transitionOf p s b) 0 false)) rfl hf
    obtain ⟨he,hm,htr⟩ := nativeStore_bridge0_any μ' μ p' s' b'
      (transitionOf p s b) (q,t) hq hf
    have hp : p' = p := congrArg Transition.parity htr
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      obtain ⟨q,hq⟩ := storeBridge_mem_nativeStore μ p s b
      refine ⟨μ,p,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · simp [storeBridge, tile2, ym]

/-- The final north-run tile emits the bridge-0 wire at the inserted
store bridge. Its south input is blocked by the preceding run tile. -/
theorem lastNorthRun_storeBridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos (storeX p) (sourceStoreY (delta s b).1 - 2) 2 ∈ occupied)
    (hvacant : pos (storeX p) (sourceStoreY (delta s b).1) 2 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2,
          patchedLastNorthRunTile μ p s b), yp,
        storeBridge μ p s b⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2) yp =
      pos (storeX p) (sourceStoreY (delta s b).1) 2
    cases p <;> cases hw : (delta s b).1 <;> decide
  · have hface : patchedLastNorthRunTile μ p s b yp =
        some (.north μ (.bridge (transitionOf p s b) 0 false)) := by
      simp [patchedLastNorthRunTile, changedStoreTile, yp]
    have hop : yp.opposite = ym := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (ym, some (.north μ (.bridge (transitionOf p s b) 0 false))) t]
    rw [hstock]
    simp only [Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_storeBridge0_fibre]
  · intro d hne
    by_cases hym : d = ym
    · left
      subst d
      have hgeom : nbr
          (pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2) ym =
          pos (storeX p) (sourceStoreY (delta s b).1 - 2) 2 := by
        cases p <;> cases hw : (delta s b).1 <;> decide
      rw [hgeom]
      exact hprev
    · right
      have hyp : d ≠ yp := by simpa only using hne
      simp [indexedIncoming, patchedLastNorthRunTile, changedStoreTile,
        northRunTile, tile2, hym, hyp]

/-- The inserted bridge drives the translated first terminal. Its south face
is blocked by the already placed patched final north-run tile. -/
theorem storeBridge_firstTerminal_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 ∈ occupied)
    (hvacant : (firstTerminalNative μ p s b).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨storeBridge μ p s b, yp, firstTerminalNative μ p s b⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos (storeX p) (sourceStoreY (delta s b).1) 2) yp =
      pos (storeX p) (sourceStoreY (delta s b).1 + 1) 2
    cases p <;> cases hw : (delta s b).1 <;> decide
  · have hface : (storeBridge μ p s b).2 yp =
        some (.north μ (.bridge (transitionOf p s b) 0 true)) := by
      simp [storeBridge, tile2, yp, ym]
    have hop : yp.opposite = ym := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (ym, some (.north μ (.bridge (transitionOf p s b) 0 true))) t]
    rw [hstock]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_bridge0_true_fibre]
  · intro d hne
    by_cases hym : d = ym
    · left
      subst d
      have hgeom : nbr (pos (storeX p) (sourceStoreY (delta s b).1) 2) ym =
          pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 := by
        cases p <;> cases hw : (delta s b).1 <;> decide
      change nbr (pos (storeX p) (sourceStoreY (delta s b).1) 2) ym ∈ occupied
      rw [hgeom]
      exact hprev
    · right
      have hyp : d ≠ yp := by simpa only using hne
      simp [indexedIncoming, storeBridge, tile2, hym, hyp]

end Tile.Construction.Passes.Delay.StoreBridge0



end

-- source: Tile.Construction.Passes.Delay.StoreRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreRoute

theorem start_not_northPath (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition) (j : Nat)
    (t : PhysicalTile 3 Label)
    (ht : t = startTile μ p s b ∨ t = startSecondTile μ p s b ∨
      t = bridgeStartTile μ p s b ∨ t = northCornerTile μ p s b) :
    t ym ≠ some (.north μ₀ (.northPath tr₀ j)) := by
  rcases ht with rfl | rfl | rfl | rfl
  all_goals cases p <;> simp [startTile, startSecondTile,
    bridgeStartTile, northCornerTile, tile2, ym, xp, xm, zp, zm, yp]

theorem terminal_nonfirst_northPath (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition) (j : Nat)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b)
    (hq : x.1 ≠ pos (storeX p) (sourceStoreY (delta s b).1) 2) :
    x.2 ym ≠ some (.north μ₀ (.northPath tr₀ j)) := by
  cases p
  · simp only [BEq.beq, ↓reduceIte] at hx
    change x ∈ evenTerminal μ .even s b at hx
    simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hq rfl)
    all_goals simp [tile2, ym, xp, xm, zp, zm]
  · simp only [BEq.beq, ↓reduceIte] at hx
    change x ∈ oddTerminal μ .odd s b at hx
    simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hq rfl)
    all_goals simp [tile2, ym, xp, xm, zp, zm]

theorem rawStore_northPath_nonterminal (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition) (j : Nat)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hq : x.1 ≠ pos (storeX p) (sourceStoreY (delta s b).1) 2)
    (hf : x.2 ym = some (.north μ₀ (.northPath tr₀ j))) :
    ∃ i : Fin (northRunCount b (delta s b).1),
      x = (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
        northRunTile μ p s b i) ∧ μ = μ₀ ∧
        transitionOf p s b = tr₀ ∧ i.val = j := by
  simp only [rawStorePiece, List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals exact False.elim (start_not_northPath μ μ₀ .even s b tr₀ j _
        (by simp) hf)
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals exact False.elim (start_not_northPath μ μ₀ .odd s b tr₀ j _
        (by simp) hf)
  · obtain ⟨i,_,heq⟩ := List.mem_map.mp hrun
    subst x
    have hkey : μ = μ₀ ∧ transitionOf p s b = tr₀ ∧ i.val = j := by
      simpa [northRunTile, tile2, ym] using hf
    exact ⟨i,rfl,hkey.1,hkey.2.1,hkey.2.2⟩
  · exact False.elim (terminal_nonfirst_northPath μ μ₀ p s b tr₀ j x
      hterminal hq hf)

theorem nativeStore_northPath_any (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition) (j : Nat)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.northPath tr₀ j))) :
    ∃ i : Fin (northRunCount b (delta s b).1),
      x.2 = (runMove μ p s b i).2 ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ ∧ i.val = j := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, ym, yp] at hf
    · change changedStoreTile μ p s b _ t ym = _ at hf
      simp [changedStoreTile, hbridge, ym, yp] at hf
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t ym = _ at hf
    have heq : changedStoreTile μ p s b q t ym = t ym := by
      simp [changedStoreTile, hbridge, ym, yp]
    rw [heq] at hf
    obtain ⟨i,he,hm,htr,hi⟩ := rawStore_northPath_nonterminal
      μ μ₀ p s b tr₀ j (q,t) hraw hbridge hf
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 at hq
    change t = northRunTile μ p s b i at ht
    subst q; subst t
    exact ⟨i,rfl,hm,htr,hi⟩

theorem runY_lt (b w : Bool)
    (i : Fin (northRunCount b w)) :
    sourceStartY b + 1 + (i.val : Int) < sourceStoreY w := by
  have hi := i.isLt
  cases b <;> cases w <;>
    simp [northRunCount, sourceStartY, sourceStoreY] at hi ⊢ <;> omega

theorem runRaw_ne_terminal (p : Parity) (b w : Bool)
    (i : Fin (northRunCount b w)) :
    pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 ≠
      pos (storeX p) (sourceStoreY w) 2 := by
  intro h
  have hy := congrArg (fun q : Position 3 => q 1) h
  have hlt := runY_lt b w i
  simp [pos] at hy
  omega

theorem runMove_mem_nativeStore (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (northRunCount b (delta s b).1)) :
    runMove μ p s b i ∈ nativeStorePiece μ p s b := by
  let q := pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2
  let y := sourceStoreY (delta s b).1
  have hq : q ≠ pos (storeX p) y 2 :=
    runRaw_ne_terminal p b (delta s b).1 i
  apply List.mem_flatMap.mpr
  refine ⟨(q,northRunTile μ p s b i), ?_, ?_⟩
  · simp only [rawStorePiece, List.mem_append]
    left
    right
    apply List.mem_map.mpr
    exact ⟨i,by simp,rfl⟩
  · simp [runMove, q, y, hq]

theorem delayFamily_northPath_index_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (j : Fin (northRunCount b (delta s b).1)) :
    delayFamily.fibre ym
      (some (.north μ (.northPath (transitionOf p s b) j.val))) =
        {(runMove μ p s b j).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht ym
      (.north μ (.northPath (transitionOf p s b) j.val)) rfl hf
    obtain ⟨i,he,hm,htr,hi⟩ := nativeStore_northPath_any
      μ' μ p' s' b' (transitionOf p s b) j.val (q,t) hq hf
    have hp : p' = p := congrArg Transition.parity htr
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    have hij : i = j := Fin.ext hi
    subst i
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,(runMove μ p s b j).1,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (runMove_mem_nativeStore μ p s b j))))
    · have hq := runRaw_ne_terminal p b (delta s b).1 j
      simp [runMove, changedStoreTile, northRunTile, tile2,
        ym, yp, hq]

theorem runMove_position (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (northRunCount b (delta s b).1)) :
    (runMove μ p s b i).1 =
      pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 := by
  have hlt := runY_lt b (delta s b).1 i
  simp [runMove, northShift, pos, hlt, show
    ¬sourceStoreY (delta s b).1 ≤
      sourceStartY b + 1 + (i.val : Int) from Int.not_le.mpr hlt]

theorem runY_before_last (b w : Bool)
    (i : Fin (northRunCount b w))
    (hnext : i.val + 1 < northRunCount b w) :
    sourceStartY b + 1 + (i.val : Int) < sourceStoreY w - 1 := by
  cases b <;> cases w <;>
    simp [northRunCount, sourceStartY, sourceStoreY] at hnext ⊢ <;> omega

theorem runRaw_ne_last (p : Parity) (b w : Bool)
    (i : Fin (northRunCount b w))
    (hnext : i.val + 1 < northRunCount b w) :
    pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 ≠
      pos (storeX p) (sourceStoreY w - 1) 2 := by
  intro h
  have hy := congrArg (fun q : Position 3 => q 1) h
  have hlt := runY_before_last b w i hnext
  simp [pos] at hy
  omega

/-- An internal north-run edge of the actual typed driver station.  The
last run tile is excluded here because its `yp` port is patched to bridge0. -/
theorem runMove_next_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1))
    (hnext : i.val + 1 < northRunCount b (delta s b).1)
    (occupied : Finset (Position 3))
    (hprev : pos (storeX p) (sourceStartY b + (i.val : Int)) 2 ∈ occupied)
    (hvacant : (runMove μ p s b ⟨i.val + 1,hnext⟩).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨runMove μ p s b i, yp, runMove μ p s b ⟨i.val + 1,hnext⟩⟩ := by
  let j : Fin (northRunCount b (delta s b).1) := ⟨i.val + 1,hnext⟩
  let q := pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2
  have hlast : q ≠ pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 :=
    runRaw_ne_last p b (delta s b).1 i hnext
  have hterm : q ≠ pos (storeX p) (sourceStoreY (delta s b).1) 2 :=
    runRaw_ne_terminal p b (delta s b).1 i
  refine ⟨?_, hvacant, ?_, ?_⟩
  · rw [runMove_position μ p s b i, runMove_position μ p s b j]
    change nbr (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2) yp =
      pos (storeX p) (sourceStartY b + 1 + (j.val : Int)) 2
    ext k
    fin_cases k <;> norm_num [j, nbr, Position.translate,
      Direction.step, AxisSign.coefficient, yp, pos] <;> omega
  · have hface : (runMove μ p s b i).2 yp =
        some (.north μ (.northPath (transitionOf p s b) j.val)) := by
      simp [runMove, changedStoreTile, northRunTile, tile2,
        yp, ym, q, hlast, hterm, j]
    have hop : yp.opposite = ym := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (ym, some (.north μ (.northPath (transitionOf p s b) j.val))) t]
    rw [hstock]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_northPath_index_fibre]
  · intro d hne
    by_cases hym : d = ym
    · left
      subst d
      have hgeom : nbr (pos (storeX p)
          (sourceStartY b + 1 + (i.val : Int)) 2) ym =
          pos (storeX p) (sourceStartY b + (i.val : Int)) 2 := by
        ext k
        fin_cases k <;> norm_num [nbr, Position.translate,
          Direction.step, AxisSign.coefficient, ym, pos] <;> omega
      rw [runMove_position μ p s b i, hgeom]
      exact hprev
    · right
      have hyp : d ≠ yp := by simpa only using hne
      simp [indexedIncoming, runMove, changedStoreTile,
        northRunTile, tile2, hym, hyp, q, hlast, hterm]

end Tile.Construction.Passes.Delay.StoreRun



end

-- source: Tile.Construction.Passes.Delay.StoreRunRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRunRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

theorem move_eq_runMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    move μ p s b i.val = runMove μ p s b i := by
  apply Prod.ext
  · simpa [move,runPos] using (runMove_position μ p s b i).symm
  · rfl

theorem run_next (p : Parity) (b : Bool) (i : Nat) :
    nbr (runPos p b i) yp = runPos p b (i+1) := by
  ext k
  fin_cases k <;> norm_num [runPos,nbr,Position.translate,
    Direction.step,AxisSign.coefficient,yp,pos] <;> omega

theorem next_vacant (p : Parity) (b : Bool) (i : Nat) :
    runPos p b (i+1) ∉ occupied p b i := by
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 + ((i+1 : Nat) : Int) = sourceStartY b at h
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    have hj' := Finset.mem_range.mp hj
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 + (j : Int) =
      sourceStartY b + 1 + ((i+1 : Nat) : Int) at h
    omega

theorem previous_occupied (p : Parity) (b : Bool) (i : Nat) :
    nbr (runPos p b i) ym ∈ occupied p b i := by
  by_cases hz : i = 0
  · subst i
    have he : nbr (runPos p b 0) ym =
        pos (storeX p) (sourceStartY b) 2 := by
      cases p <;> cases b <;> decide
    simp [he,occupied]
  · have hnext := run_next p b (i-1)
    have he : i-1+1 = i := by omega
    rw [he] at hnext
    have hprev : nbr (runPos p b i) ym = runPos p b (i-1) := by
      rw [←hnext]
      exact nbr_nbr_opposite _ yp
    rw [hprev]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i-1,by simp only [Finset.mem_range]; omega,rfl⟩

theorem occupied_succ (p : Parity) (b : Bool) (i : Nat) :
    occupied p b (i+1) = insert (runPos p b i) (occupied p b i) := by
  have hr : Finset.range (i+1) = insert i (Finset.range i) := by
    ext j
    simp only [Finset.mem_range,Finset.mem_insert]
    omega
  simp [occupied,hr,Finset.insert_comm]

theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1))
    (hi : i.val + 1 < northRunCount b (delta s b).1) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied p b i.val)
      ⟨move μ p s b i.val, yp, move μ p s b (i.val+1)⟩ := by
  have hstep := runMove_next_localStep S hstock hpos μ p s b i hi
    (occupied p b i.val) ?_ ?_
  · simpa only [move_eq_runMove μ p s b i,
      move_eq_runMove μ p s b ⟨i.val+1,hi⟩] using hstep
  · have hgeom : nbr (runPos p b i.val) ym =
        pos (storeX p) (sourceStartY b + (i.val : Int)) 2 := by
      ext k
      fin_cases k <;> norm_num [runPos,nbr,Position.translate,
        Direction.step,AxisSign.coefficient,ym,pos] <;> omega
    have h := previous_occupied p b i.val
    rw [hgeom] at h
    exact h
  · rw [←move_eq_runMove μ p s b ⟨i.val+1,hi⟩]
    exact next_vacant p b i.val

theorem run_end_y (b w : Bool) :
    sourceStartY b + 1 + (northRunCount b w : Int) = sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem source_bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (occupied p b (northRunCount b (delta s b).1 - 1))
      ⟨move μ p s b (northRunCount b (delta s b).1 - 1),
        yp, storeBridge μ p s b⟩ := by
  let w := (delta s b).1
  let n := northRunCount b w
  have hn : 1 < n := northRunCount_gt_one b w
  have hlast : sourceStartY b + 1 + ((n-1 : Nat) : Int) =
      sourceStoreY w - 1 := by
    have he := run_end_y b w
    omega
  have hprev : pos (storeX p) (sourceStoreY w - 2) 2 ∈
      occupied p b (n-1) := by
    have h := previous_occupied p b (n-1)
    have he : nbr (runPos p b (n-1)) ym =
        pos (storeX p) (sourceStoreY w - 2) 2 := by
      ext k
      fin_cases k <;> norm_num [runPos,nbr,Position.translate,
        Direction.step,AxisSign.coefficient,ym,pos] <;> omega
    rw [he] at h
    exact h
  have hvacant : pos (storeX p) (sourceStoreY w) 2 ∉
      occupied p b (n-1) := by
    have h := next_vacant p b (n-1)
    have he : runPos p b ((n-1)+1) =
        pos (storeX p) (sourceStoreY w) 2 := by
      ext k
      fin_cases k <;> norm_num [runPos,pos] <;> omega
    rw [he] at h
    exact h
  have h := lastNorthRun_storeBridge_localStep S hstock hpos μ p s b
    (occupied p b (n-1)) hprev hvacant
  have he : move μ p s b (n-1) =
      (pos (storeX p) (sourceStoreY w - 1) 2,
        patchedLastNorthRunTile μ p s b) := by
    apply Prod.ext
    · simp [move,runPos,hlast]
    · apply funext
      intro e
      simp [move,runPos,patchedLastNorthRunTile,lastNorthRunIndex,
        northRunTile,hlast,n,w]
  change LocalStepOK S (canonicalIndex S.tileSet)
    (occupied p b (n-1))
    ⟨move μ p s b (n-1),yp,storeBridge μ p s b⟩
  rw [he]
  exact h

theorem bridge_prev_occupied (p : Parity) (b w : Bool) :
    pos (storeX p) (sourceStoreY w - 1) 2 ∈
      occupied p b (northRunCount b w) := by
  let n := northRunCount b w
  have hn := northRunCount_gt_one b w
  have hy : runPos p b (n-1) =
      pos (storeX p) (sourceStoreY w - 1) 2 := by
    have he := run_end_y b w
    ext k
    fin_cases k <;> norm_num [runPos,pos] <;> omega
  rw [←hy]
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨n-1,by simp only [Finset.mem_range]; omega,rfl⟩

theorem firstTerminal_vacant (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (firstTerminalNative μ p s b).1 ∉
      occupied p b (northRunCount b (delta s b).1) := by
  intro hm
  have htarget : (firstTerminalNative μ p s b).1 =
      pos (storeX p) (sourceStoreY (delta s b).1 + 1) 2 := rfl
  rw [htarget] at hm
  rcases Finset.mem_insert.mp hm with he | hm
  · have hy := congrFun he (1 : Fin 3)
    have hsmall : sourceStartY b ≤ 3 := by cases b <;> decide
    have hlarge : 16 ≤ sourceStoreY (delta s b).1 := by
      cases hw : (delta s b).1 <;> simp [sourceStoreY,hw]
    change sourceStoreY (delta s b).1 + 1 = sourceStartY b at hy
    omega
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
    have hlt := Finset.mem_range.mp hi
    have hy := congrFun he (1 : Fin 3)
    have hend := run_end_y b (delta s b).1
    change sourceStartY b + 1 + (i : Int) =
      sourceStoreY (delta s b).1 + 1 at hy
    omega

theorem bridge_terminal_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      (occupied p b (northRunCount b (delta s b).1))
      [storeBridge μ p s b,firstTerminalNative μ p s b] := by
  simp only [RouteOK]
  exact ⟨⟨yp,storeBridge_firstTerminal_localStep S hstock hpos μ p s b _
    (bridge_prev_occupied p b (delta s b).1)
    (firstTerminal_vacant μ p s b)⟩,trivial⟩

/-- Actual source run, inserted bridge, and first translated terminal in one
structural RouteOK component. -/
theorem run_bridge_terminal_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (n k : Nat) (hbound : k+n = northRunCount b (delta s b).1) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p b k)
      ((List.range' k n).map (move μ p s b) ++
        [storeBridge μ p s b,firstTerminalNative μ p s b]) := by
  induction n generalizing k with
  | zero =>
    have hk : k = northRunCount b (delta s b).1 := by omega
    subst k
    simpa only [List.range',List.map_nil,List.nil_append] using
      bridge_terminal_route S hstock hpos μ p s b
  | succ n ih =>
    cases n with
    | zero =>
      have hk : k = northRunCount b (delta s b).1 - 1 := by omega
      subst k
      simp only [List.range',List.map_cons,List.map_nil,List.cons_append,
        List.nil_append,RouteOK]
      refine ⟨⟨yp,source_bridge_localStep S hstock hpos μ p s b⟩,?_⟩
      change RouteOK S (canonicalIndex S.tileSet)
        (insert (runPos p b (northRunCount b (delta s b).1 - 1))
          (occupied p b (northRunCount b (delta s b).1 - 1)))
        [storeBridge μ p s b,firstTerminalNative μ p s b]
      rw [←occupied_succ]
      simpa [show northRunCount b (delta s b).1 - 1 + 1 =
        northRunCount b (delta s b).1 by have h := northRunCount_gt_one b (delta s b).1; omega]
        using bridge_terminal_route S hstock hpos μ p s b
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (occupied p b k)
        ⟨move μ p s b k,out,move μ p s b (k+1)⟩) ∧ _
      constructor
      · exact ⟨yp,source_localStep S hstock hpos μ p s b
          ⟨k,by omega⟩ (by change k+1 < _; omega)⟩
      · change RouteOK S (canonicalIndex S.tileSet)
          (insert (runPos p b k) (occupied p b k))
          ((List.range' (k+1) (n+1)).map (move μ p s b) ++
            [storeBridge μ p s b,firstTerminalNative μ p s b])
        rw [←occupied_succ]
        exact ih (k+1) (by omega)

theorem full_run_bridge_terminal_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      {pos (storeX p) (sourceStartY b) 2}
      (((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
        [storeBridge μ p s b,firstTerminalNative μ p s b]) := by
  have h := run_bridge_terminal_route S hstock hpos μ p s b
    (northRunCount b (delta s b).1) 0 (by omega)
  have heq : (List.range' 0 (northRunCount b (delta s b).1)).map
        (move μ p s b) =
      (List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi : i < northRunCount b (delta s b).1 := by simpa using h₂
      simpa [List.getElem_finRange] using
        move_eq_runMove μ p s b ⟨i,hi⟩
  simpa only [heq,occupied,Finset.range_zero,Finset.image_empty,
    Finset.insert_empty] using h

end Tile.Construction.Passes.Delay.StoreRunRoute



end

-- source: Tile.Construction.Passes.Delay.PassRouteRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.StoreRunRoute

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StoreNorth

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.PassRouteNorth

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Inventory

theorem localStep_enlarge (S : System 3 Label)
    (index : PortIndex 3 Label) (A B : Finset (Position 3))
    (row : SingletonRow 3 Label)
    (h : LocalStepOK S index A row) (hsub : A ⊆ B)
    (hfresh : row.next.1 ∉ B) : LocalStepOK S index B row := by
  refine ⟨h.1,hfresh,h.2.2.1,?_⟩
  intro d hd
  rcases h.2.2.2 d hd with hb | he
  · exact Or.inl (hsub hb)
  · exact Or.inr he

theorem route_addOccupied (S : System 3 Label)
    (index : PortIndex 3 Label) (A extra : Finset (Position 3))
    (moves : List (PhysicalMove 3 Label))
    (h : RouteOK S index A moves)
    (hdis : ∀ m ∈ moves, m.1 ∉ extra) :
    RouteOK S index (A ∪ extra) moves := by
  induction moves generalizing A with
  | nil => trivial
  | cons a moves ih =>
    cases moves with
    | nil => trivial
    | cons b rest =>
      rcases h with ⟨⟨d,hd⟩,ht⟩
      refine ⟨⟨d,localStep_enlarge S index A (A ∪ extra) _ hd
        Finset.subset_union_left ?_⟩,?_⟩
      · intro hb
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hd.2.1 hb
        · exact hdis b (by simp) hb
      · have hr := ih (insert a.1 A) ht
          (fun m hm => hdis m (List.mem_cons_of_mem a hm))
        simpa only [Finset.insert_union] using hr

theorem route_splice (S : System 3 Label)
    (index : PortIndex 3 Label) (A : Finset (Position 3))
    (pre : List (PhysicalMove 3 Label))
    (sentinel : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (occupiedAfter A pre) (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons b rest => exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

theorem expand_start (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (startMoves μ p s b).flatMap (expandMove μ p s b) =
      startMoves μ p s b := by
  cases hw : (delta s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,
      storeX,sourceStartY,sourceStoreY,pos,hw]

theorem expand_run (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    expandMove μ p s b
      (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
        northRunTile μ p s b i) = [runMove μ p s b i] := by
  have hb := runRaw_ne_terminal p b (delta s b).1 i
  simp [expandMove,patchMove,runMove,hb]

theorem expand_terminal (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b).flatMap
      (expandMove μ p s b) =
        storeBridge μ p s b :: terminalMoves μ p s b := by
  cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,expandMove,
      storeX,pos]

theorem nativeStore_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeStorePiece μ p s b = startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b := by
  change ((startMoves μ p s b ++
      (List.finRange (northRunCount b (delta s b).1)).map
        (fun i => (pos (storeX p)
            (sourceStartY b + 1 + (i.val : Int)) 2,
          northRunTile μ p s b i))) ++
      (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b)).flatMap
      (expandMove μ p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves μ p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (delta s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- Exact source-order expansion of the typed driver's actual template.
The store run and inserted bridge are the same moves checked by RouteOK. -/
theorem driver_template_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Driver.driver μ p).template s b =
      readerPiece μ p s b ++ startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b ++
      nativeReturnPiece μ p s b ++
      guidePiece μ p (delta s b).2 ++
      [(pos 31 1 0,forkTile μ p s b)] := by
  simp only [Tile.Construction.Passes.Delay.Driver.driver,
      Tile.Construction.Passes.Delay.Driver.localMoves,
    stationPiece,nativeStationPiece,nativeStore_decomposition]
  simp only [List.append_assoc]

/-- The common reader/store prefix is exactly the source reader and start list. -/
theorem start_eq_cornerPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerPiece μ p s b ++ startMoves μ p s b = readerCornerPrefix μ p s b := by
  cases p <;>
    simp [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,startMoves,
      oddReaderStorePrefix,readerStoreRoute,readerPiece,storeX,List.append_assoc]

theorem runList_head (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    let n := northRunCount b (delta s b).1
    ((List.finRange n).map (runMove μ p s b)).head? =
      some (runMove μ p s b ⟨0, by
        have h := northRunCount_gt_one b (delta s b).1
        omega⟩) := by
  have hn : 0 < northRunCount b (delta s b).1 := by
    have h := northRunCount_gt_one b (delta s b).1
    omega
  dsimp only
  rw [List.head?_eq_getElem?]
  simp [List.finRange, List.getElem?_ofFn, hn]

theorem runList_cons (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    let n := northRunCount b (delta s b).1
    let run := (List.finRange n).map (runMove μ p s b)
    run = runMove μ p s b ⟨0, by
      have h := northRunCount_gt_one b (delta s b).1
      omega⟩ :: run.tail := by
  have hh := runList_head μ p s b
  dsimp only at hh ⊢
  cases hrun : (List.finRange (northRunCount b (delta s b).1)).map
      (runMove μ p s b) with
  | nil => simp [hrun] at hh
  | cons a tail =>
    simp [hrun] at hh
    subst a
    simp [hrun]

theorem runMove_zero (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    runMove μ p s b ⟨0, by
      have h := northRunCount_gt_one b (delta s b).1
      omega⟩ =
      (pos (storeX p) (sourceStartY b + 1) 2,
        firstNorthRunTile μ p s b) := by
  have hlarge : 16 ≤ sourceStoreY (delta s b).1 := by
    cases hw : (delta s b).1 <;> simp [sourceStoreY, hw]
  have hsmall : sourceStartY b ≤ 3 := by cases b <;> decide
  have hlt : sourceStartY b + 1 < sourceStoreY (delta s b).1 - 1 := by omega
  have hq1 : pos (storeX p) (sourceStartY b + 1) 2 ≠
      pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 := by
    intro he
    have hy := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 = sourceStoreY (delta s b).1 - 1 at hy
    omega
  have hq2 : pos (storeX p) (sourceStartY b + 1) 2 ≠
      pos (storeX p) (sourceStoreY (delta s b).1) 2 := by
    intro he
    have hy := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 = sourceStoreY (delta s b).1 at hy
    omega
  simp [runMove,firstNorthRunTile,changedStoreTile,northShift,
    hq1,hq2,storeX,pos, hlt]
  constructor
  · omega
  · funext e
    have hy1 : sourceStartY b + 1 ≠ sourceStoreY (delta s b).1 - 1 := by
      omega
    have hy2 : sourceStartY b + 1 ≠ sourceStoreY (delta s b).1 := by
      omega
    simp [hy1, hy2]

/-- Reuse the complete north-run route after the common reader/store prefix.
All remaining run destinations are checked against accumulated prefix cells. -/
theorem runTerminalPrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A (readerCornerPrefix μ p s b))
    (hdis : ∀ m ∈ ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++ [storeBridge μ p s b,firstTerminalNative μ p s b],
      m.1 ∉ Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A
          (readerCornerPrefix μ p s b)) :
    RouteOK S (canonicalIndex S.tileSet) A (runTerminalPrefix μ p s b) := by
  let zero : Fin (northRunCount b (delta s b).1) :=
    ⟨0,by have h := northRunCount_gt_one b (delta s b).1; omega⟩
  have hfirstmem : runMove μ p s b zero ∈
      ((List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b)) ++
        [storeBridge μ p s b,firstTerminalNative μ p s b] := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨zero,by simp,rfl⟩
  have hfirstVac : pos (storeX p) (sourceStartY b+1) 2 ∉ A := by
    intro ha
    apply hdis _ hfirstmem
    have hz := runMove_zero μ p s b
    change runMove μ p s b zero = _ at hz
    rw [hz,Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    exact Or.inl ha
  have hcorner : pos (storeX p) (sourceStartY b) 2 ∈ occupiedAfter A
      (readerCornerPrefix μ p s b) := by
    change pos (storeX p) (sourceStartY b) 2 ∈
      Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A (readerCornerPrefix μ p s b)
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    right
    simp [readerCornerPrefix]
  have hfirst := readerFirstRunPrefix_route S hstock hpositive μ p s b A hpre hfirstVac
  have hrun := full_run_bridge_terminal_route S hstock hpositive μ p s b
  have hpost := route_addOccupied S (canonicalIndex S.tileSet)
    {pos (storeX p) (sourceStartY b) 2} (occupiedAfter A (readerCornerPrefix μ p s b))
    _ hrun hdis
  have hpost' : RouteOK S (canonicalIndex S.tileSet)
      (occupiedAfter A (readerCornerPrefix μ p s b))
      (((List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b)) ++
        [storeBridge μ p s b,firstTerminalNative μ p s b]) := by
    simpa [Finset.singleton_union,Finset.insert_eq_of_mem hcorner] using hpost
  have hsplit := runList_cons μ p s b
  dsimp only at hsplit
  rw [runTerminalPrefix,hsplit]
  have hroute := route_splice S (canonicalIndex S.tileSet) A (readerCornerPrefix μ p s b)
    (runMove μ p s b zero)
    (((List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b)).tail ++
      [storeBridge μ p s b,firstTerminalNative μ p s b])
    (by simpa only [readerFirstRunPrefix,zero,runMove_zero] using hfirst)
    (by rw [hsplit] at hpost'; exact hpost')
  simpa only [List.append_assoc,List.cons_append] using hroute

end Tile.Construction.Passes.Delay.PassRouteRun



end

-- source: Tile.Construction.Passes.Delay.TerminalIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TerminalIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreRoute

/-- An internal terminal receiver forces the source parity and transition.
The same finite source classification handles both terminal geometries. -/
theorem raw_receiver (μ μ₀ : Mode) (p p₀ : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (i : Fin (terminalCount p₀ - 1)) (x : PhysicalMove 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 (receiverDir p₀ i) = some (edgeWire μ₀ p₀ tr₀ i)) :
    ∃ h : p = p₀, x = rawNext μ p₀ s b i ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ := by
  cases p₀ <;> fin_cases i
  all_goals
    simp only [rawStorePiece,List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterminal
    · cases p
      · simp [storeX] at hstart
        rcases hstart with rfl | rfl | rfl
        all_goals simp [receiverDir,edgeWire,terminalCount,startTile,
          bridgeStartTile,northCornerTile,tile2,xm,xp,yp,ym,zp,zm] at hf
      · simp [storeX] at hstart
        rcases hstart with (rfl | rfl) | rfl | rfl
        all_goals simp [receiverDir,edgeWire,terminalCount,startTile,
          startSecondTile,bridgeStartTile,northCornerTile,tile2,xm,xp,yp,ym,zp,zm] at hf
    · obtain ⟨j,_,heq⟩ := List.mem_map.mp hrun
      subst x
      simp [receiverDir,edgeWire,terminalCount,northRunTile,
        tile2,xm,ym,yp,zp] at hf
    · cases p
      · change x ∈ evenTerminal μ .even s b at hterminal
        simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hterminal
        rcases hterminal with rfl | rfl | rfl | rfl | rfl
        all_goals simp [receiverDir,edgeWire,rawNext,nextIndex,rawTerminal,
          terminalCount,evenTerminal,tile2,xm,xp,yp,ym,zp,zm] at hf ⊢
        all_goals exact hf
      · change x ∈ oddTerminal μ .odd s b at hterminal
        simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hterminal
        rcases hterminal with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp [receiverDir,edgeWire,rawNext,nextIndex,rawTerminal,
          terminalCount,oddTerminal,tile2,xm,xp,yp,ym,zp,zm] at hf ⊢
        all_goals exact hf

theorem rawNext_ne_first (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    (rawNext μ p₀ s b i).1 ≠
      pos (storeX p₀) (sourceStoreY (delta s b).1) 2 := by
  cases p₀ <;> fin_cases i <;>
    simp [rawNext,nextIndex,terminalCount,rawTerminal,evenTerminal,oddTerminal,storeX,pos]

theorem rawNext_patched (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    changedStoreTile μ p₀ s b (rawNext μ p₀ s b i).1
      (rawNext μ p₀ s b i).2 =
        (terminalMove μ p₀ s b (nextIndex p₀ i)).2 := by
  cases p₀ <;> fin_cases i <;>
    simp [rawNext,terminalMove,nextIndex,terminalCount,
      terminalMoves,rawTerminal,evenTerminal,oddTerminal,patchMove,changedStoreTile,
      storeX,pos]

theorem nativeStore_receiver (μ μ₀ : Mode) (p p₀ : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (i : Fin (terminalCount p₀ - 1))
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 (receiverDir p₀ i) =
      some (edgeWire μ₀ p₀ tr₀ i)) :
    p = p₀ ∧ x.2 = (terminalMove μ p₀ s b (nextIndex p₀ i)).2 ∧
      μ = μ₀ ∧ transitionOf p₀ s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hterminal : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hterminal,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · cases p₀ <;> fin_cases i <;> simp [receiverDir,terminalCount,
        storeBridge,tile2,xm,zp,ym,yp] at hf
    · have heq : changedStoreTile μ p s b q t (receiverDir p₀ i) =
          t (receiverDir p₀ i) := by
        cases p₀ <;> fin_cases i <;> simp [receiverDir,terminalCount,
          changedStoreTile,xm,zp,ym,yp]
      rw [hterminal] at heq
      change changedStoreTile μ p s b
        (pos (storeX p) (sourceStoreY (delta s b).1) 2)
        t (receiverDir p₀ i) = _ at hf
      rw [heq] at hf
      obtain ⟨hp,hqt,_,_⟩ := raw_receiver μ μ₀ p p₀ s b tr₀ i
        (q,t) hraw hf
      subst p
      have hq := congrArg Prod.fst hqt
      rw [hterminal] at hq
      exact False.elim (rawNext_ne_first μ p₀ s b i hq.symm)
  · simp only [hterminal,↓reduceIte,List.mem_singleton] at hpart
    subst x
    have heq : changedStoreTile μ p s b q t (receiverDir p₀ i) =
        t (receiverDir p₀ i) := by
      cases p₀ <;> fin_cases i <;> simp [receiverDir,terminalCount,
        changedStoreTile,xm,zp,ym,yp]
    change changedStoreTile μ p s b q t (receiverDir p₀ i) = _ at hf
    rw [heq] at hf
    obtain ⟨hp,hqt,hm,htr⟩ := raw_receiver μ μ₀ p p₀ s b tr₀ i
      (q,t) hraw hf
    subst p
    have hq := congrArg Prod.fst hqt
    have ht := congrArg Prod.snd hqt
    change q = (rawNext μ p₀ s b i).1 at hq
    change t = (rawNext μ p₀ s b i).2 at ht
    rw [hq,ht]
    exact ⟨rfl,rawNext_patched μ p₀ s b i,hm,htr⟩

theorem terminalNext_mem (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    ∃ q, (q,(terminalMove μ p₀ s b (nextIndex p₀ i)).2) ∈
      nativeStorePiece μ p₀ s b := by
  let x := rawNext μ p₀ s b i
  have hraw : x ∈ rawStorePiece μ p₀ s b := by
    apply List.mem_append.mpr
    right
    cases p₀ <;> apply List.getElem_mem
  have hne : x.1 ≠ pos (storeX p₀)
      (sourceStoreY (delta s b).1) 2 := rawNext_ne_first μ p₀ s b i
  refine ⟨northShift (sourceStoreY (delta s b).1) x.1,
    List.mem_flatMap.mpr ⟨x,hraw,?_⟩⟩
  simp only [hne,↓reduceIte,List.mem_singleton]
  exact Prod.ext rfl (rawNext_patched μ p₀ s b i).symm

theorem terminal_receiver_fibre (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    delayFamily.fibre (receiverDir p₀ i)
      (some (receiverWire μ p₀ s b i)) =
        {(terminalMove μ p₀ s b (nextIndex p₀ i)).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht
      (receiverDir p₀ i) (receiverWire μ p₀ s b i) (by
        cases p₀ <;> fin_cases i <;> rfl) hf
    obtain ⟨hp,he,hm,htr⟩ := nativeStore_receiver μ' μ p' p₀ s' b'
      (transitionOf p₀ s b) i (q,t) hq (by
        simpa [receiverWire] using hf)
    subst p'
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    obtain ⟨q,hq⟩ := terminalNext_mem μ p₀ s b i
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_),?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p₀,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · cases p₀ <;> fin_cases i <;>
        simp [receiverWire,edgeWire,receiverDir,terminalMove,nextIndex,
          terminalCount,terminalMoves,rawTerminal,evenTerminal,oddTerminal,patchMove,
          changedStoreTile,tile2,xm,zp,ym,yp,pos,storeX]

theorem output_opposite (p₀ : Parity) (i : Fin (terminalCount p₀ - 1)) :
    (outputDir p₀ i).opposite = receiverDir p₀ i := by
  cases p₀ <;> fin_cases i <;> decide

theorem terminal_output (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    (terminalMove μ p₀ s b ⟨i.val, by
      have h := i.isLt
      omega⟩).2 (outputDir p₀ i) =
        some (receiverWire μ p₀ s b i) := by
  cases p₀ <;> fin_cases i <;>
    simp [terminalMove,terminalCount,terminalMoves,rawTerminal,evenTerminal,oddTerminal,
      patchMove,outputDir,receiverDir,receiverWire,edgeWire,changedStoreTile,
      tile2,xp,xm,zm,zp,ym,yp,pos,storeX] <;> decide

theorem terminal_neighbor_next (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    nbr (terminalMove μ p₀ s b ⟨i.val, by
      have h := i.isLt
      omega⟩).1 (outputDir p₀ i) =
        (terminalMove μ p₀ s b (nextIndex p₀ i)).1 := by
  cases p₀ <;> fin_cases i <;> ext k <;> fin_cases k <;>
    simp [terminalMove,nextIndex,terminalCount,terminalMoves,
      evenTerminal,oddTerminal,patchMove,northShift,outputDir,receiverDir,nbr,pos,
      Position.translate,Direction.step,Pi.single_apply,
      AxisSign.coefficient,Fin.ext_iff,zm,xp] <;> omega

theorem terminal_neighbor_prev (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    nbr (terminalMove μ p₀ s b ⟨i.val, by
      have h := i.isLt
      omega⟩).1 (previousDir p₀ i) = previousPos μ p₀ s b i := by
  cases p₀ <;> fin_cases i <;> ext k <;> fin_cases k <;>
    simp [terminalMove,previousPos,previousDir,terminalCount,
      terminalMoves,rawTerminal,evenTerminal,oddTerminal,patchMove,northShift,nbr,pos,
      storeBridge,storeX,Position.translate,Direction.step,Pi.single_apply,
      AxisSign.coefficient,Fin.ext_iff,ym,zp,xm] <;> omega

theorem terminal_other_empty (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) (d : Direction 3)
    (hout : d ≠ outputDir p₀ i) (hprev : d ≠ previousDir p₀ i) :
    (terminalMove μ p₀ s b ⟨i.val, by
      have h := i.isLt
      omega⟩).2 d = none := by
  cases p₀ <;> fin_cases i <;>
    simp [terminalMove,terminalCount,terminalMoves,rawTerminal,evenTerminal,oddTerminal,
      patchMove,outputDir,receiverDir,previousDir,changedStoreTile,
      tile2,xp,xm,zm,zp,ym,yp,pos,storeX] at hout hprev ⊢
  all_goals split_ifs <;> simp_all <;> omega

theorem terminal_step (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1))
    (occupied : Finset (Position 3))
    (hprev : previousPos μ p₀ s b i ∈ occupied)
    (hvacant : (terminalMove μ p₀ s b (nextIndex p₀ i)).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨terminalMove μ p₀ s b ⟨i.val, by
          have h := i.isLt
          omega⟩,
        outputDir p₀ i, terminalMove μ p₀ s b (nextIndex p₀ i)⟩ := by
  refine ⟨terminal_neighbor_next μ p₀ s b i,hvacant,?_,?_⟩
  · change indexedIncoming S (canonicalIndex S.tileSet)
      (terminalMove μ p₀ s b ⟨i.val, by
        have h := i.isLt
        omega⟩).2 (outputDir p₀ i) =
        {(terminalMove μ p₀ s b (nextIndex p₀ i)).2}
    simp only [indexedIncoming,terminal_output,hpositive,↓reduceIte,
      output_opposite]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (receiverDir p₀ i,some (receiverWire μ p₀ s b i)) t]
    rw [hstock]
    rw [← Tile.Construction.Family.Family.mem_fibre,terminal_receiver_fibre]
  · intro d hne
    by_cases hp : d = previousDir p₀ i
    · left
      subst d
      rw [terminal_neighbor_prev]
      exact hprev
    · right
      have hnone := terminal_other_empty μ p₀ s b i d hne hp
      simp [indexedIncoming,hnone]

theorem terminal_positions_injective (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool) :
    Function.Injective (fun j : Fin (terminalCount p₀) =>
      (terminalMove μ p₀ s b j).1) := by
  intro i j h
  cases p₀ <;> fin_cases i <;> fin_cases j <;>
    simp [terminalMove,terminalCount,terminalMoves,evenTerminal,oddTerminal,
      patchMove,northShift,storeX,pos] at h ⊢ <;> omega

theorem terminalNat_eq (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (k : Nat) (hk : k < terminalCount p₀) :
    terminalNat μ p₀ s b k = terminalMove μ p₀ s b ⟨k,hk⟩ := by
  simp [terminalNat,Nat.mod_eq_of_lt hk]

theorem terminalOccupied_succ (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) (k : Nat) :
    terminalOccupied μ p₀ s b B (k+1) =
      insert (terminalNat μ p₀ s b k).1 (terminalOccupied μ p₀ s b B k) := by
  exact Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied_succ B (terminalNat μ p₀ s b) k

theorem terminal_previous_occupied (μ : Mode) (p₀ : Parity) (s : DState)
    (b : Bool) (B : Finset (Position 3))
    (hcut : TerminalCut μ p₀ s b B)
    (i : Fin (terminalCount p₀ - 1)) :
    previousPos μ p₀ s b i ∈ terminalOccupied μ p₀ s b B i.val := by
  by_cases hzero : i.val = 0
  · have hpos : previousPos μ p₀ s b i = (storeBridge μ p₀ s b).1 := by
      cases p₀ <;> fin_cases i <;> simp_all [previousPos,terminalCount]
    rw [hpos]
    exact Finset.mem_union_left _ hcut.1
  · have hpos : previousPos μ p₀ s b i = (terminalNat μ p₀ s b (i.val-1)).1 := by
      cases p₀ <;> fin_cases i <;> simp_all [previousPos,terminalNat,terminalCount]
    rw [hpos]
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨i.val-1,by simp; omega,rfl⟩

theorem terminal_next_vacant (μ : Mode) (p₀ : Parity) (s : DState)
    (b : Bool) (B : Finset (Position 3))
    (hcut : TerminalCut μ p₀ s b B)
    (i : Fin (terminalCount p₀ - 1)) :
    (terminalMove μ p₀ s b (nextIndex p₀ i)).1 ∉
      terminalOccupied μ p₀ s b B i.val := by
  intro hmem
  rcases Finset.mem_union.mp hmem with hB | hprior
  · exact hcut.2 (nextIndex p₀ i) hB
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hprior
    have hj' : j < terminalCount p₀ := by
      have hi := i.isLt
      simp only [Finset.mem_range] at hj
      omega
    have he' := terminal_positions_injective μ p₀ s b
      (show (terminalMove μ p₀ s b ⟨j,hj'⟩).1 =
        (terminalMove μ p₀ s b (nextIndex p₀ i)).1 by
        simpa [terminalNat_eq μ p₀ s b j hj'] using he)
    have hidx := congrArg Fin.val he'
    simp [nextIndex] at hidx
    have hjlt : j < i.val := Finset.mem_range.mp hj
    omega

theorem terminal_range_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) (hcut : TerminalCut μ p₀ s b B)
    (n k : Nat) (hbound : k+n ≤ terminalCount p₀) :
    RouteOK S (canonicalIndex S.tileSet)
      (terminalOccupied μ p₀ s b B k)
      ((List.range' k n).map (terminalNat μ p₀ s b)) := by
  apply Tile.Construction.Passes.Delay.IndexedRoute.indexed_range_route
    S (canonicalIndex S.tileSet) (terminalNat μ p₀ s b)
    (terminalOccupied μ p₀ s b B) (terminalCount p₀)
    (terminalOccupied_succ μ p₀ s b B) ?_ n k hbound
  intro k hk
  let i : Fin (terminalCount p₀ - 1) := ⟨k,by omega⟩
  refine ⟨outputDir p₀ i,?_⟩
  have h := terminal_step S hstock hpositive μ p₀ s b i
    (terminalOccupied μ p₀ s b B k)
    (terminal_previous_occupied μ p₀ s b B hcut i)
    (terminal_next_vacant μ p₀ s b B hcut i)
  simpa only [i,terminalNat_eq μ p₀ s b k (by omega),
    terminalNat_eq μ p₀ s b (k+1) (by omega),nextIndex] using h

theorem terminalMoves_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) (hcut : TerminalCut μ p₀ s b B) :
    RouteOK S (canonicalIndex S.tileSet) B
      (terminalMoves μ p₀ s b) := by
  have h := terminal_range_route S hstock hpositive μ p₀ s b B hcut
    (terminalCount p₀) 0 (by omega)
  have heq : (List.range' 0 (terminalCount p₀)).map (terminalNat μ p₀ s b) =
      terminalMoves μ p₀ s b := by
    apply List.ext_getElem
    · cases p₀ <;> simp [terminalCount,terminalMoves,evenTerminal,oddTerminal]
    · intro i h₁ h₂
      have hi : i < terminalCount p₀ := by
        simpa [terminalMoves_length] using h₂
      simpa [List.getElem_range',terminalNat_eq μ p₀ s b i hi,
        terminalMove] using
        (show terminalNat μ p₀ s b i = terminalMove μ p₀ s b ⟨i,hi⟩
          from terminalNat_eq μ p₀ s b i hi)
  simpa [heq,terminalOccupied,Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied] using h

end Tile.Construction.Passes.Delay.TerminalIndexed



end

-- source: Tile.Construction.Passes.Delay.LoRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LoRoute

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

theorem oddLoTail_normalized (μ : Mode) (s : DState) (b : Bool) :
    (oddLoTail μ .odd s b).map (fun (q,t) =>
      (q,changedLoTile μ .odd s b q t)) =
      [oddLoMove μ (delta s b).2] := by
  simp only [oddLoTail,List.map_cons,List.map_nil]
  congr 2
  funext e
  simp [changedLoTile,oddLoMove,tile2]
  split_ifs <;> simp_all [xm,xp,zp]

/-- The complete patched source LO list, in source order. -/
theorem loTail_normalized (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b).map
      (fun (q,t) => (q,changedLoTile μ p s b q t))) =
    (List.finRange (loCount p)).map (loMove μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    cases p <;> simp [loCount,evenLoTail,oddLoTail,List.finRange_succ,List.map_cons,List.map_nil,
        loMove]
    all_goals repeat' apply And.intro
    all_goals funext e <;>
      simp [changedLoTile,tile2,pos] <;> split_ifs <;> simp_all [xm,xp,zp]

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

end Tile.Construction.Passes.Delay.LoRoute



end

-- source: Tile.Construction.Passes.Delay.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Store Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreRun Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.GuideFork Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Station Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard)

/-- The composed source phases are exactly the actual driver template. -/
theorem wholeStation_template (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    wholeStation μ p s b = (driver μ p).template s b := by
  rw [driver_template_decomposition,start_eq_cornerPrefix]
  simp only [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
    beforeTerminal,nativeReturnPiece]
  rw [loTail_normalized]
  simp [loPiece,forkMove,List.append_assoc]

theorem positions_avoid_initial (p : Parity) (b w final : Bool) :
    (Tile.Construction.Passes.Delay.Positions.stationPositions p b w).all
      (fun q => decide (q ∉ ({readGuard b,exitGuard final,pos (-1) 1 0} : Finset (Position 3)))) =
          true := by
  cases p <;> cases b <;> cases w <;> cases final <;> decide

/-- Every actual station destination avoids the fixed initial blockers. -/
theorem station_initial_vacant (μ : Mode) (p : Parity) (s : DState) (b final : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ wholeStation μ p s b) :
    m.1 ∉ stationInitial μ p s b final := by
  have hp : m.1 ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b (delta s b).1 := by
    rw [←Tile.Construction.Passes.Delay.Positions.localMoves_positions μ p s b]
    apply List.mem_map.mpr
    refine ⟨m,?_,rfl⟩
    simpa only [wholeStation_template,driver] using hm
  have h := List.all_eq_true.mp (positions_avoid_initial p b (delta s b).1 final) m.1 hp
  simpa [stationInitial,driver,Finset.mem_insert,Finset.mem_union,or_assoc] using h

/-- The actual positioned station is injective before any environment is added. -/
theorem wholeStation_nodup (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((wholeStation μ p s b).map Prod.fst).Nodup := by
  rw [wholeStation_template]
  exact Tile.Construction.Passes.Delay.Positions.localMoves_positions_nodup μ p s b

/-- Any suffix cell stays vacant after its actual prefix: the source path is
injective and the initial blocker cut excludes that cell. -/
theorem suffix_vacant (A : Finset (Position 3))
    (pre tail : List (PhysicalMove 3 Label)) (m : PhysicalMove 3 Label)
    (hnd : ((pre ++ tail).map Prod.fst).Nodup) (hm : m ∈ tail) (hA : m.1 ∉ A) :
    m.1 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre := by
  induction pre generalizing A with
  | nil => exact hA
  | cons a pre ih =>
    have hn : a.1 ∉ (pre ++ tail).map Prod.fst ∧ ((pre ++ tail).map Prod.fst).Nodup := by
      simpa only [List.cons_append,List.map_cons,List.nodup_cons] using hnd
    apply ih (insert a.1 A) hn.2
    intro hmem
    rcases Finset.mem_insert.mp hmem with he | ha
    · apply hn.1
      rw [←he]
      exact List.mem_map.mpr ⟨m,List.mem_append_right pre hm,rfl⟩
    · exact hA ha

/-- Produce a whole suffix cut from the actual station's position facts. -/
theorem actual_suffix_vacant (μ : Mode) (p : Parity) (s : DState) (b final : Bool)
    (pre tail : List (PhysicalMove 3 Label))
    (hsplit : wholeStation μ p s b = pre ++ tail)
    (m : PhysicalMove 3 Label) (hm : m ∈ tail) :
    m.1 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter (stationInitial μ p s b final)
        pre := by
  apply suffix_vacant _ pre tail m
  · rw [←hsplit]
    exact wholeStation_nodup μ p s b
  · exact hm
  · apply station_initial_vacant μ p s b final m
    rw [hsplit]
    exact List.mem_append_right pre hm

/-- The actual initial cut provides every reader and store-entry premise. -/
theorem readerCorner_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (readerCornerPrefix μ p s b) := by
  have hreader := readerRisePrefix_route S hstock hpositive μ p s b
    (stationInitial μ p s b final)
    (by simp [stationInitial,driver])
    (by cases b <;> simp [stationInitial,driver,readGuard])
    (by intro r; cases r <;> cases b <;> cases final <;>
      simp [stationInitial,driver,readGuard,exitGuard,readerPos,branchY,pos])
    (by cases b <;> cases final <;>
      simp [stationInitial,driver,readGuard,exitGuard,sourceStartY,pos])
    (by intro _; cases b <;> cases final <;>
      simp [stationInitial,driver,readGuard,exitGuard,sourceStartY,pos])
  have hbridge := readerBridgePrefix_route S hstock hpositive μ p s b
    (stationInitial μ p s b final) hreader
    (by cases p <;> cases b <;> cases final <;>
      simp [stationInitial,driver,readGuard,exitGuard,sourceStartY,storeX,pos])
  exact readerCornerPrefix_route S hstock hpositive μ p s b
    (stationInitial μ p s b final) hbridge
    (by cases p <;> cases b <;> cases final <;>
      simp [stationInitial,driver,readGuard,exitGuard,sourceStartY,storeX,pos])

theorem firstTerminal_mem (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    firstTerminalNative μ p s b ∈ terminalMoves μ p s b := by
  cases p <;> cases hw : (delta s b).1 <;>
    simp [terminalMoves,evenTerminal,oddTerminal,firstTerminalNative,
      firstTerminalRaw,patchMove,storeX,northShift,hw,pos]

/-- The actual initial cut reaches the first terminal cell without vacancy inputs. -/
theorem runTerminal_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (runTerminalPrefix μ p s b) := by
  apply runTerminalPrefix_route S hstock hpositive μ p s b _
    (readerCorner_route S hstock hpositive μ p s b final)
  intro m hm
  let tail := (List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b) ++
    [storeBridge μ p s b] ++ terminalMoves μ p s b ++ nativeReturnPath μ p s b ++
    loPiece μ p (delta s b).2 ++ guidePiece μ p (delta s b).2 ++ [forkMove μ p s b]
  have hs : wholeStation μ p s b = readerCornerPrefix μ p s b ++ tail := by
    simp [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
      beforeTerminal,tail,List.append_assoc]
  apply actual_suffix_vacant μ p s b final _ tail hs m
  rcases List.mem_append.mp hm with hr | ht
  · simp only [tail,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr)))))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · simp [tail]
    · have h := firstTerminal_mem μ p s b
      simp only [tail,List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

theorem terminalMoves_first (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    terminalMoves μ p s b = firstTerminalNative μ p s b :: (terminalMoves μ p s b).tail := by
  cases p <;> cases hw : (delta s b).1 <;>
    simp [terminalMoves,evenTerminal,oddTerminal,firstTerminalNative,
      firstTerminalRaw,patchMove,storeX,northShift,hw,pos]

/-- All terminal cells are reached at the driver's actual blocker cut. -/
theorem throughTerminal_route_proof (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (throughTerminal μ p s b) := by
  let A := stationInitial μ p s b final
  let pre := beforeTerminal μ p s b
  let B := Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre
  have hcut : Tile.Construction.Passes.Delay.TerminalIndexed.TerminalCut μ p s b B := by
    constructor
    · change (storeBridge μ p s b).1 ∈ Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A
        pre
      rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
      right
      simp [pre,beforeTerminal]
    · intro i
      let tail := terminalMoves μ p s b ++ nativeReturnPath μ p s b ++
        loPiece μ p (delta s b).2 ++ guidePiece μ p (delta s b).2 ++ [forkMove μ p s b]
      have hs : wholeStation μ p s b = pre ++ tail := by
        simp [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
          pre,tail,List.append_assoc]
      apply actual_suffix_vacant μ p s b final pre tail hs
      have hm : Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove μ p s b i ∈
          terminalMoves μ p s b := by
        apply List.getElem_mem
      simp only [tail,List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
  have ht := Tile.Construction.Passes.Delay.TerminalIndexed.terminalMoves_route S hstock hpositive μ
      p s b B hcut
  have hp := runTerminal_route S hstock hpositive μ p s b final
  have hp' : RouteOK S (canonicalIndex S.tileSet) A
      (pre ++ [firstTerminalNative μ p s b]) := by
    simpa [runTerminalPrefix,pre,beforeTerminal,List.append_assoc] using hp
  have hh := terminalMoves_first μ p s b
  rw [hh] at ht
  have h := Tile.Construction.Passes.Delay.IndexedRoute.route_splice S (canonicalIndex S.tileSet) A
      pre
    (firstTerminalNative μ p s b) (terminalMoves μ p s b).tail hp' ht
  change RouteOK S (canonicalIndex S.tileSet) A (pre ++ terminalMoves μ p s b)
  rw [hh]
  exact h

end Tile.Construction.Passes.Delay.StationRoute



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.StationRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.Reader in
open Tile.Construction.Passes.Delay.ReaderRoute in
open Tile.Construction.Passes.Delay.Store in
open Tile.Construction.Passes.Delay.StorePrefix in
open Tile.Construction.Passes.Delay.StoreBridge in
open Tile.Construction.Passes.Delay.StoreCorner in
open Tile.Construction.Passes.Delay.StoreRun in
open Tile.Construction.Passes.Delay.StoreBridge0 in
open Tile.Construction.Passes.Delay.PassRouteRun in
open Tile.Construction.Passes.Delay.Return in
open Tile.Construction.Passes.Delay.ReturnIndexed in
open Tile.Construction.Passes.Delay.ReturnRoute in
open Tile.Construction.Passes.Delay.LoRoute in
open Tile.Construction.Passes.Delay.GuideEntrance in
open Tile.Construction.Passes.Delay.GuideFork in
open Tile.Construction.Passes.Delay.Guide in
open Tile.Construction.Passes.Delay.Station in
open Tile.Construction.Passes.Delay.Inventory in
open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard) in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool),
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (throughTerminal μ p s b) :=
  @Tile.Construction.Passes.Delay.StationRoute.throughTerminal_route_proof
end
