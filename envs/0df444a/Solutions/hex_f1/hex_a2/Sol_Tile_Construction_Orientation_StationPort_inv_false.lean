-- Prove2me | solution 1 for Tile.Construction.Orientation.StationPort.inv_false
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T17:32:07.597035+00:00
-- url     : https://prove2.me/submissions/cf7eceec-f09f-486c-ba05-7352fa879b88

import Definitions.hex_10.hex_0c.Def_Tile_Construction_Prefix_HeadReaderStation
import Theorems.hex_d0.hex_4e.Thm_Tile_Construction_Prefix_StationRoute_face_cases
import Theorems.hex_97.hex_3f.Thm_Tile_Construction_Prefix_GuideFork_station_postReader_routeOK

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.Transition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.State

theorem trigger_iff (s : State) (b : Bool) :
    isTrigger s b = true ↔
      ∃ p : Prefix bodyWords, s = .body p ∧ p.1 = [false, false] ∧ b = false := by
  cases s <;> simp [isTrigger]

end Tile.Construction.Prefix.Transition



end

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

-- source: Tile.Checker.FiniteSingletonRouteNodup
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : Nat} {Label : Type*} [DecidableEq Label]

/-- Every cell after the first avoids the initial occupied region. The first
cell is deliberately excluded because RouteOK specifies only outgoing edges. -/
theorem routeOK_tail_avoids (S : System d Label) (index : PortIndex d Label)
    (moves : List (PhysicalMove d Label)) (occupied : Finset (Position d))
    (h : RouteOK S index occupied moves) :
    ∀ m ∈ moves.tail, m.1 ∉ occupied := by
  induction moves generalizing occupied with
  | nil => simp
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons next tail =>
      obtain ⟨⟨e,hl⟩,hr⟩ := h
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hl.2.1
      · exact fun ho => ih (insert first.1 occupied) hr m hm (Finset.mem_insert_of_mem ho)

/-- RouteOK implies that no two listed positions coincide. This theorem uses
only local freshness and signed unit adjacency; stock and strength play no role. -/
theorem routeOK_positions_nodup (S : System d Label) (index : PortIndex d Label)
    (moves : List (PhysicalMove d Label)) (occupied : Finset (Position d))
    (h : RouteOK S index occupied moves) : (moves.map Prod.fst).Nodup := by
  induction moves generalizing occupied with
  | nil => simp
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons next tail =>
      obtain ⟨⟨e,hl⟩,hr⟩ := h
      apply List.nodup_cons.mpr
      refine ⟨?_, ih (insert first.1 occupied) hr⟩
      intro hm
      obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
      rcases List.mem_cons.mp hm with rfl | hm
      · have hh : e.step + first.1 = first.1 := hl.1.trans he
        exact e.step_ne_zero (add_right_cancel (show e.step + first.1 = 0 + first.1 by
          simpa using hh))
      · have hf := routeOK_tail_avoids S index (next :: tail)
          (insert first.1 occupied) hr m hm
        exact hf (by rw [he]; exact Finset.mem_insert_self _ _)

end Tile.Checker.FiniteSingletonTrace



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

-- source: Tile.Construction.Prefix.ResetReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ResetReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label GuidePort)

open Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.WorkingReset (resetEntry headTile)

open Tile.Construction.Prefix.Return (ym)

/-- Each constructor is a real rawStorePiece role, before any shift. -/
theorem rawStoreRole_mem (r : StorePathRole) :
    rawStoreRoleCell r ∈ Tile.Construction.Prefix.Store.rawStorePiece true r.1.1 r.1.2 := by
  obtain ⟨sb,a⟩ := r
  cases a with
  | inl a =>
      cases a <;> simp [Tile.Construction.Prefix.Store.rawStorePiece, rawStoreRoleCell,
          storeInitialCell]
  | inr a =>
      cases a with
      | inl i =>
          unfold Tile.Construction.Prefix.Store.rawStorePiece
          apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨i, by simp, rfl⟩
      | inr a =>
          unfold Tile.Construction.Prefix.Store.rawStorePiece
          apply List.mem_append_right
          exact List.getElem_mem (storeTerminalIndex a).isLt

/-- Source membership preserves the store bridge insertion predicate. -/
theorem shiftedStoreRole_mem (r : ShiftedStoreRole) :
    shiftedStoreRoleCell r ∈ Tile.Construction.Prefix.StationShift.shiftedStorePiece true
      (storeRoleInput r).1 (storeRoleInput r).2 := by
  cases r with
  | inl r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r, rawStoreRole_mem r, ?_⟩
      cases hc : rawStoreRoleCell r with
      | mk q t =>
          dsimp only
          split_ifs <;> simp [shiftedStoreRoleCell, storeRoleInput, hc]
  | inr r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r.val, rawStoreRole_mem r.val, ?_⟩
      simp only [storeRoleInput, r.property, if_true, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl rfl

end Tile.Construction.Prefix.ResetReceivers



end

-- source: Tile.Construction.Prefix.OddCoverage
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.Spelling

/-- Every raw odd store source occurrence has a semantic role with the same
state/input and the same position and physical tile. -/
theorem rawStore_source_role (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Tile.Construction.Prefix.Store.rawStorePiece true s b) :
    ∃ a : StoreAtom (s,b), rawStoreRoleCell ⟨(s,b),a⟩ = (q,t) := by
  unfold Tile.Construction.Prefix.Store.rawStorePiece at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((h | h) | (h | h))
      · exact ⟨.inl .start, h.symm⟩
      · exact ⟨.inl .second, h.symm⟩
      · exact ⟨.inl .bridgeStart, h.symm⟩
      · exact ⟨.inl .northCorner, h.symm⟩
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact ⟨.inr (.inl i),he⟩
  · simp only [if_true, Tile.Construction.Prefix.Store.oddTerminal,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · exact ⟨.inr (.inr .topDrop),h.symm⟩
    · exact ⟨.inr (.inr .lowerTurn),h.symm⟩
    · exact ⟨.inr (.inr .eastZero),h.symm⟩
    · exact ⟨.inr (.inr .eastOne),h.symm⟩
    · exact ⟨.inr (.inr .eastDrop),h.symm⟩
    · exact ⟨.inr (.inr .returnPort),h.symm⟩

end Tile.Construction.Prefix.OddCoverage



end

-- source: Tile.Construction.Prefix.StationRouteReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRouteReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem wrap_noLN (s : State) (t : PhysicalTile 3 Label)
    (h : NoLN t) : NoLN (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, lnKey] using h e
  · exact h e

theorem rawStore_noLN (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoLN (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro e
  cases a with
  | inl a =>
    cases a <;>
      simp only [rawStoreRoleCell, storeInitialCell, startTile, startSecondTile,
        bridgeStartTile, northCornerTile, Bool.true_eq, ↓reduceIte, tile2] <;>
      split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i =>
      simp only [rawStoreRoleCell, northRunTile, tile2]
      split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, List.getElem_cons_zero, List.getElem_cons_succ, tile2] <;>
        dsimp <;>
        simp only [tile2] <;>
        split_ifs <;> rfl

theorem shiftedStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (shiftedStoreTile true s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

theorem nativeStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeStoreTile true s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedStore_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoLN (nativeStoreTile true s b q t) := by
  apply nativeStoreTile_noLN
  obtain ⟨⟨q₀,t₀⟩,hm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q₀ t₀ hm
  have ht : NoLN t₀ := by
    have hh := rawStore_noLN s b a
    rw [ha] at hh
    exact hh
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [storeBridge, tile2]
      split_ifs <;> rfl
    · rcases h with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noLN s b q₀ t₀ ht
  · rcases h with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noLN s b q₀ t₀ ht

theorem returnTile_noLN (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoLN (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedReturn_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoLN (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noLN
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noLN s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noLN s b i

theorem nativeLoTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedLo_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoLN (nativeLoTile true s b q t) := by
  apply nativeLoTile_noLN
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noLN (s : State) (b : Bool) (i : Fin 30) :
    NoLN (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noLN (s : State) (i : Fin 90) :
    NoLN (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noLN (i : Fin 534) :
    NoLN (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noLN (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoLN (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noLN (s : State) (b : Bool) :
    NoLN (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoLN t := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedStore_source_noLN s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noLN s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noLN s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noLN s b q0 t0 hm

/-- Every actual station source tile is a reader role or avoids the LN
namespace on all faces. Used by targeted physical spelling transport. -/
theorem station_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoLN t := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_reader_or_noLN s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noLN (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noLN i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noLN s b _ i
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    exact fork_noLN s b

theorem lnPort_key (s : State) : lnKey (lnPort s) = some (true,s,0) := by
  unfold lnPort
  split_ifs <;> rfl

/-- The source reader xm face carries only the LN0 or LN1 reader keys. -/
theorem reader_xm_key (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xm).bind lnKey =
      match r with
      | .ln => some (true,s,0)
      | .pb => some (true,s,1)
      | _ => none := by
  cases r <;> cases b <;> by_cases ht : hasTail s = true <;>
    simp [readerTile, rawTile, ht, lnKey, xm, xp, ym, yp, zm, zp]

theorem reader_ln_unique (s s' : State) (b b' : Bool) (r : Role)
    (h : readerTile true s' b' r xm = some (lnPort s)) :
    readerTile true s' b' r = readerTile true s b .ln := by
  have hk := congrArg (fun p : Option Label => p.bind lnKey) h
  rw [reader_xm_key] at hk
  simp only [Option.bind_some, lnPort_key] at hk
  cases r <;> simp only [Option.some.injEq, Prod.mk.injEq, true_and,
    reduceCtorEq] at hk
  all_goals first
    | contradiction
    | (obtain ⟨rfl,hi⟩ := hk; rfl)
    | (obtain ⟨hs,hi⟩ := hk; contradiction)

/-- Every source station tile receiving the LU port on xm is the LN tile.
Non-reader source components are eliminated by a namespace projection;
reader roles are classified structurally, preserving physical aliases. -/
theorem station_ln_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm = some (lnPort s)) : t = readerTile true s b .ln := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noLN s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_ln_unique s s' b b' r hf
  · have hh := hn xm
    rw [hf] at hh
    simp [lnPort_key] at hh

/-- Exact first-edge receiving fibre in the entire canonical typed odd
station family. There is no cross-family containment premise. -/
theorem station_ln_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm (some (lnPort s)) =
      {readerTile true s b .ln} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_ln_receiver_unique s b t ht hf
  · intro he
    subst t
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .ln,?_⟩
      simp [stationPiece, nativePiece, readerPiece]
    · unfold readerTile rawTile lnPort
      split_ifs <;> simp_all [xm, xp, zm]

theorem pbPort_key (s : State) : lnKey (pbPort s) = some (true,s,1) := by
  unfold pbPort
  split_ifs <;> rfl

theorem reader_pb_unique (s s' : State) (b b' : Bool) (r : Role)
    (h : readerTile true s' b' r xm = some (pbPort s)) :
    readerTile true s' b' r = readerTile true s b .pb := by
  have hk := congrArg (fun p : Option Label => p.bind lnKey) h
  rw [reader_xm_key] at hk
  simp only [Option.bind_some, pbPort_key] at hk
  cases r <;> simp only [Option.some.injEq, Prod.mk.injEq, true_and,
    reduceCtorEq] at hk
  all_goals first
    | contradiction
    | (obtain ⟨rfl,hi⟩ := hk; rfl)
    | (obtain ⟨hs,hi⟩ := hk; contradiction)

/-- The LN-to-PB receiver is unique throughout the original typed station
family, using the same source-component exclusion as the first reader edge. -/
theorem station_pb_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm = some (pbPort s)) : t = readerTile true s b .pb := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noLN s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_pb_unique s s' b b' r hf
  · have hh := hn xm
    rw [hf] at hh
    simp [pbPort_key] at hh

/-- Exact second-edge receiving fibre, scoped to the canonical typed odd
station stock rather than any extended runtime inventory. -/
theorem station_pb_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm (some (pbPort s)) =
      {readerTile true s b .pb} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_pb_receiver_unique s b t ht hf
  · intro he
    subst t
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .pb,?_⟩
      simp [stationPiece, nativePiece, readerPiece]
    · unfold readerTile rawTile pbPort
      split_ifs <;> simp_all [xm, xp, zm]

end Tile.Construction.Prefix.StationRouteReceivers



end

-- source: Tile.Construction.Prefix.ReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem wrap_noInput (s : State) (t : PhysicalTile 3 Label)
    (h : NoInput t) : NoInput (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, inputKey] using h e
  · exact h e

theorem rawStore_noInput (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoInput (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro e
  cases a with
  | inl a =>
    cases a <;>
      simp only [rawStoreRoleCell, storeInitialCell, startTile, startSecondTile,
        bridgeStartTile, northCornerTile, Bool.true_eq, ↓reduceIte, tile2] <;>
      split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i =>
      simp only [rawStoreRoleCell, northRunTile, tile2]
      split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, List.getElem_cons_zero, List.getElem_cons_succ, tile2] <;>
        dsimp <;>
        simp only [tile2] <;>
        split_ifs <;> rfl

theorem shiftedStoreTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (shiftedStoreTile true s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

theorem nativeStoreTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeStoreTile true s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

theorem shiftedStore_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoInput (nativeStoreTile true s b q t) := by
  apply nativeStoreTile_noInput
  obtain ⟨⟨q₀,t₀⟩,hm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q₀ t₀ hm
  have ht : NoInput t₀ := by
    have hh := rawStore_noInput s b a
    rw [ha] at hh
    exact hh
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [storeBridge, tile2]
      split_ifs <;> rfl
    · rcases h with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noInput s b q₀ t₀ ht
  · rcases h with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noInput s b q₀ t₀ ht

theorem returnTile_noInput (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoInput (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

theorem shiftedReturn_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoInput (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noInput
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noInput s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noInput s b i

theorem nativeLoTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

theorem shiftedLo_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoInput (nativeLoTile true s b q t) := by
  apply nativeLoTile_noInput
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noInput (s : State) (b : Bool) (i : Fin 30) :
    NoInput (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noInput (s : State) (i : Fin 90) :
    NoInput (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noInput (i : Fin 534) :
    NoInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noInput (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noInput (s : State) (b : Bool) :
    NoInput (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_reader_or_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoInput t := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedStore_source_noInput s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noInput s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noInput s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noInput s b q0 t0 hm

/-- Every actual station source tile is a reader role or avoids the BI/CP/BRANCH/Q/D
namespaces on all faces. Used by targeted physical spelling transport. -/
theorem station_reader_or_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoInput t := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_reader_or_noInput s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noInput (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noInput i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noInput s b _ i
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    exact fork_noInput s b

theorem inputLabel_key (s : State) (k : Input) :
    inputKey (inputLabel s k) = some (true,s,k) := by
  cases k <;> unfold inputLabel <;> split_ifs <;> rfl

/-- Tail wrapping preserves this namespace projection. -/
theorem reader_key_raw (s : State) (b : Bool) (r : Role) (e : Direction 3) :
    (readerTile true s b r e).bind inputKey = (rawTile true s b r e).bind inputKey := by
  simp only [readerTile,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  split_ifs
  · cases h : rawTile true s b r e <;> simp [h,inputKey]
  · rfl

theorem reader_bl_unique (s s' : State) (b' : Bool) (r : Role)
    (hf : readerTile true s' b' r zp = some (inputLabel s .bl)) :
    readerTile true s' b' r = receiver s .bl := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> simp [rawTile,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_en_unique (s s' : State) (b' : Bool) (r : Role)
    (hf : readerTile true s' b' r (xm) = some (inputLabel s (.en))) :
    readerTile true s' b' r = receiver s (.en) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b'  <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_branch_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (inputFace (.branch b)) = some (inputLabel s (.branch b))) :
    readerTile true s' b' r = receiver s (.branch b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_back_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (xp) = some (inputLabel s (.back b))) :
    readerTile true s' b' r = receiver s (.back b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_low_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (inputFace (.low b)) = some (inputLabel s (.low b))) :
    readerTile true s' b' r = receiver s (.low b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_receiver_unique (s s' : State) (b' : Bool) (k : Input) (r : Role)
    (hf : readerTile true s' b' r (inputFace k) = some (inputLabel s k)) :
    readerTile true s' b' r = receiver s k := by
  cases k with
  | bl => exact reader_bl_unique s s' b' r hf
  | en => exact reader_en_unique s s' b' r hf
  | branch b => exact reader_branch_unique s s' b' b r hf
  | back b => exact reader_back_unique s s' b' b r hf
  | low b => exact reader_low_unique s s' b' b r hf

/-- Every semantic reader input receives only its source reader role, over the
entire original odd station stock. Each namespace is classified separately. -/
theorem station_reader_receiver_unique (s : State) (k : Input)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (inputFace k) = some (inputLabel s k)) : t=receiver s k := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noInput s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_receiver_unique s s' b' k r hf
  · have hh := hn (inputFace k)
    rw [hf] at hh
    simp [inputLabel_key] at hh

theorem receiver_input (s : State) (k : Input) :
    receiver s k (inputFace k) = some (inputLabel s k) := by
  cases k with
  | bl | en =>
    by_cases hs : hasTail s=true <;>
      simp [receiver,readerTile,rawTile,inputRole,inputBit,inputFace,inputLabel,
        rawInput,hs,xm,xp,ym,yp,zm,zp]
  | branch b | back b | low b =>
    cases b <;> by_cases hs : hasTail s=true <;>
      simp [receiver,readerTile,rawTile,inputRole,inputBit,inputFace,inputLabel,
        rawInput,hs,xm,xp,ym,yp,zm,zp]

/-- Complete typed odd-source fibres for the remaining five reader inputs. -/
theorem station_reader_fibre (s : State) (k : Input) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (inputFace k) (some (inputLabel s k)) =
      {receiver s k} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_reader_receiver_unique s k t ht hf
  · rintro rfl
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,inputBit k,readerPos (inputBit k) (inputRole k),?_⟩
      cases k <;> simp [receiver,stationPiece,nativePiece,readerPiece,inputRole]
    · exact receiver_input s k

end Tile.Construction.Prefix.ReaderRoute



end

-- source: Tile.Construction.Prefix.ReaderSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.ReaderRoute

open Tile.Construction.Prefix.Transition (hasTail)

theorem output_face (s : State) (b : Bool) (k : Edge) :
    readerTile true s b (sourceRole k) (out b k) = some (port s b k) := by
  cases k <;> cases b <;> by_cases hs : Tile.Construction.Prefix.Transition.hasTail s=true <;>
    simp [readerTile,rawTile,sourceRole,out,port,lnPort,pbPort,inputLabel,
      rawInput,hs,xm,xp,ym,yp,zm,zp]

theorem receiving_fibre (s : State) (b : Bool) (k : Edge) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out b k).opposite (some (port s b k)) =
      {readerTile true s b (targetRole k)} := by
  cases k with
  | lu => exact station_ln_fibre s b
  | ln => exact station_pb_fibre s b
  | pb => exact station_reader_fibre s .bl
  | bl => exact station_reader_fibre s .en
  | en =>
    cases b with
    | false =>
      have hop : ym.opposite=yp := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.branch false)
    | true =>
      have hop : yp.opposite=ym := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.branch true)
  | branch => exact station_reader_fibre s (.back b)
  | back =>
    cases b with
    | false =>
      have hop : ym.opposite=yp := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.low false)
    | true =>
      have hop : yp.opposite=ym := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.low true)

theorem next_position (b : Bool) (k : Edge) :
    nbr (readerPos b (sourceRole k)) (out b k) = readerPos b (targetRole k) := by
  cases k <;> cases b <;> decide

theorem next_fresh (b final : Bool) (k : Edge) :
    readerPos b (targetRole k) ∉ occupied b final k := by
  cases k <;> cases b <;> cases final <;> decide

theorem other_faces (s : State) (b final : Bool) (k : Edge)
    (e : Direction 3) (hne : e ≠ out b k) :
    nbr (readerPos b (sourceRole k)) e ∈ occupied b final k ∨
      readerTile true s b (sourceRole k) e = none := by
  rcases e with ⟨axis,sign⟩
  cases k <;> cases b <;> cases final <;> fin_cases axis <;> cases sign
  all_goals first
    | exact False.elim (hne rfl)
    | exact Or.inl (by decide)
    | (right; simp [sourceRole,readerTile,rawTile,xm,xp,ym,yp,zm,zp])

/-- Every edge in the reader prefix satisfies LocalStepOK, including the
read-guard-blocked alternate EN branch, in the entire typed odd station stock. -/
theorem reader_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (k : Edge)
    (hstrength : 0 < S.glue.strength (port s b k)) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied b final k)
      ⟨(readerPos b (sourceRole k),readerTile true s b (sourceRole k)),out b k,
        (readerPos b (targetRole k),readerTile true s b (targetRole k))⟩ := by
  refine ⟨next_position b k,next_fresh b final k,?_,?_⟩
  · change indexedIncoming S _ (readerTile true s b (sourceRole k)) (out b k) = _
    simp only [indexedIncoming,output_face,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup ((out b k).opposite,some (port s b k)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out b k).opposite
            (some (port s b k)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hi,receiving_fibre]
  · intro e he
    rcases other_faces s b final k e he with ho | hb
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (readerTile true s b (sourceRole k)) e = ∅
      rw [indexedIncoming,hb]

/-- RouteOK for the first eight actual station moves, for both exit guards.
The continuation from branchLow into the store remains the next clause. -/
theorem reader_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ k,0 < S.glue.strength (port s b k)) :
    RouteOK S (canonicalIndex S.tileSet) (initialOccupied b final) (readerPiece true s b) := by
  refine ⟨⟨_,reader_localStep S hstock s b final .lu (hstrength .lu)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .ln (hstrength .ln)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .pb (hstrength .pb)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .bl (hstrength .bl)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .en (hstrength .en)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .branch (hstrength .branch)⟩,?_⟩
  exact ⟨⟨_,reader_localStep S hstock s b final .back (hstrength .back)⟩,True.intro⟩

end Tile.Construction.Prefix.ReaderSchedule



end

-- source: Tile.Construction.Prefix.StoreRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem wrap_noStoreInput (s : State) (t : PhysicalTile 3 Label)
    (h : NoStoreInput t) : NoStoreInput (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, storeKey] using h e
  · exact h e

theorem returnTile_noStoreInput (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoStoreInput (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput s t h e

theorem shiftedReturn_source_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noStoreInput
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noStoreInput s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noStoreInput s b i

theorem nativeLoTile_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput s t h e

theorem shiftedLo_source_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoStoreInput (nativeLoTile true s b q t) := by
  apply nativeLoTile_noStoreInput
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noStoreInput (s : State) (b : Bool) (i : Fin 30) :
    NoStoreInput (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noStoreInput (s : State) (i : Fin 90) :
    NoStoreInput (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noStoreInput (i : Fin 534) :
    NoStoreInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noStoreInput (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoStoreInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noStoreInput (s : State) (b : Bool) :
    NoStoreInput (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_source_cases (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_map.mp h))
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noStoreInput s b i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noStoreInput s b q0 t0 hm
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noStoreInput s b q0 t0 hm

theorem station_source_cases (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases s b q t h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noStoreInput (step s b).2 i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noStoreInput i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noStoreInput s b _ i
  · right; right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noStoreInput s b

theorem startPort_key (s : State) (b : Bool) :
    storeKey (startPort s b)=some (true,s,b,.start) := by
  unfold startPort
  split_ifs <;> rfl

theorem reader_xp_noStoreInput (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xp).bind storeKey=none := by
  cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,storeKey,hs,xm,xp,ym,yp,zm,zp]

theorem wrap_key (s : State) (t : PhysicalTile 3 Label) (e : Direction 3) :
    (wrapNative s t e).bind storeKey=(t e).bind storeKey := by
  unfold wrapNative
  split_ifs
  · cases h : t e <;> simp [h,storeKey]
  · rfl

theorem native_xp_key (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (v : Parity × State × Bool × StoreTag)
    (h : (nativeStoreTile true s b q t xp).bind storeKey=some v) :
    (t xp).bind storeKey=some v := by
  unfold nativeStoreTile at h
  split_ifs at h
  · simp at h
  · simp [storeKey] at h
  · simpa only [wrap_key] using h

theorem shifted_xp (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) : shiftedStoreTile true s b q t xp=t xp := by
  simp [shiftedStoreTile,xp,yp,ym]

theorem raw_sa_role (s s' : State) (b b' : Bool) (a : StoreAtom (s',b'))
    (h : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) xp).bind storeKey=some (true,s,b,.start)) :
    s'=s ∧ b'=b ∧ a=Sum.inl StoreInitialRole.start := by
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,storeKey,xp,xm,ym,yp,zm,zp] at h
    exact ⟨h.1,h.2,rfl⟩
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,storeKey,xp,ym,yp] at h
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,storeKey,xp,xm,ym,yp,zm,zp] at h

theorem normal_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t xp).bind storeKey=some (true,s,b,.start)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (startCell s b).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
  have hh : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) xp).bind storeKey=some (true,s,b,.start) := by
    rw [ha]
    exact hk
  obtain ⟨hs,hb,hrole⟩ := raw_sa_role s s' b b' a hh
  subst s'; subst b'; subst a
  change (pos 0 (sourceStartY b) 0,startTile true s b)=(q,t) at ha
  cases ha
  rfl

theorem store_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t xp=some (startPort s b)) : t=(startCell s b).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,startPort_key] at hk
  have hk1 := native_xp_key s' b' q1 t1 (true,s,b,.start) hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,xp,ym,yp] at hk1
    · cases hmap
      rw [shifted_xp] at hk1
      exact normal_start_unique s s' b b' q0 t0 hraw hk1
  · cases hmap
    rw [shifted_xp] at hk1
    exact normal_start_unique s s' b b' q0 t0 hraw hk1

/-- The full odd station stock has only the actual patched store-start tile
receiving SA on xp. Reader SA outputs are on xm and cannot be receivers. -/
theorem station_start_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xp=some (startPort s b)) : t=(startCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have h := reader_xp_noStoreInput s' b' r
    rw [hf] at h
    simp [startPort_key] at h
  · exact store_start_unique s s' b b' q t hs hf
  · have h := hn xp
    rw [hf] at h
    simp [startPort_key] at h

theorem startCell_faces (s : State) (b : Bool) :
    (startCell s b).2=wrapNative s (startTile true s b) := by
  have hs : ∀ z : Int,pos 0 (sourceStartY b) 0 ≠ pos (storeX true) z 2 := by
    intro z he
    have hx := congrArg (fun q : Position 3 => q 0) he
    simp [pos,storeX] at hx
  have hn : northShift (sourceStoreY (step s b).1) (pos 0 (sourceStartY b) 0) ≠
      storeSite s b := by
    intro he
    have hx := congrArg (fun q : Position 3 => q 0) he
    simp [northShift,storeSite,pos] at hx
  ext e
  simp [startCell,nativeStoreTile,shiftedStoreTile,hs,hn]

theorem startCell_input (s : State) (b : Bool) :
    (startCell s b).2 xp=some (startPort s b) := by
  rw [startCell_faces]
  unfold wrapNative startPort
  split_ifs <;> simp [startTile,tile2,xp,xm]

theorem startCell_mem (s : State) (b : Bool) :
    (startCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(startCell s b).1,?_⟩
  have hrole := shiftedStoreRole_mem (Sum.inl (⟨(s,b),Sum.inl StoreInitialRole.start⟩ :
      StorePathRole))
  have hmap : ((startCell s b).1,(startCell s b).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

/-- Exact source fibre at the reader/store seam, including every station
summand and the final shifted/native store patches. -/
theorem station_start_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xp (some (startPort s b)) =
      {(startCell s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_start_receiver_unique s b t ht hf
  · rintro rfl
    exact ⟨startCell_mem s b,startCell_input s b⟩

/-- The dependent run length ends exactly one cell below the source crossing. -/
theorem northRun_height (b w : Bool) :
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w := by
  cases b <;> cases w <;> decide

end Tile.Construction.Prefix.StoreRoute



end

-- source: Tile.Construction.Prefix.StoreSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.ResetReceivers

theorem start_position (s : State) (b : Bool) :
    (startCell s b).1 = pos 0 (sourceStartY b) 0 := by
  cases b with
  | false => cases hw : (step s false).1 <;>
      simp [startCell,northShift,sourceStartY,sourceStoreY,hw,pos]
  | true => cases hw : (step s true).1 <;>
      simp [startCell,northShift,sourceStartY,sourceStoreY,hw,pos]

theorem low_output (s : State) (b : Bool) :
    readerTile true s b .branchLow xm = some (startPort s b) := by
  cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,startPort,hs,xm,xp,ym,yp,zm,zp]

/-- First store edge in the complete typed odd source inventory. The parent
branchBack cell is occupied; no other face of branchLow is live. -/
theorem store_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : 0<S.glue.strength (startPort s b)) :
    LocalStepOK S (canonicalIndex S.tileSet) (entryOccupied b final)
      ⟨(readerPos b .branchLow,readerTile true s b .branchLow),xm,startCell s b⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (readerPos b .branchLow) xm=(startCell s b).1
    rw [start_position]
    cases b <;> decide
  · change (startCell s b).1 ∉ entryOccupied b final
    rw [start_position]
    cases b <;> cases final <;> decide
  · change indexedIncoming S _ (readerTile true s b .branchLow) xm = _
    simp only [indexedIncoming,low_output,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup (xp,some (startPort s b)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre xp (some (startPort s b)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    change (canonicalIndex S.tileSet).lookup (xp,some (startPort s b)) = _
    rw [hi,station_start_fibre]
  · intro e he
    by_cases hp : e=(if b then ym else yp)
    · left
      subst e
      have hn : nbr (readerPos b .branchLow) (if b then ym else yp)=readerPos b .branchBack := by
        cases b <;> decide
      change nbr (readerPos b .branchLow) (if b then ym else yp) ∈ entryOccupied b final
      rw [hn]
      exact Finset.mem_insert_self _ _
    · right
      have hb : readerTile true s b .branchLow e=none := by
        simp [readerTile,rawTile,he,hp]
      change indexedIncoming S _ (readerTile true s b .branchLow) e=∅
      rw [indexedIncoming,hb]

/-- Source order of the entire native odd store summand. The crossing inserts
bridge before topDrop, while every dependent north-run index occurs once. -/
theorem store_source_schedule (s : State) (b : Bool) :
    (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) =
      initialRoles.map (initialCell s b) ++
      (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
      [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
  let rawRun := fun (i : Fin (northRunCount b (step s b).1)) =>
    rawStoreRoleCell ⟨(s,b),Sum.inr (Sum.inl i)⟩
  let trans := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    let y := sourceStoreY (step s b).1
    let shifted := (northShift y qt.1,shiftedStoreTile true s b qt.1 qt.2)
    if qt.1=pos (storeX true) y 2 then [storeBridge true s b,shifted] else [shifted]
  let native := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    (qt.1,nativeStoreTile true s b qt.1 qt.2)
  have hraw : rawStorePiece true s b = initialRoles.map (storeInitialCell (s,b)) ++
      (List.finRange (northRunCount b (step s b).1)).map rawRun ++
      terminalRoles.map (storeTerminalCell (s,b)) := by
    simp [rawStorePiece,initialRoles,terminalRoles,storeInitialCell,storeTerminalCell,
      storeTerminalIndex,oddTerminal,rawRun,rawStoreRoleCell,storeX,List.append_assoc]
  have hn (k : StoreInitialRole) : (storeInitialCell (s,b) k).1 ≠
      pos (storeX true) (sourceStoreY (step s b).1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    have hqy : (storeInitialCell (s,b) k).1 1=sourceStartY b := by cases k <;> rfl
    change (storeInitialCell (s,b) k).1 1=sourceStoreY (step s b).1 at hy
    rw [hqy] at hy
    have hlt : ∀ x w : Bool,sourceStartY x<sourceStoreY w := by decide
    exact (ne_of_lt (hlt b (step s b).1)) hy
  have hinit : ((initialRoles.map (storeInitialCell (s,b))).flatMap trans).map native =
      initialRoles.map (initialCell s b) := by
    simp [initialRoles,trans,native,hn .start,hn .second,hn .bridgeStart,hn .northCorner,
        initialCell]
  have hrunCell (i : Fin (northRunCount b (step s b).1)) :
      (trans (rawRun i)).map native=[northCell s b i] := by
    have hn : (rawRun i).1 ≠ pos (storeX true) (sourceStoreY (step s b).1) 2 := by
      intro he
      have hy := congrArg (fun p : Position 3 => p 1) he
      change sourceStartY b+1+(i.val : Int)=sourceStoreY (step s b).1 at hy
      have hh := northRun_height b (step s b).1
      have hi := i.isLt
      omega
    simp [trans,hn,native,northCell,rawRun]
  have hrun : (((List.finRange (northRunCount b (step s b).1)).map rawRun).flatMap trans).map
      native =
      (List.finRange (northRunCount b (step s b).1)).map (northCell s b) := by
    simp only [List.flatMap_map,List.map_flatMap,hrunCell]
    generalize List.finRange (northRunCount b (step s b).1)=xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa using congrArg (List.cons (northCell s b i)) ih
  have hterminal : ((terminalRoles.map (storeTerminalCell (s,b))).flatMap trans).map native =
      [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
    simp [terminalRoles,trans,native,storeTerminalCell,storeTerminalIndex,oddTerminal,
      terminalCell,bridgeCell,storeX,pos]
  change ((rawStorePiece true s b).flatMap trans).map native = _
  rw [hraw,List.flatMap_append,List.flatMap_append,List.map_append,List.map_append]
  rw [hinit,hrun,hterminal]
  simp [List.append_assoc]

end Tile.Construction.Prefix.StoreSchedule



end

-- source: Tile.Construction.Prefix.StoreComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

/-- Join two checked routes at their common endpoint, inserting only the
strict prefix of the first route into the second route's occupied set. -/
theorem route_join (S : System 3 Label) (index : PortIndex 3 Label)
    (xs ys : List (Position 3 × PhysicalTile 3 Label))
    (middle : Position 3 × PhysicalTile 3 Label) (occupied : Finset (Position 3))
    (hfirst : RouteOK S index occupied (xs ++ [middle]))
    (hsecond : RouteOK S index
      (xs.foldl (fun o m => insert m.1 o) occupied) (middle :: ys)) :
    RouteOK S index occupied (xs ++ middle :: ys) := by
  induction xs generalizing occupied with
  | nil => exact hsecond
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨hfirst.1,hsecond⟩
    | cons b xs => exact ⟨hfirst.1,ih _ hfirst.2 hsecond⟩

end Tile.Construction.Prefix.StoreComposition



end

-- source: Tile.Construction.Prefix.DoubleComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreComposition Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.DoubleSchedule

theorem storePrefix_endpoint (s : State) (b : Bool) :
    storePrefix s b ++ [terminalCell s b .returnPort] =
      initialRoles.map (initialCell s b) ++
        (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
        [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
  simp [storePrefix,terminalRoles,List.append_assoc]

end Tile.Construction.Prefix.DoubleComposition



end

-- source: Tile.Construction.Prefix.ReturnPath
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnPath

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers

/-- The semantic role list reproduces the source order and final patches. -/
theorem nativeSource_roles (s : State) (b : Bool) :
    nativeSource s b=(roles s b).map roleCell := by
  simp only [nativeSource,shiftedReturnPiece,roles,List.map_flatMap]
  congr 1
  funext i
  by_cases hc : crossesDown true (step s b).1 i=true
  · simp only [hc,if_true,dif_pos,List.map_cons,List.map_nil]
    rfl
  · simp only [hc,Bool.false_eq_true,if_false,dif_neg,List.map_cons,List.map_nil]
    rfl

/-- Source identity includes the final LO patch; it adds no continuation beyond LO. -/
theorem nativeSchedule_roles (s : State) (b : Bool) :
    nativeSchedule s b=(roles s b).map roleCell ++ [loCell s b] := by
  rw [nativeSchedule,nativeSource_roles]
  rfl

end Tile.Construction.Prefix.ReturnPath



end

-- source: Tile.Construction.Prefix.ReturnFaces
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.ReturnPath

/-- A source downward crossing emits south; consumed by the bridge receiver fibre. -/
theorem crossing_out (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesDown true w i=true →
      toward (returnPoint true w i) (successor true w i)=ym := by
  cases w <;> decide

end Tile.Construction.Prefix.ReturnFaces



end

-- source: Tile.Construction.Prefix.ReturnOrder
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnOrder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ResetReceivers

/-- Pure source-order identity; payloads remain abstract, so no states or
physical tiles are enumerated to establish the flatMap order. -/
theorem flatMap_order {α : Type} (w : Bool) (path : Fin (returnPoints true w).length → α)
    (bridge lo : α) :
    ((List.finRange (returnPoints true w).length).flatMap fun i =>
      if crossesDown true w i then [path i,bridge] else [path i]) ++ [lo]=
    List.ofFn (ordered w path bridge lo) := by
  cases w <;> rfl

/-- The explicit source-indexed schedule is exactly the original two patched
source lists, including the one inserted bridge and retained LO endpoint. -/
theorem nativeSchedule_order (s : State) (b : Bool) :
    nativeSchedule s b=List.ofFn (move s b) := by
  rw [nativeSchedule_roles]
  have hm : (roles s b).map roleCell=
      (List.finRange (returnPoints true (step s b).1).length).flatMap (fun i =>
        if crossesDown true (step s b).1 i then [pathCell s b i,bridgeCell s b]
        else [pathCell s b i]) := by
    simp only [roles,List.map_flatMap]
    congr 1
    funext i
    split_ifs <;> rfl
  rw [hm]
  exact flatMap_order (step s b).1 (pathCell s b) (bridgeCell s b) (loCell s b)

end Tile.Construction.Prefix.ReturnOrder



end

-- source: Tile.Construction.Prefix.StationSupport
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationSupport

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Guide

theorem twoFace_mono {t t' : PhysicalTile 3 Label} (h : ∀ e, t' e ≠ none → t e ≠ none)
    (ht : TwoFace t) : TwoFace t' := by
  obtain ⟨A, B, hAB⟩ := ht
  exact ⟨A, B, fun e he => hAB e (h e he)⟩

/-- Replacing one present face `R` by a face `P` keeps at most two faces. -/
theorem twoFace_replace {t t' : PhysicalTile 3 Label} {R P : Direction 3}
    (ht : TwoFace t) (hR : t R ≠ none)
    (h : ∀ e, t' e ≠ none → e = P ∨ (e ≠ R ∧ t e ≠ none)) : TwoFace t' := by
  obtain ⟨A, B, hAB⟩ := ht
  rcases hAB R hR with hRA | hRB
  · refine ⟨P, B, fun e he => ?_⟩
    rcases h e he with hp | ⟨hne, hte⟩
    · exact Or.inl hp
    · rcases hAB e hte with h1 | h1
      · exact absurd (h1.trans hRA.symm) hne
      · exact Or.inr h1
  · refine ⟨A, P, fun e he => ?_⟩
    rcases h e he with hp | ⟨hne, hte⟩
    · exact Or.inr hp
    · rcases hAB e hte with h1 | h1
      · exact Or.inl h1
      · exact absurd (h1.trans hRB.symm) hne

theorem twoFace_ite (A B : Direction 3) (g₁ g₂ : Label) (t : PhysicalTile 3 Label)
    (ht : ∀ e, t e = if e = A then some g₁ else if e = B then some g₂ else none) :
    TwoFace t := by
  refine ⟨A, B, fun e he => ?_⟩
  rw [ht e] at he
  split_ifs at he with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl he

theorem twoFace_tile2 (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label) :
    TwoFace (tile2 d₁ g₁ d₂ g₂) :=
  twoFace_ite d₁ d₂ g₁ g₂ _ (fun _ => rfl)

theorem wrapNative_ne_none (s : State) (t : PhysicalTile 3 Label) (e : Direction 3) :
    wrapNative s t e ≠ none ↔ t e ≠ none := by
  by_cases h : hasTail s = true
  · simp [wrapNative, h]
  · simp [wrapNative, h]

theorem twoFace_wrap (s : State) {t : PhysicalTile 3 Label} (ht : TwoFace t) :
    TwoFace (wrapNative s t) :=
  twoFace_mono (fun e he => (wrapNative_ne_none s t e).mp he) ht

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pos] using congrFun h 0
  · simpa [pos] using congrFun h 1
  · simpa [pos] using congrFun h 2

theorem storeY_bounds (w : Bool) : 16 ≤ sourceStoreY w ∧ sourceStoreY w ≤ 18 := by
  cases w <;> simp [sourceStoreY]

theorem startY_bounds (b : Bool) : -1 ≤ sourceStartY b ∧ sourceStartY b ≤ 3 := by
  cases b <;> simp [sourceStartY]

theorem reader_raw (s : State) (b : Bool) (r : Role) (e : Direction 3)
    (h : readerTile true s b r e ≠ none) : rawTile true s b r e ≠ none := by
  intro hr
  apply h
  unfold readerTile
  simp [hr]

theorem reader_twoFace (s : State) (b : Bool) (r : Role) (hr : r ≠ .en) :
    TwoFace (readerTile true s b r) := by
  refine ⟨readerA b r, readerB b r, fun e he => ?_⟩
  have hraw := reader_raw s b r e he
  by_contra hc
  push Not at hc
  apply hraw
  cases r <;> simp_all [rawTile, readerA, readerB]

theorem storeFacts_tile2 (s : State) (b : Bool) (x y z : ℤ) (d₁ : Direction 3) (g₁ : Label)
    (d₂ : Direction 3) (g₂ : Label)
    (h1 : pos x y z = pos (storeX true) (sourceStoreY (step s b).1 - 1) 2 → yp = d₁ ∨ yp = d₂)
    (h2 : pos x y z = pos (storeX true) (sourceStoreY (step s b).1) 2 → ym = d₁ ∨ ym = d₂)
    (h3 : pos x y z = pos 2 (sourceStoreY (step s b).1) 0 → xp = d₁ ∨ xp = d₂) :
    StoreFacts s b (pos x y z, tile2 d₁ g₁ d₂ g₂) := by
  have hface : ∀ e, (e = d₁ ∨ e = d₂) → tile2 d₁ g₁ d₂ g₂ e ≠ none := by
    rintro e (rfl | rfl)
    · simp [tile2]
    · unfold tile2; split_ifs <;> simp_all
  exact ⟨twoFace_tile2 _ _ _ _, fun hq => hface _ (h1 hq), fun hq => hface _ (h2 hq),
    fun hq => hface _ (h3 hq)⟩

theorem rawStore_facts (s : State) (b : Bool) :
    ∀ m ∈ rawStorePiece true s b, StoreFacts s b m := by
  have hy := storeY_bounds (step s b).1
  have hs := startY_bounds b
  have hx : storeX true = -1 := rfl
  simp only [rawStorePiece, if_true, oddTerminal, startTile, startSecondTile,
    bridgeStartTile, northCornerTile, northRunTile, List.forall_mem_append,
    List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, List.forall_mem_singleton,
    List.not_mem_nil, forall_const, IsEmpty.forall_iff, implies_true, and_true]
  constructorm* _ ∧ _
  all_goals (try intro i)
  all_goals (try intro _)
  all_goals
    apply storeFacts_tile2 <;> intro hq <;> have hp := pos_inj hq <;>
    (try rw [hx] at hp) <;>
    first
    | (exfalso; omega)
    | (left; decide)
    | (right; decide)

/-- The translated position of a store or return role equal to a cell at
height `y + 1`, z = 0, came from height `y`. -/
theorem northShift_eq (y : ℤ) (q : Position 3) (a z : ℤ)
    (h : northShift y q = pos a (y + 1) z) : q = pos a y z := by
  unfold northShift at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [pos] at h0 h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
  funext i
  fin_cases i
  · simpa [pos] using h0
  · simp only [pos]
    split_ifs at h1 with hle
    · simp; omega
    · simp; omega
  · simpa [pos] using h2

theorem shiftedStore_facts (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedStorePiece true s b) :
    TwoFace t ∧ (q = storeSite s b → t xp ≠ none) := by
  unfold shiftedStorePiece at h
  obtain ⟨⟨q0, t0⟩, hr, hm⟩ := List.mem_flatMap.mp h
  have hf := rawStore_facts s b (q0, t0) hr
  have hy := storeY_bounds (step s b).1
  have htrans : TwoFace (shiftedStoreTile true s b q0 t0) ∧
      (northShift (sourceStoreY (step s b).1) q0 = storeSite s b →
        shiftedStoreTile true s b q0 t0 xp ≠ none) := by
    refine ⟨twoFace_mono (fun e he => ?_) hf.1, fun hq => ?_⟩
    · unfold shiftedStoreTile at he
      try dsimp only at he
      split_ifs at he with h1 h2
      · rw [h1.2]; exact hf.below h1.1
      · rw [h2.2]; exact hf.at_ h2.1
      · exact he
    · have hq0 := northShift_eq _ q0 2 0 hq
      have hxp := hf.site hq0
      have hne1 : ¬(q0 = pos (storeX true) (sourceStoreY (step s b).1 - 1) 2 ∧ xp = yp) :=
        fun h => absurd h.2 (by decide)
      have hne2 : ¬(q0 = pos (storeX true) (sourceStoreY (step s b).1) 2 ∧ xp = ym) :=
        fun h => absurd h.2 (by decide)
      simpa [shiftedStoreTile, hne1, hne2] using hxp
  try dsimp only at hm
  split_ifs at hm with hq0
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · simp only [storeBridge, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨twoFace_tile2 _ _ _ _, fun hq => ?_⟩
      exfalso
      have := pos_inj hq
      omega
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact htrans
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact htrans

theorem nativeStore_twoFace (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedStorePiece true s b) :
    TwoFace (nativeStoreTile true s b q t) := by
  have hf := shiftedStore_facts s b q t h
  by_cases hc : hasTail s = true ∧ q = storeSite s b
  · refine twoFace_replace (P := zm) (twoFace_wrap s hf.1)
      ((wrapNative_ne_none s t xp).mpr (hf.2 hc.2)) (fun e he => ?_)
    by_cases hx : e = xp
    · exfalso; apply he; simp [nativeStoreTile, hc.1, hc.2, hx]
    · by_cases hz : e = zm
      · exact Or.inl hz
      · right
        refine ⟨hx, ?_⟩
        simpa [nativeStoreTile, hc.1, hc.2, hx, hz] using he
  · refine twoFace_mono (fun e he => ?_) (twoFace_wrap s hf.1)
    have hc' : ¬(hasTail s = true ∧ q = storeSite s b) := hc
    unfold nativeStoreTile at he
    by_cases ht : hasTail s = true
    · have hq : q ≠ storeSite s b := fun hq => hc' ⟨ht, hq⟩
      simpa [ht, hq] using he
    · simpa [ht] using he

theorem double_twoFace (s : State) (b : Bool) (i : Fin 30) :
    TwoFace (doubleTile true s b i) :=
  twoFace_ite _ _ _ _ _ (fun _ => rfl)

theorem marker_twoFace (next : State) (i : Fin 90) : TwoFace (markerTile true next i) :=
  twoFace_ite _ _ _ _ _ (fun _ => rfl)

theorem backwrite_twoFace (i : Fin 534) : TwoFace (Tile.Construction.Prefix.Backwrite.backwriteTile
    i) :=
  twoFace_ite _ _ _ _ _ (fun _ => rfl)

theorem return_twoFace (s : State) (b : Bool) (i : Fin (returnPoints true (step s b).1).length) :
    TwoFace (returnTile true s b i) :=
  twoFace_ite _ _ _ _ _ (fun _ => rfl)

theorem crossing_in' (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesIn true w i = true →
      toward (returnPoint true w i) (predecessor true w i) = yp := by
  cases w <;> decide

theorem return_site_input (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    Tile.Construction.Prefix.ReturnPath.pathPos w i = pos 3 (sourceStoreY w + 1) 0 →
      toward (returnPoint true w i) (predecessor true w i) = xm := by
  cases w <;> decide

theorem return_face_succ (s : State) (b : Bool) (i : Fin (returnPoints true (step s b).1).length) :
    returnTile true s b i
      (toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)) ≠ none := by
  unfold returnTile
  try dsimp only
  split_ifs <;> simp_all

theorem return_face_pred (s : State) (b : Bool) (i : Fin (returnPoints true (step s b).1).length) :
    returnTile true s b i
      (toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i)) ≠ none := by
  unfold returnTile
  try dsimp only
  split_ifs <;> simp_all

theorem shiftedReturn_mono (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) (e : Direction 3)
    (he : shiftedReturnTile true s b i e ≠ none) : returnTile true s b i e ≠ none := by
  unfold shiftedReturnTile at he
  try dsimp only at he
  split_ifs at he with h1 h2
  · rw [h1.2, ← Tile.Construction.Prefix.ReturnFaces.crossing_out _ i h1.1]
    exact return_face_succ s b i
  · rw [h2.2, ← crossing_in' _ i h2.1]
    exact return_face_pred s b i
  · exact he

theorem shiftedReturn_facts (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedReturnPiece true s b) :
    TwoFace t ∧ (q = returnSite s b → t xm ≠ none) := by
  unfold shiftedReturnPiece at h
  obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h
  have htrans : TwoFace (shiftedReturnTile true s b i) ∧
      (Tile.Construction.Prefix.ReturnPath.pathPos (step s b).1 i = returnSite s b →
        shiftedReturnTile true s b i xm ≠ none) := by
    refine ⟨twoFace_mono (shiftedReturn_mono s b i) (return_twoFace s b i), fun hq => ?_⟩
    have hin := return_site_input (step s b).1 i hq
    have hne1 : ¬(crossesDown true (step s b).1 i = true ∧ xm = ym) :=
      fun h => absurd h.2 (by decide)
    have hne2 : ¬(crossesIn true (step s b).1 i = true ∧ xm = yp) :=
      fun h => absurd h.2 (by decide)
    have hr := return_face_pred s b i
    rw [hin] at hr
    simpa [shiftedReturnTile, hne1, hne2] using hr
  have hy := storeY_bounds (step s b).1
  try dsimp only at hm
  split_ifs at hm with hc
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact htrans
    · simp only [returnBridge, if_true, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨twoFace_tile2 _ _ _ _, fun hq => ?_⟩
      exfalso
      have := pos_inj hq
      omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact htrans

theorem nativeReturn_twoFace (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedReturnPiece true s b) :
    TwoFace (nativeReturnTile true s b q t) := by
  have hf := shiftedReturn_facts s b q t h
  by_cases hc : hasTail s = true ∧ q = returnSite s b
  · refine twoFace_replace (P := zm) (twoFace_wrap s hf.1)
      ((wrapNative_ne_none s t xm).mpr (hf.2 hc.2)) (fun e he => ?_)
    by_cases hx : e = xm
    · exfalso; apply he; simp [nativeReturnTile, hc.1, hc.2, hx]
    · by_cases hz : e = zm
      · exact Or.inl hz
      · right
        refine ⟨hx, ?_⟩
        simpa [nativeReturnTile, hc.1, hc.2, hx, hz] using he
  · refine twoFace_mono (fun e he => ?_) (twoFace_wrap s hf.1)
    have hc' : ¬(hasTail s = true ∧ q = returnSite s b) := hc
    unfold nativeReturnTile at he
    by_cases ht : hasTail s = true
    · have hq : q ≠ returnSite s b := fun hq => hc' ⟨ht, hq⟩
      simpa [ht, hq] using he
    · simpa [ht] using he

theorem lo_twoFace (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail true s b) :
    TwoFace (nativeLoTile true s b q t) := by
  simp only [shiftedLoTail, if_true, oddLoTail, List.map_cons, List.map_nil,
    List.mem_singleton, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hy := storeY_bounds (step s b).1
  have hq : northShift (sourceStoreY (step s b).1) (pos 7 1 0) = pos 7 1 0 := by
    unfold northShift
    have : ¬ sourceStoreY (step s b).1 ≤ (pos 7 1 0 : Position 3) 1 := by
      simp [pos]; omega
    simp only [this, if_false, add_zero]
    funext i; fin_cases i <;> rfl
  rw [hq]
  refine ⟨xm, if (hasTail s || isTrigger s b) then zm else xp, fun e he => ?_⟩
  by_contra hc
  push Not at hc
  apply he
  rcases e with ⟨a, sg⟩
  cases ht : hasTail s <;> cases hr : isTrigger s b <;>
    fin_cases a <;> cases sg <;>
    simp_all [nativeLoTile, wrapNative, tile2, xm, xp, ym, yp, zm, zp]

theorem guide_entry_input : ∀ i : Fin 63,
    pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 = pos 8 1 0 →
      toward (thisPoint i) (prevPoint i) = xm := by
  decide

theorem guide_face_prev (p : Parity) (next : State) (i : Fin 63) :
    guideTile p next i (toward (thisPoint i) (prevPoint i)) ≠ none := by
  simp [guideTile]

theorem guide_twoFace (s : State) (b : Bool) (i : Fin 63) :
    TwoFace (firstGuideTile true s b
      (pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2)
      (guideTile true (step s b).2 i)) := by
  have hg : TwoFace (guideTile true (step s b).2 i) :=
    twoFace_ite _ _ _ _ _ (fun _ => rfl)
  by_cases hc : pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 = pos 8 1 0 ∧
      (hasTail s || isTrigger s b) = true
  · have hin := guide_entry_input i hc.1
    have hR : guideTile true (step s b).2 i xm ≠ none := by
      rw [← hin]; exact guide_face_prev _ _ i
    refine twoFace_replace (P := zm) hg hR (fun e he => ?_)
    by_cases hx : e = xm
    · exfalso; apply he; simp [firstGuideTile, hc.1, hc.2, hx]
    · by_cases hz : e = zm
      · exact Or.inl hz
      · right
        refine ⟨hx, ?_⟩
        simpa [firstGuideTile, hc.1, hx, hz] using he
  · refine twoFace_mono (fun e he => ?_) hg
    unfold firstGuideTile at he
    try dsimp only at he
    by_cases hq : pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 = pos 8 1 0
    · have hb : (hasTail s || isTrigger s b) = false := by
        cases h : (hasTail s || isTrigger s b)
        · rfl
        · exact absurd ⟨hq, h⟩ hc
      have ht : hasTail s = false := by
        cases h : hasTail s <;> simp_all
      have hr : isTrigger s b = false := by
        cases h : isTrigger s b <;> simp_all
      by_cases hz : e = zm
      · simpa [hq, hz, ht, hr] using he
      · simpa [hq, hz, ht, hr] using he
    · simpa [hq] using he

theorem nativePiece_support (s : State) (b : Bool) (q : Position 3) (u : PhysicalTile 3 Label)
    (h : (q, u) ∈ nativePiece true s b) :
    (q = readerPos b .en ∧ u = readerTile true s b .en) ∨ TwoFace u := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r, _, hr⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    by_cases hen : r = .en
    · subst hen; exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (reader_twoFace s b r hen)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr (nativeStore_twoFace s b q0 t0 hm)
  · right
    split_ifs at h
    · obtain ⟨i, _, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact double_twoFace s b i
    · simp at h
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr (nativeReturn_twoFace s b q0 t0 hm)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr (lo_twoFace s b q0 t0 hm)

/-- **Station support.** Every odd station source role is the EN role at its
reader cell, the fork at its fixed cell, or has at most two nonblank faces. -/
theorem station_support (s : State) (b : Bool) (q : Position 3) (u : PhysicalTile 3 Label)
    (h : (q, u) ∈ stationPiece true s b) :
    (q = readerPos b .en ∧ u = readerTile true s b .en) ∨
    (q = pos 31 1 0 ∧ u = forkTile true s b) ∨ TwoFace u := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · rcases nativePiece_support s b q u h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  · right; right
    split_ifs at h
    · obtain ⟨i, _, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact marker_twoFace _ i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i, _, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact backwrite_twoFace i
    · simp at h
  · right; right
    obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    obtain ⟨i, _, he0⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he he0
    obtain ⟨rfl, rfl⟩ := he0
    obtain ⟨rfl, rfl⟩ := he
    exact guide_twoFace s b i
  · right; left
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h

end Tile.Construction.Prefix.StationSupport



end

-- source: Tile.Construction.Prefix.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.GuideInterior

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.ReturnPath

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.OddContinuation

open Tile.Construction.Prefix.ReaderSchedule Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.DoubleComposition

open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.ReturnOrder

theorem backwriteSegment_append (lo m n : Nat)
    (hbound : lo + (m+n) ≤ 534) :
    backwriteSegment lo (m+n) hbound =
      backwriteSegment lo m (by omega) ++
      backwriteSegment (lo+m) n (by omega) := by
  unfold backwriteSegment
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg backwriteCell
  apply Fin.ext
  simp [Fin.natAdd,Nat.add_assoc]

/-- The indexed eight-segment expression is exactly the source's complete
BACKWRITE role order. This is an append recurrence, not a tile census. -/
theorem bwTail_full_eq_segment :
    bwTail 8 (by decide) = backwriteSegment 0 534 (by decide) := by
  simp only [bwTail,bwSegment,bwStart,bwLength,
    Nat.reduceSub,Nat.reduceAdd]
  rw [backwriteSegment_append 0 15 519 (by decide)]
  rw [backwriteSegment_append 15 105 414 (by decide)]
  rw [backwriteSegment_append 120 71 343 (by decide)]
  rw [backwriteSegment_append 191 76 267 (by decide)]
  rw [backwriteSegment_append 267 72 195 (by decide)]
  rw [backwriteSegment_append 339 52 143 (by decide)]
  rw [backwriteSegment_append 391 66 77 (by decide)]
  rfl

theorem bwSegment_full_eq_backwritePiece :
    backwriteSegment 0 534 (by decide) =
      Tile.Construction.Prefix.Backwrite.backwritePiece := by
  unfold backwriteSegment Tile.Construction.Prefix.Backwrite.backwritePiece
  rw [← List.ofFn_eq_map]
  apply congrArg List.ofFn
  funext i
  simp [backwriteCell,Tile.Construction.Prefix.Backwrite.backwritePoint]

theorem bwTail_full_eq_backwritePiece :
    bwTail 8 (by decide) =
      Tile.Construction.Prefix.Backwrite.backwritePiece :=
  bwTail_full_eq_segment.trans bwSegment_full_eq_backwritePiece

theorem tail_not_trigger (s : State) (b : Bool)
    (ht : hasTail s = true) : isTrigger s b = false := by
  by_cases hb : isTrigger s b = true
  · obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hb
    simp only [hasTail,hp] at ht
    cases ht
  · exact Bool.eq_false_iff.mpr hb

theorem readerPiece_split (s : State) (b : Bool) :
    readerPiece true s b = readerHead s b ++
      [(readerPos b .branchLow,readerTile true s b .branchLow)] := by
  rfl

theorem readerHead_fold (s : State) (b final : Bool) :
    (readerHead s b).foldl (fun o m => insert m.1 o)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final) =
      entryOccupied b final := by
  simp only [readerHead,entryOccupied,Tile.Construction.Prefix.ReaderSchedule.occupied,
    Tile.Construction.Prefix.ReaderSchedule.roles,Tile.Construction.Prefix.ReaderSchedule.ordinal,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,
    List.foldl_cons,List.foldl_nil]

theorem nativeThroughLo_first (s : State) (b : Bool) :
    nativeThroughLo s b = startCell s b ::
      (nativeThroughLo s b).drop 1 := by
  have hlen : 0 < (nativeThroughLo s b).length := by
    simp [nativeThroughLo,storePrefix,initialRoles]
  have hhead : (nativeThroughLo s b)[0]'hlen = startCell s b := by
    simp [nativeThroughLo,storePrefix,initialRoles,initialCell,
      startCell,storeInitialCell]
  simpa only [Nat.zero_add,List.drop_zero,hhead] using
    (List.cons_getElem_drop_succ (l := nativeThroughLo s b) (n := 0)
      (h := hlen)).symm

/-- Complete odd source station route through its fork, with the reader
segment attached at its true seven-cell occupied cut. -/
theorem station_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (readerPiece true s b ++ nativeThroughLo s b ++
        stationContinuation s b) := by
  have hreader : RouteOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (readerHead s b ++
        [(readerPos b .branchLow,readerTile true s b .branchLow)]) := by
    rw [←readerPiece_split]
    exact reader_routeOK S hstock s b final (fun k => hstrength _)
  have hpost := station_postReader_routeOK S hstock s b final hstrength
  have hsplit : nativeThroughLo s b ++ stationContinuation s b =
      startCell s b ::
        ((nativeThroughLo s b).drop 1 ++ stationContinuation s b) := by
    rw [nativeThroughLo_first]
    rfl
  have hsecond : RouteOK S (canonicalIndex S.tileSet)
      (entryOccupied b final)
      ((readerPos b .branchLow,readerTile true s b .branchLow) ::
        (nativeThroughLo s b ++ stationContinuation s b)) := by
    rw [hsplit]
    exact ⟨⟨xm,store_entry_localStep S hstock s b final (hstrength _)⟩,
      (by rw [←hsplit]; exact hpost)⟩
  have hr := Tile.Construction.Prefix.StoreComposition.route_join S
    (canonicalIndex S.tileSet) (readerHead s b)
    (nativeThroughLo s b ++ stationContinuation s b)
    (readerPos b .branchLow,readerTile true s b .branchLow)
    (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final) hreader (by
      rw [readerHead_fold]
      exact hsecond)
  rw [readerPiece_split,List.append_assoc]
  simpa only [List.singleton_append,List.append_assoc] using hr

theorem doublePiece_eq_ofFn (s : State) (b : Bool) :
    doublePiece true s b = List.ofFn (doubleCell s b) := by
  change (List.finRange 30).map (doubleCell s b) = List.ofFn (doubleCell s b)
  rw [←List.ofFn_eq_map]

theorem nativePiece_eq_route (s : State) (b : Bool) :
    nativePiece true s b = readerPiece true s b ++ nativeThroughLo s b := by
  have hstore := store_source_schedule s b
  have hreturn := nativeSchedule_order s b
  unfold nativePiece nativeThroughLo
  rw [hstore,←storePrefix_endpoint,doublePiece_eq_ofFn]
  rw [←hreturn]
  unfold nativeSchedule Tile.Construction.Prefix.ReturnPath.nativeSource
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

theorem markerPiece_eq_ofFn (s : State) (b : Bool) :
    markerPiece true (step s b).2 = List.ofFn (markerCell s b) := by
  unfold markerPiece
  rw [←List.ofFn_eq_map]
  rfl

theorem patchedGuidePiece_eq_ofFn (s : State) (b : Bool) :
    patchedGuidePiece true s b = List.ofFn (guideCell s b) := by
  unfold patchedGuidePiece Tile.Construction.Prefix.Guide.guidePiece
  rw [List.map_map,←List.ofFn_eq_map]
  rfl

/-- The checked route is the original `stationPiece` constructor order,
including the trigger's source BACKWRITE list. -/
theorem stationPiece_eq_route (s : State) (b : Bool) :
    stationPiece true s b =
      readerPiece true s b ++ nativeThroughLo s b ++ stationContinuation s b := by
  rw [stationPiece,nativePiece_eq_route]
  rw [markerPiece_eq_ofFn,patchedGuidePiece_eq_ofFn]
  change (readerPiece true s b ++ nativeThroughLo s b) ++
    (if hasTail s then List.ofFn (markerCell s b) else []) ++
    (if isTrigger s b then Tile.Construction.Prefix.Backwrite.backwritePiece else []) ++
    List.ofFn (guideCell s b) ++ [forkCell s b] = _
  by_cases ht : hasTail s = true
  · have hb := tail_not_trigger s b ht
    simp only [stationContinuation,ht,hb,Bool.false_eq_true,ite_true,ite_false,
      List.nil_append,List.append_nil,List.append_assoc]
  · by_cases hb : isTrigger s b = true
    · simp only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,ite_true,←bwTail_full_eq_backwritePiece,
        List.nil_append,List.append_assoc]
    · simp only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,List.nil_append,List.append_assoc]

theorem stationPiece_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (stationPiece true s b) := by
  rw [stationPiece_eq_route]
  exact station_routeOK S hstock s b final hstrength

end Tile.Construction.Prefix.GuideFork



end

-- source: Tile.Construction.Native.RotatedRef
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.RotatedRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- Positive bond under all-positive strengths: equal, non-blank faces. -/
theorem pos_bond_iff {L : Type} [DecidableEq L] (G : GluePhysics L)
    (hG : ∀ l, 0 < G.strength l) (a b : GluePort L) :
    0 < G.bond a b ↔ a = b ∧ b.isSome := by
  rw [GluePhysics.bond_pos_iff]
  constructor
  · rintro ⟨l, rfl, rfl, -⟩
    simp
  · rintro ⟨rfl, h⟩
    obtain ⟨l, rfl⟩ := Option.isSome_iff_exists.mp h
    exact ⟨l, rfl, rfl, hG l⟩

end Generic

section Native

open Tile.Construction.Native.KeyParams (frameTile)

open Tile.Construction.Native.QT (rhoPow)

end Native

end

end Tile.Construction.Native.RotatedRef



end

-- source: Tile.Construction.Family.OwnedSource
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Native.RotatedRef (FaceRel pos_bond_iff unitGlue)

open Tile.Construction.Passes.Choice (mapMoveR)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Transition (hasTail isTrigger step)

open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece patchedGuidePiece)

open Tile.Construction.Prefix.Tail (markerPiece)

open Tile.Construction.Prefix.Backwrite (backwritePiece)

open Tile.Construction.Prefix.OddFamily (stationFamily stringFamily)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Generic

theorem SL_tileSet : SL.tileSet = stationFamily.stock := rfl

theorem SL_strength (l : Label) : 0 < SL.glue.strength l := Nat.one_pos

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedSource



end

-- source: Tile.Construction.Prefix.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL SL_tileSet SL_strength occAtG)

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

theorem routeOK_SL (s : State) (b final : Bool) :
    RouteOK SL idx (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final) (route s b) :=
  Tile.Construction.Prefix.GuideFork.stationPiece_routeOK SL SL_tileSet s b final SL_strength

theorem nodup (s : State) (b : Bool) : ((route s b).map Prod.fst).Nodup :=
  routeOK_positions_nodup SL idx _ _ (routeOK_SL s b false)

theorem pos_inj_index (s : State) (b : Bool) {i j : ℕ} (hi : i < (route s b).length)
    (hj : j < (route s b).length) (h : ((route s b)[i]).1 = ((route s b)[j]).1) : i = j := by
  have hn := nodup s b
  have hi' : i < ((route s b).map Prod.fst).length := by simpa using hi
  have hj' : j < ((route s b).map Prod.fst).length := by simpa using hj
  have := (List.Nodup.getElem_inj_iff hn (i := i) (j := j) (hi := hi') (hj := hj')).mp
    (by simpa using h)
  exact this

theorem outDir_spec (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    LocalStepOK SL idx (occAtG (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false)
      (route s b) k) ⟨(route s b)[k], outDir s b k, (route s b)[k + 1]⟩ := by
  unfold outDir
  rw [dif_pos hk]
  exact Classical.choose_spec (step_exists_defemb s b k hk)

theorem SL_bond (a c : GluePort Label) :
    0 < SL.glue.interactionLaw.strength a c ↔ a = c ∧ c.isSome :=
  Tile.Construction.Native.RotatedRef.pos_bond_iff _ SL_strength a c

theorem mem_idx_iff (u x : PhysicalTile 3 Label) (d : Direction 3) :
    x ∈ indexedIncoming SL idx u d ↔
      x ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock ∧ x d.opposite = u d ∧
          (u d).isSome := by
  rw [indexedIncoming_eq_incomingTiles SL idx (canonicalIndex_checkB _), mem_incomingTiles,
    SL_bond, SL_tileSet]

/-- The typed whole-station-stock receiver fibre of a checked output. -/
theorem out_fibre (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length)
    (x : PhysicalTile 3 Label) :
    (x ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock ∧
      x (outDir s b k).opposite = ((route s b)[k]).2 (outDir s b k)) ↔
      x = ((route s b)[k + 1]).2 := by
  have h3 := (outDir_spec s b k hk).2.2.1
  have hmem : ((route s b)[k + 1]).2 ∈ indexedIncoming SL idx ((route s b)[k]).2
      (outDir s b k) := by
    rw [h3]; exact Finset.mem_singleton_self _
  have hsome := ((mem_idx_iff _ _ _).mp hmem).2.2
  constructor
  · rintro ⟨hx, hf⟩
    have hm : x ∈ indexedIncoming SL idx ((route s b)[k]).2 (outDir s b k) :=
      (mem_idx_iff _ _ _).mpr ⟨hx, hf, hsome⟩
    rw [h3] at hm
    exact Finset.mem_singleton.mp hm
  · rintro rfl
    exact ⟨((mem_idx_iff _ _ _).mp hmem).1, ((mem_idx_iff _ _ _).mp hmem).2.1⟩

theorem out_face (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ((route s b)[k]).2 (outDir s b k) ≠ none := by
  have h3 := (outDir_spec s b k hk).2.2.1
  have hmem : ((route s b)[k + 1]).2 ∈ indexedIncoming SL idx ((route s b)[k]).2
      (outDir s b k) := by
    rw [h3]; exact Finset.mem_singleton_self _
  have hsome := ((mem_idx_iff _ _ _).mp hmem).2.2
  intro h; rw [h] at hsome; cases hsome

theorem next_input (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ((route s b)[k + 1]).2 (inDir s b (k + 1)) = ((route s b)[k]).2 (outDir s b k) :=
  ((out_fibre s b k hk _).mpr rfl).2

theorem nbr_out (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    nbr ((route s b)[k]).1 (outDir s b k) = ((route s b)[k + 1]).1 :=
  (outDir_spec s b k hk).1

theorem nbr_in (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    nbr ((route s b)[k + 1]).1 (inDir s b (k + 1)) = ((route s b)[k]).1 := by
  change nbr _ (outDir s b k).opposite = _
  rw [← nbr_out s b k hk]
  exact nbr_nbr_opposite _ _

theorem route_zero (s : State) (b : Bool) (h : 0 < (route s b).length) :
    (route s b)[0] = (readerPos b .lu, readerTile true s b .lu) := rfl

theorem route_three (s : State) (b : Bool) (h : 3 < (route s b).length) :
    (route s b)[3] = (readerPos b .bl, readerTile true s b .bl) := rfl

theorem route_four (s : State) (b : Bool) (h : 4 < (route s b).length) :
    (route s b)[4] = (readerPos b .en, readerTile true s b .en) := rfl

theorem lu_input (s : State) (b : Bool) (h : 0 < (route s b).length) :
    ((route s b)[0]).2 (inDir s b 0) ≠ none := by
  rw [route_zero s b h]
  change readerTile true s b .lu zm ≠ none
  simp [readerTile, rawTile, zm, xp]

theorem in_face (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    ((route s b)[k]).2 (inDir s b k) ≠ none := by
  cases k with
  | zero => exact lu_input s b hk
  | succ k =>
      rw [next_input s b k hk]
      exact out_face s b k hk

/-- The input neighbour is occupied when the occurrence is placed. -/
theorem in_occupied (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    nbr ((route s b)[k]).1 (inDir s b k) ∈
      occAtG (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false) (route s b) k := by
  cases k with
  | zero =>
      rw [route_zero s b hk]
      apply Finset.mem_union_left
      change nbr (pos (-1) 1 1) zm ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false
      have : nbr (pos (-1) 1 1) zm = pos (-1) 1 0 := by funext i; fin_cases i <;> rfl
      rw [this]
      simp [Tile.Construction.Prefix.ReaderSchedule.initialOccupied]
  | succ k =>
      rw [nbr_in s b k hk]
      apply Finset.mem_union_right
      simp only [List.mem_toFinset, List.mem_map]
      refine ⟨(route s b)[k], ?_, rfl⟩
      rw [List.take_succ]
      apply List.mem_append_right
      simp

theorem in_ne_out (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    inDir s b k ≠ outDir s b k := by
  intro h
  have h1 := in_occupied s b k (Nat.lt_of_succ_lt hk)
  rw [h, nbr_out s b k hk] at h1
  exact (outDir_spec s b k hk).2.1 h1

theorem out_three (s : State) (b : Bool) (hk : 3 + 1 < (route s b).length) :
    outDir s b 3 = xp := by
  have h := nbr_out s b 3 hk
  rw [route_three, route_four] at h
  apply nbr_dir_inj (p := readerPos b .bl)
  rw [h]
  funext i; fin_cases i <;> rfl

theorem route_split (s : State) (b : Bool) :
    route s b = Tile.Construction.Family.OwnedSource.xsT (s, b, []) ++
        [(pos 31 1 0, forkTile true s b)] := rfl

theorem route_last (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length)
    (hlast : k + 1 = (route s b).length) :
    (route s b)[k] = (pos 31 1 0, forkTile true s b) := by
  have hlen : (route s b).length = (Tile.Construction.Family.OwnedSource.xsT (s, b, [])).length +
      1 := by
    rw [route_split]; simp
  have hkx : k = (Tile.Construction.Family.OwnedSource.xsT (s, b, [])).length := by omega
  subst hkx
  simp only [route_split, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_singleton]

theorem fork_index (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length)
    (h : ((route s b)[k]).1 = pos 31 1 0) : k + 1 = (route s b).length := by
  have hlen : (route s b).length = (Tile.Construction.Family.OwnedSource.xsT (s, b, [])).length +
      1 := by
    rw [route_split]; simp
  have hl : (Tile.Construction.Family.OwnedSource.xsT (s, b, [])).length < (route s b).length := by
      omega
  have hget := congrArg Prod.fst (route_last s b _ hl (by omega))
  have := pos_inj_index s b hk hl (h.trans hget.symm)
  omega

theorem en_index (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length)
    (h : ((route s b)[k]).1 = readerPos b .en) : k = 4 := by
  have h4 : 4 < (route s b).length := by have := len_gt s b; omega
  exact pos_inj_index s b hk h4 (h.trans (congrArg Prod.fst (route_four s b h4)).symm)

end Tile.Construction.Prefix.StationRoute



end

-- source: Tile.Construction.Prefix.HeadReaderStation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.HeadReaderStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Orientation.OddCore (Src tileRaw input Case)

theorem two_lt (s : State) (b : Bool) : 2 < (route s b).length := by
  have := len_gt s b; omega

theorem route_one (s : State) (b : Bool) (h : 1 < (route s b).length) :
    (route s b)[1] = (readerPos b .ln, readerTile true s b .ln) := rfl

theorem route_two (s : State) (b : Bool) (h : 2 < (route s b).length) :
    (route s b)[2] = (readerPos b .pb, readerTile true s b .pb) := rfl

/-- The LU hands over to LN eastward. -/
theorem out_zero (s : State) (b : Bool) : outDir s b 0 = Tile.Construction.Prefix.Return.xp := by
  have h := nbr_out s b 0 (one_lt s b)
  rw [route_zero s b (by have := len_gt s b; omega), route_one s b (one_lt s b)] at h
  apply nbr_dir_inj (p := readerPos b .lu)
  rw [h]
  funext i; fin_cases i <;> rfl

/-- LN hands over to PB eastward. -/
theorem out_one (s : State) (b : Bool) : outDir s b 1 = Tile.Construction.Prefix.Return.xp := by
  have h := nbr_out s b 1 (two_lt s b)
  rw [route_one s b (one_lt s b), route_two s b (two_lt s b)] at h
  apply nbr_dir_inj (p := readerPos b .ln)
  rw [h]
  funext i; fin_cases i <;> rfl

theorem in_one (s : State) (b : Bool) : inDir s b 1 = Tile.Construction.Prefix.Return.xm := by
  change (outDir s b 0).opposite = _
  rw [out_zero]; rfl

theorem in_two (s : State) (b : Bool) : inDir s b 2 = Tile.Construction.Prefix.Return.xm := by
  change (outDir s b 1).opposite = _
  rw [out_one]; rfl

end Tile.Construction.Prefix.HeadReaderStation



end

-- source: Tile.Construction.Orientation.StationPort
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.StationPort

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Prefix.HeadReaderStation (out_zero in_one in_two route_one route_two one_lt two_lt)

open Tile.Construction.Orientation.OddCore (Src tileRaw input)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem out_two (s : State) (b : Bool) : outDir s b 2 = zm := by
  have hk : 2 + 1 < (route s b).length := by have := len_gt s b; omega
  have h := nbr_out s b 2 hk
  rw [route_two s b (two_lt s b), route_three s b hk] at h
  apply nbr_dir_inj (p := readerPos b .pb)
  rw [h]
  funext i; fin_cases i <;> rfl

/-- The four directions that occur as inputs of `R₀ … R₄` differ from `xp`. -/
theorem zm_ne_xp : zm ≠ xp := by decide

theorem xm_ne_xp : Tile.Construction.Prefix.Return.xm ≠ xp := by decide

theorem zm_opposite_ne_xp : zm.opposite ≠ xp := by decide

theorem xp_opposite_ne_xp : xp.opposite ≠ xp := by decide

theorem inR_ne_xp (j : ℕ) (hj : j ≤ 4) : inDir .head false j ≠ xp := by
  have hlen := len_gt .head false
  match j, hj with
  | 0, _ => change zm ≠ xp; exact zm_ne_xp
  | 1, _ => rw [in_one]; exact xm_ne_xp
  | 2, _ => rw [in_two]; exact xm_ne_xp
  | 3, _ =>
    change (outDir .head false 2).opposite ≠ xp
    rw [out_two]; exact zm_opposite_ne_xp
  | 4, _ =>
    change (outDir .head false 3).opposite ≠ xp
    rw [out_three .head false (by omega)]; exact xp_opposite_ne_xp

theorem inv_step (s : State) (b : Bool) (m j : ℕ) (hj3 : j ≤ 3) (h : Inv s b m j) :
    ∃ m', Inv s b m' (j + 1) := by
  obtain ⟨hm, hj, hcell, hout⟩ := h
  have hlenR := len_gt .head false
  have hj1 : j + 1 < (route .head false).length := by omega
  -- the input of occurrence `m` is the output of `Rⱼ`
  have hin : inDir s b m = outDir .head false j := by
    have hf := in_face s b m (Nat.lt_of_succ_lt hm)
    rw [hcell] at hf
    rcases face_cases .head false j hj1 _ hf with h | h | ⟨h4, -⟩
    · exact absurd (h.trans hout.symm) (in_ne_out s b m hm)
    · exact h
    · omega
  cases m with
  | zero =>
    exfalso
    rw [out_zero] at hout
    exact inR_ne_xp j (by omega) hout.symm
  | succ m' =>
    have hm' : m' + 1 < (route s b).length := by omega
    have hnext := next_input s b m' hm'
    have hout' : outDir s b m' = inDir .head false (j + 1) := by
      change (outDir s b m').opposite = _ at hin
      change _ = (outDir .head false j).opposite
      rw [← hin, Direction.opposite_opposite]
    refine ⟨m', hm', hj1, ?_, hout'⟩
    cases m' with
    | zero =>
      exfalso
      rw [out_zero] at hout'
      exact inR_ne_xp (j + 1) (by omega) hout'.symm
    | succ m'' =>
      have hstock := ((out_fibre s b m'' (by omega) _).mpr rfl).1
      apply (out_fibre .head false j hj1 _).mp
      refine ⟨hstock, ?_⟩
      have hd : (outDir .head false j).opposite = outDir s b (m'' + 1) := by
        rw [hout']; rfl
      rw [hd, ← hnext, hin, hcell]

/-- At `j = 4` the cell is the EN tile, which only the EN occurrence carries. -/
theorem inv_four (s : State) (b : Bool) (m : ℕ) (h : Inv s b m 4) : False := by
  obtain ⟨hm, hj, hcell, hout⟩ := h
  have hlen := len_gt s b
  have hR4 : ((route .head false)[4]'hj).2 = readerTile true .head false .en := by
    rw [route_four .head false hj]
  have hin4 : inDir .head false 4 = xm := by
    change (outDir .head false 3).opposite = xm
    rw [out_three .head false (by have := len_gt .head false; omega)]; rfl
  have hmem : (route s b)[m]'(Nat.lt_of_succ_lt hm) ∈
      Tile.Construction.Prefix.Station.stationPiece true s b :=
    List.getElem_mem _
  rcases Tile.Construction.Prefix.StationSupport.station_support s b _ _ hmem with
      ⟨hq, -⟩ | ⟨hq, -⟩ | htwo
  · have h4 := en_index s b m (Nat.lt_of_succ_lt hm) hq
    subst h4
    have hi4 : inDir s b 4 = xm := by
      change (outDir s b 3).opposite = xm
      rw [out_three s b (by omega)]; rfl
    exact in_ne_out s b 4 hm (hi4.trans (hout.trans hin4).symm)
  · have := fork_index s b m (Nat.lt_of_succ_lt hm) hq
    omega
  · obtain ⟨A, B, hAB⟩ := htwo
    simp only [List.get_eq_getElem] at hAB
    rw [hcell, hR4] at hAB
    have h1 := hAB xm (by simp [readerTile, rawTile, Tile.Construction.Prefix.Transition.hasTail,
        xm, zm])
    have h2 := hAB ym (by simp [readerTile, rawTile, Tile.Construction.Prefix.Transition.hasTail,
        ym, xm, zm])
    have h3 := hAB yp (by simp [readerTile, rawTile, Tile.Construction.Prefix.Transition.hasTail,
        yp, ym, xm, zm])
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      first
      | exact absurd h2 (by decide)
      | exact absurd h3 (by decide)
      | exact absurd (h2.trans h3.symm) (by decide)

theorem inv_false_proof (s : State) (b : Bool) (m j : ℕ) (hj : j ≤ 4) (h : Inv s b m j) : False := by
  induction hk : 4 - j generalizing m j with
  | zero =>
    have : j = 4 := by omega
    subst this
    exact inv_four s b m h
  | succ n ih =>
    obtain ⟨m', h'⟩ := inv_step s b m j (by omega) h
    exact ih m' (j + 1) (by omega) h' (by omega)

end Tile.Construction.Orientation.StationPort



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.StationPort in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.StationRoute in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Prefix.HeadReaderStation (one_lt) in
open Tile.Construction.Orientation.OddCore (Src tileRaw input) in
theorem solution :
    ∀ (s : State) (b : Bool) (m j : ℕ) (hj : j ≤ 4) (h : Inv s b m j),
    False :=
  @Tile.Construction.Orientation.StationPort.inv_false_proof
end
