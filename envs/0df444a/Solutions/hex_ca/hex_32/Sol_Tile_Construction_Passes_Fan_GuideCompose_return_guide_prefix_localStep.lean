-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.GuideCompose.return_guide_prefix_localStep
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:49:29.874907+00:00
-- url     : https://prove2.me/submissions/86d36dcb-b829-4719-b599-5c2f8536006f

import Definitions.hex_8c.hex_1a.Def_Tile_Construction_Passes_Delay_RouteForcing_grp
import Definitions.hex_ed.hex_8e.Def_Tile_Construction_Passes_Fan_RouteOK
import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_c4.hex_f3.Def_Tile_Construction_Passes_Fan_Receivers
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz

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

omit [DecidableEq (Geometry.Position d)] [DecidableEq (TileType d (GluePort Label))] in
/-- **A blank face admits nothing.** -/
theorem incomingTiles_of_blank {S : System d Label}
    {u : TileType d (GluePort Label)} {e : Geometry.Direction d}
    (h : u e = none) : incomingTiles S u e = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr ?_
  intro t _
  simp only [GluePhysics.interactionLaw, h]
  cases ht : t e.opposite <;> simp [GluePhysics.bond]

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

/-- A station stock tile is exactly the image of one source path role. This
keeps deliberate duplicate types as one physical stock member. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Passes.Fan.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

end Tile.Construction.Passes.Fan.Route

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralInventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralLaunchFibre

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchRoute

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralRouteRoles

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralTranslate

end Tile.Construction.Passes.Fan.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

/-- Face selection cannot introduce a label absent from the source ports. -/
theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (e : Direction 3) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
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

theorem serialTile_ne_label (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

end Tile.Construction.Passes.Fan.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Fan.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchStoreReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchStoreReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralWestReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

end Tile.Construction.Passes.Fan.StructuralWestExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

end Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

set_option autoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

/-- Every nonblank guide face retains its parity and semantic next state.
This is the decoder needed when stations contribute duplicate guide roles
to their joint stock. -/
theorem guide_receiver_label (q p : Parity) (u s : State)
    (j : Fin 63) (e : Direction 3) (g : GuidePort)
    (hf : guideTile q u j e = some (.guide p s g)) : q = p ∧ u = s := by
  simp only [guideTile] at hf
  split_ifs at hf
  · have h := Label.guide.inj (Option.some.inj hf)
    exact ⟨h.1,h.2.1⟩
  · have h := Label.guide.inj (Option.some.inj hf)
    exact ⟨h.1,h.2.1⟩

end Tile.Construction.Passes.Fan.StructuralGuideReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchStation

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteGuideExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

end Tile.Construction.Passes.Fan.StructuralRouteGuideExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralInventory

end Tile.Construction.Passes.Fan.StructuralCanonicalInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralWestReceivers

open Tile.Construction.Passes.Fan.StructuralWestExclusion

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

end Tile.Construction.Passes.Fan.StructuralWestJoint

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralGuideReceivers

open Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.ATAM

end Tile.Construction.Passes.Fan.StructuralGuideJoint



end

-- source: Tile.Construction.Passes.Fan.RouteOK
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.RouteOK

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem guideIndex_eq (i : Nat) (hi : i < 63) : guideIndex i = ⟨i,hi⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi

end Tile.Construction.Passes.Fan.RouteOK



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

theorem readerGuideDisjoint (b : Bool) :
    List.Disjoint (readerPositions b) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases b <;> decide +kernel

theorem storeGuideDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (nativeStorePositions p b w.1) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

theorem excursionGuideDisjoint (w : Output) :
    List.Disjoint (excursionPositions w) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> decide +kernel

theorem returnGuideDisjoint (p : Parity) (w : Bool) :
    List.Disjoint (nativeReturnPositions p w) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases p <;> cases w <;> decide +kernel

end Tile.Construction.Passes.Fan.Positions



end

-- source: Tile.Construction.Passes.Fan.ReturnGuide
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unreachableTactic false

namespace Tile.Construction.Passes.Fan.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.RouteOK

open Tile.Construction.Passes.Fan.StructuralGuideReceivers

open Tile.Construction.Passes.Fan.ReturnLo

theorem noEntranceXm_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s, g₁ ≠ .guide p s .entrance)
    (h₂ : ∀ p s, g₂ ≠ .guide p s .entrance) :
    NoGuideEntranceXm (tile2 d₁ g₁ d₂ g₂) := by
  intro p s
  simp only [tile2]
  split_ifs <;> cases p <;> simp_all

theorem noEntranceXm_north_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : NorthPort) :
    NoGuideEntranceXm (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noEntranceXm_tile2 <;> intro p s <;> simp

theorem noEntranceXm_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Tile.Construction.Passes.Fan.StructuralReader.Role) :
    NoGuideEntranceXm (readerTile p s b r) := by
  intro q st
  cases r <;> simp [readerTile, xm, xp, ym, yp, zm, zp] <;>
    split_ifs <;> simp_all

theorem noEntranceXm_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoGuideEntranceXm (excursionTile p s b i) := by
  intro q st
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noEntranceXm_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoGuideEntranceXm x.2 := by
  obtain ⟨r,_,hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noEntranceXm_readerTile p s b r

theorem noEntranceXm_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoGuideEntranceXm x.2 := by
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noEntranceXm_excursionTile p s b i

theorem noEntranceXm_startTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEntranceXm (startTile p s b) := by
  cases p <;> exact noEntranceXm_north_tile2 _ _ _ _

theorem noEntranceXm_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEntranceXm (startSecondTile p s b) := noEntranceXm_north_tile2 _ _ _ _

theorem noEntranceXm_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEntranceXm (bridgeStartTile p s b) := noEntranceXm_north_tile2 _ _ _ _

theorem noEntranceXm_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEntranceXm (northCornerTile p s b) := noEntranceXm_north_tile2 _ _ _ _

theorem noEntranceXm_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoGuideEntranceXm (northRunTile p s b i) := noEntranceXm_north_tile2 _ _ _ _

theorem noEntranceXm_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noEntranceXm_north_tile2 _ _ _ _

theorem noEntranceXm_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noEntranceXm_north_tile2 _ _ _ _

theorem noEntranceXm_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoGuideEntranceXm x.2 := by
  cases p
  · simp [rawStorePiece,noEntranceXm_startTile,noEntranceXm_bridgeStartTile,
      noEntranceXm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noEntranceXm_northRunTile false s b i
    · exact noEntranceXm_evenTerminal false s b (a,t) h
  · simp [rawStorePiece,noEntranceXm_startTile,noEntranceXm_startSecondTile,
      noEntranceXm_bridgeStartTile,noEntranceXm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noEntranceXm_northRunTile true s b i
    · exact noEntranceXm_oddTerminal true s b (a,t) h

theorem noEntranceXm_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoGuideEntranceXm t) :
    NoGuideEntranceXm (changedStoreTile p s b q t) := by
  intro r st
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht r st

theorem noEntranceXm_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noEntranceXm_rawStorePiece p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noEntranceXm_north_tile2 _ _ _ _
    · simpa only [hbridge] using noEntranceXm_changedStoreTile p s b q t ht
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl
    exact noEntranceXm_changedStoreTile p s b q t ht

theorem noEntranceXm_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideEntranceXm (returnTile p s b i) := by
  intro q st
  simp only [returnTile]
  split_ifs <;> simp_all

theorem noEntranceXm_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideEntranceXm (changedReturnTile p s b i) := by
  intro q st
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noEntranceXm_returnTile p s b i q st

theorem noEntranceXm_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoGuideEntranceXm t) :
    NoGuideEntranceXm (changedLoTile p s b q t) := by
  intro r st
  simpa [changedLoTile,xm,xp,zp] using ht r st

theorem noEntranceXm_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noEntranceXm_north_tile2 _ _ _ _

theorem noEntranceXm_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [oddLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  exact noEntranceXm_north_tile2 _ _ _ _

theorem noEntranceXm_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noEntranceXm_changedReturnTile p s b i
    · exact noEntranceXm_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noEntranceXm_changedReturnTile p s b i

theorem noEntranceXm_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noEntranceXm_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoGuideEntranceXm t := by
      cases p
      · exact noEntranceXm_evenLoTail false s b (q,t) (by simpa using hraw)
      · exact noEntranceXm_oddLoTail true s b (q,t) (by simpa using hraw)
    exact noEntranceXm_changedLoTile p s b q t ht

theorem noEntranceXm_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStationPiece p s b) :
    NoGuideEntranceXm x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noEntranceXm_readerPiece p s b x hreader
  · exact noEntranceXm_nativeStorePiece p s b x hstore
  · exact noEntranceXm_excursionPiece p s b x hexcursion
  · exact noEntranceXm_nativeReturnPiece p s b x hreturn

theorem noEntranceXm_roleTile (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoGuideEntranceXm (roleTile p r) := by
  intro q st
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm,.route p .tailFork)) i (.guide q st .entrance)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm,.west p .entrance)) i (.guide q st .entrance)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm,.west p .entrance)) i (.guide q st .entrance)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | head i =>
      simp only [roleTile,headTile]
      split_ifs
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | some bay => simp [hbay]
        | none =>
            simp only [hbay]
            exact serialTile_ne_label (headPoints (-1)) (-1,8,5)
              (.route p .upperStart) (fun j => .route p (.headEdge j)) none i
              (.guide q st .entrance) (by simp) (by intro j; simp)
              (by intro d l h; cases h) xm
      · exact serialTile_ne_label (headPoints (-1)) (-1,8,5)
          (.route p .upperStart) (fun j => .route p (.headEdge j)) none i
          (.guide q st .entrance) (by simp) (by intro j; simp)
          (by intro d l h; cases h) xm
  | tailFork => simp [roleTile,tailForkTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | west i => simp [roleTile,westTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile,middleForkTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile,gateTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all

theorem guide_entrance_index (q p : Parity) (u s : State)
    (j : Fin 63) (hf : guideTile q u j xm = some (.guide p s .entrance)) :
    q = p ∧ u = s ∧ j = 0 := by
  have hlabel := guide_receiver_label q p u s j xm .entrance hf
  refine ⟨hlabel.1,hlabel.2,?_⟩
  have hport : Tile.Construction.Passes.Fan.StructuralGuide.incoming j = .entrance := by
    simp only [guideTile] at hf
    split_ifs at hf
    · exact (Label.guide.inj (Option.some.inj hf)).2.2
    · have h := (Label.guide.inj (Option.some.inj hf)).2.2
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.outgoing] at h
      split_ifs at h <;> cases h
  have hzero : j.val = 0 := by
    by_contra h
    simp [Tile.Construction.Passes.Fan.StructuralGuide.incoming,h] at hport
  exact Fin.ext hzero

theorem station_entrance_receiver (p : Parity) (s : State)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t xm = some (.guide p s .entrance)) :
    t = guideTile p s 0 := by
  obtain ⟨q,u,b,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact False.elim (noEntranceXm_nativeStationPiece q u b (x,t) hnative p s hf)
    · obtain ⟨j,_,hj⟩ := List.mem_map.mp hguide
      have htile : guideTile q (nextState u b) j = t := congrArg Prod.snd hj
      rw [← htile] at hf ⊢
      obtain ⟨hp,hs,hj0⟩ := guide_entrance_index q p (nextState u b) s j hf
      subst q
      rw [hs,hj0]
  · have he : t = forkTile q u b := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    simp [forkTile,xm,xp] at hf

theorem first_guide_incoming_direction :
    toward (thisPoint (0 : Fin 63)) (prevPoint (0 : Fin 63)) = xm := by decide

theorem first_guide_xm (p : Parity) (s : State) :
    guideTile p s 0 xm = some (.guide p s .entrance) := by
  simp
      [guideTile,← first_guide_incoming_direction,
      Tile.Construction.Passes.Fan.StructuralGuide.incoming]

theorem station_entrance_fibre (p : Parity) (u : State) (b : Bool) :
    stationFamily.fibre xm (some (.guide p (nextState u b) .entrance)) =
      {guideTile p (nextState u b) 0} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr
      (station_entrance_receiver p (nextState u b) t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨?_,first_guide_xm p (nextState u b)⟩
    apply (mem_stationFamily_stock_iff _).mpr
    have hguide : (guidePos 0,guideTile p (nextState u b) 0) ∈
        guidePiece p (nextState u b) := by
      apply List.mem_map.mpr
      refine ⟨(0 : Fin 63),by simp,?_⟩
      simp [guidePos,guideIndex_eq 0 (by decide)]
    refine ⟨p,u,b,guidePos 0,?_⟩
    unfold stationPiece
    exact List.mem_append_left _ (List.mem_append_right _ hguide)

theorem canonical_entrance_fibre (p : Parity) (u : State) (b : Bool) :
    canonicalFanFamily.fibre xm (some (.guide p (nextState u b) .entrance)) =
      {guideTile p (nextState u b) 0} := by
  have hr : routeRoleFamily.fibre xm
      (some (.guide p (nextState u b) .entrance)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact noEntranceXm_roleTile q r p (nextState u b) hf
  have hb : bfLauncherFamily.fibre xm
      (some (.guide p (nextState u b) .entrance)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,xm,zm,xp] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hr,hb]
  simpa using station_entrance_fibre p u b

theorem lastLo_position (p : Parity) (s : State) (b : Bool) :
    (lastLoMove p s b).1 = pos 7 1 0 := by
  cases p <;> simp [lastLoMove,loMove]

theorem lastLo_xp (p : Parity) (s : State) (b : Bool) :
    (lastLoMove p s b).2 xp =
      some (.guide p (nextState s b) .entrance) := by
  cases p <;> simp [lastLoMove,loMove,loTile,count,tile2,xm,xp]

theorem entrance_receiver_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (t : PhysicalTile 3 Label) :
    t ∈ Tile.ATAM.incomingTiles S (lastLoMove p s b).2 xp ↔
      t = guideTile p (nextState s b) 0 := by
  have hf := canonical_entrance_fibre p s b
  rw [Tile.ATAM.mem_incomingTiles,lastLo_xp]
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hrecv : t xm = some (.guide p (nextState s b) .entrance) := by
      calc
        t xm = t xp.opposite := rfl
        _ = some g := hg
        _ = some (.guide p (nextState s b) .entrance) := he.symm
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hrecv⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro he
    have hm : t ∈ canonicalFanFamily.fibre xm
        (some (.guide p (nextState s b) .entrance)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr he
    obtain ⟨ht,hrecv⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using ht,?_⟩
    exact (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.guide p (nextState s b) .entrance,hrecv,rfl,hpos _⟩

theorem lastLo_guide0_position : nbr (pos 7 1 0) xp = guidePos 0 := by decide

theorem lastLo_previous_position : nbr (pos 7 1 0) xm = pos 6 1 0 := by decide

/-- The final patched Lo row enters the first actual guide row over the full
canonical FAN-local stock. The source predecessor is the Lo/return cell at
`(6,1,0)`; the next guide cell remains vacant. -/
theorem return_guide_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos 6 1 0 ∈ occupied)
    (hfresh : guidePos 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨lastLoMove p s b,xp,(guidePos 0,guideTile p (nextState s b) 0)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · rw [lastLo_position]
    exact lastLo_guide0_position
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (entrance_receiver_iff S hstock hpos p s b t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hm : d = xm
    · subst d
      left
      rw [lastLo_position,lastLo_previous_position]
      exact hprev
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      have hx : d ≠ xp := by exact hd
      cases p <;> simp [lastLoMove,loMove,loTile,count,tile2,hm,hx]

end Tile.Construction.Passes.Fan.StationRoute



end

-- source: Tile.Construction.Passes.Fan.GuideCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.GuideCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ReturnLo

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.RouteOK

open Tile.Construction.Passes.Fan.StationRoute

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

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
        q ∈ Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b (output s b).1 ∨
          q ∈ Tile.Construction.Passes.Fan.Positions.excursionPositions (output s b) ∨
            q ∈ (Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p
                (output s b).1).dropLast := by
  simp only [prefixOccupied,mem_occupiedAfter_iff,List.map_append,List.mem_append]
  have hr : (readerPiece p s b).map Prod.fst =
      Tile.Construction.Passes.Fan.Positions.readerPositions b := rfl
  rw [hr,Tile.Construction.Passes.Fan.Positions.nativeStore_positions,
    Tile.Construction.Passes.Fan.Positions.excursion_positions,List.map_dropLast,
    Tile.Construction.Passes.Fan.Positions.nativeReturn_positions]
  tauto

theorem guide0_in_positions : guidePos 0 ∈
    Tile.Construction.Passes.Fan.Positions.guidePositions := by
  decide

theorem prev_in_prefix (p : Parity) (s : State) (b : Bool) :
    pos 6 1 0 ∈ prefixOccupied p s b := by
  rw [prefix_mem_iff]
  right; right; right; right
  have h : ∀ (q : Parity) (w : Bool),
      pos 6 1 0 ∈ (Tile.Construction.Passes.Fan.Positions.nativeReturnPositions q w).dropLast := by
    intro q w
    cases q <;> cases w <;> decide +kernel
  exact h p (output s b).1

theorem guide0_fresh_prefix (p : Parity) (s : State) (b : Bool) :
    guidePos 0 ∉ prefixOccupied p s b := by
  rw [prefix_mem_iff]
  intro h
  rcases h with hi | h
  · have hg : ∀ c : Bool, guidePos 0 ∉ readerInitial c := by
      intro c
      cases c <;> decide
    exact hg b hi
  · rcases h with hr | h
    · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.readerGuideDisjoint b))
        hr (List.mem_append_left _ guide0_in_positions)
    · rcases h with hs | h
      · exact (List.disjoint_left.mp
          (Tile.Construction.Passes.Fan.Positions.storeGuideDisjoint p b (output s b)))
          hs (List.mem_append_left _ guide0_in_positions)
      · rcases h with he | ht
        · exact (List.disjoint_left.mp
            (Tile.Construction.Passes.Fan.Positions.excursionGuideDisjoint (output s b)))
            he (List.mem_append_left _ guide0_in_positions)
        · have ht' : guidePos 0 ∈
              Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p (output s b).1 :=
            (List.dropLast_sublist _).subset ht
          exact (List.disjoint_left.mp
            (Tile.Construction.Passes.Fan.Positions.returnGuideDisjoint p (output s b).1))
            ht' (List.mem_append_left _ guide0_in_positions)

/-- The patched last Lo row checks the actual first guide placement over the
complete reader/store/excursion/return prefix. -/
theorem return_guide_prefix_localStep_proof (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (prefixOccupied p s b)
      ⟨lastLoMove p s b,xp,(guidePos 0,guideTile p (nextState s b) 0)⟩ := by
  exact return_guide_localStep S hstock hpos p s b _
    (prev_in_prefix p s b) (guide0_fresh_prefix p s b)

end Tile.Construction.Passes.Fan.GuideCompose



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.GuideCompose in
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
open Tile.Construction.Passes.Fan.StructuralReturn in
open Tile.Construction.Passes.Fan.StructuralExcursion in
open Tile.Construction.Passes.Fan.ReturnLo in
open Tile.Construction.Passes.Fan.StructuralGuide in
open Tile.Construction.Passes.Fan.RouteOK in
open Tile.Construction.Passes.Fan.StationRoute in
open Tile.Construction.Passes.Fan.RouteComposition in
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool),
    LocalStepOK S (canonicalIndex S.tileSet) (prefixOccupied p s b)
      ⟨lastLoMove p s b,xp,(guidePos 0,guideTile p (nextState s b) 0)⟩ :=
  @Tile.Construction.Passes.Fan.GuideCompose.return_guide_prefix_localStep_proof
end
