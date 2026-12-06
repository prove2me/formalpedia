-- Prove2me | solution 1 for Tile.Construction.Labels.ForeignIntakePrefix.same_word_q6_miss
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:48:03.054959+00:00
-- url     : https://prove2.me/submissions/7dfcea15-e190-4e0b-9125-9af9f62bdf3a

import Definitions.hex_5f.hex_cd.Def_Tile_Construction_Prefix_StationCellBounds
import Definitions.hex_f9.hex_8e.Def_Tile_Construction_Passes_Lift_TdnTailTraceGeometry
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
import Theorems.hex_73.hex_a5.Thm_Tile_Construction_Seed_Intake_q6_geom
import Mathlib.Tactic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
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
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Prelude
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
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
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Result
import Mathlib.Data.Finset.SDiff
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Logic.Function.Iterate
import Init.Data.List.BasicAux
import Init.Util
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Notation
import Mathlib.Order.SetNotation
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.System.IO
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Option.NAry
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem Covers.append {L M : List Pt} {S T : List (Pt × Pt)} (hL : Covers L S)
    (hM : Covers M T) : Covers (L ++ M) (S ++ T) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨bx, hbx, h⟩ := hL q hq
    exact ⟨bx, List.mem_append_left _ hbx, h⟩
  · obtain ⟨bx, hbx, h⟩ := hM q hq
    exact ⟨bx, List.mem_append_right _ hbx, h⟩

theorem covers_single (e : Pt) : Covers [e] [(e, e)] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨(e, e), List.mem_singleton_self _, inBox_self e⟩

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Passes.Tdn.KCells
section

set_option autoImplicit false

open Tile.Geometry

namespace Tile.Construction.Passes.Tdn.TDNPieceGenerated

end Tile.Construction.Passes.Tdn.TDNPieceGenerated

namespace Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Passes.Tdn.TDNKGenerated

open Tile.Geometry.Segments (polyline polyFrom pieceBoxes Covers covers_polyline InReg BoxIn InBox region_of_covers PointOff axisSegment)

namespace Corners

end Corners

theorem stationTurns_eq (p b : Bool) : Rule.stationTurns p b = Corners.stationTurns p b := rfl

theorem segTurns_eq (east : Bool) : Rule.segTurns east = Corners.segTurns east := rfl

/-- The station cells as the polyline of their corners. -/
theorem stationCells_corners (p b : Bool) :
    stationCells p b = polyline (Corners.stationTurns p b) := by
  rw [stationCells_poly, stationTurns_eq]

theorem prefixCells_corners (p : Bool) : prefixCells p = polyline Corners.prefixTurns := by
  cases p <;> rfl

theorem segCells_corners (p east : Bool) : segCells p east = polyline (Corners.segTurns east) := by
  rw [segCells_poly, segTurns_eq]

theorem headCells_corners (p : Bool) : headCells p = polyline Corners.headTurns := by
  cases p <;> rfl

end Tile.Construction.Passes.Tdn.KTables

namespace Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell cellPos)

open Tile.Construction.Passes.Tdn.KTables (stationCells prefixCells segCells headCells)

theorem pos_ext {p q : Position 3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) :
    p = q := by
  funext a; fin_cases a <;> assumption

theorem cAt_consumer (n k : ℕ) (c : Cell) :
    cAt (consumerBase n) (slot c k) =
      Tile.Construction.Passes.Tdn.TDNPieceGenerated.pos (c.1 - 32 * (k : ℤ) + 32 * (n : ℤ))
        (c.2.1 - 17) (c.2.2 + 7) := by
  apply pos_ext <;>
    simp [cAt, slot, consumerBase, Position.translate_apply,
      Tile.Construction.Passes.Tdn.TDNPieceGenerated.pos, cellPos] <;> ring

end Tile.Construction.Passes.Tdn.KPass



end

-- source: Tile.Construction.Passes.Tdn.KSep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.KSep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Geometry.Segments (pieceBoxes Covers covers_single InReg BoxIn region_of_covers ClipApart)

theorem mem_kinds (κ : Kind) : κ ∈ kinds := by
  cases κ with
  | st b => cases b <;> simp [kinds]
  | _ => simp [kinds]

theorem stationCells_covers_turns (p b : Bool) :
    Covers (stationCells p b) (pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.stationTurns
        p b)) := by
  rw [stationCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem prefixCells_covers_turns (p : Bool) :
    Covers (prefixCells p)
        (pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.prefixTurns) := by
  rw [prefixCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem segCells_covers_turns (p east : Bool) :
    Covers (segCells p east) (pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns
        east)) := by
  rw [segCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem headCells_covers_turns (p : Bool) :
    Covers (headCells p) (pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.headTurns) := by
  rw [headCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem kCells_covers (p : Bool) (κ : Kind) : Covers (kCells p κ) (kBoxes p κ) := by
  cases κ with
  | st b => exact stationCells_covers_turns p b
  | pre => exact prefixCells_covers_turns p
  | segE => exact segCells_covers_turns p true
  | segW => exact segCells_covers_turns p false
  | head => exact headCells_covers_turns p

theorem vCells_covers (p : Bool) (κ : Kind) : Covers (vCells p κ) (vBoxes p κ) := by
  cases κ with
  | st b => exact stationCells_covers_turns p b
  | pre => exact (prefixCells_covers_turns p).append (covers_single _)
  | segE => exact segCells_covers_turns p true
  | segW => exact segCells_covers_turns p false
  | head => exact (headCells_covers_turns p).append (covers_single _)

/-- The `x`/`y` region of the boxes of every piece, placed and needed-vacant. -/
theorem kv_boxIn : ∀ p ∈ [false, true], ∀ κ ∈ kinds,
    (∀ bx ∈ kBoxes p κ, BoxIn (-3) 32 (-1) 25 (-1000) 1000 bx) ∧
      (∀ bx ∈ vBoxes p κ, BoxIn (-3) 32 (-1) 25 (-1000) 1000 bx) := by
  decide +kernel

theorem bounds_true : ([false, true].all fun p => kinds.all fun κ =>
    boundsOK (kCells p κ) && boundsOK (vCells p κ)) = true := by
  simp only [List.all_eq_true, Bool.and_eq_true, boundsOK, decide_eq_true_eq]
  intro p hp κ hκ
  obtain ⟨h1, h2⟩ := kv_boxIn p hp κ hκ
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h := region_of_covers (kCells_covers p κ) h1 c hc
    unfold InReg at h
    omega
  · have h := region_of_covers (vCells_covers p κ) h2 c hc
    unfold InReg at h
    omega

theorem kCells_bounds (p : Bool) (κ : Kind) {c : Cell} (hc : c ∈ kCells p κ) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := bounds_true
  simp only [List.all_eq_true, Bool.and_eq_true, boundsOK, decide_eq_true_eq] at h
  exact (h p (by cases p <;> simp) κ (mem_kinds κ)).1 c hc

end Tile.Construction.Passes.Tdn.KSep

namespace Tile.Construction.Passes.Tdn.Chain

open Tile.Geometry

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero stationRunCells segRunCells fullCells)

open Tile.Construction.Passes.Tdn.KSep

/-- The stations of a row: the station with `k` symbols after it places the template of the
bit it reads at slot `k`. -/
theorem mem_stationRunCells {p : Bool} {u : Position 3} {q : Position 3} :
    ∀ (v : List Bool), q ∈ stationRunCells p u v →
      ∃ k < v.length, ∃ c ∈ stationCells p (v.getD (v.length - 1 - k) false),
        q = cAt u (slot c k)
  | [], h => by simp [stationRunCells] at h
  | x :: l, h => by
      simp only [stationRunCells, List.mem_append, List.mem_map] at h
      rcases h with ⟨c, hc, rfl⟩ | h
      · refine ⟨l.length, by simp, c, ?_, rfl⟩
        simpa using hc
      · obtain ⟨k, hk, c, hc, rfl⟩ := mem_stationRunCells l h
        refine ⟨k, by simp only [List.length_cons]; omega, c, ?_, rfl⟩
        have he : (x :: l).length - 1 - k = (l.length - 1 - k) + 1 := by
          simp only [List.length_cons]; omega
        rw [he, List.getD_cons_succ]
        exact hc

/-- The west segments of a row (state `false`): the segment of the station with `m` symbols
after it sits at slot `n - m`. -/
theorem mem_segRunCells_false {p : Bool} {u : Position 3} {n : ℕ} {q : Position 3} :
    ∀ (l : List Bool), q ∈ segRunCells p u n false l →
      ∃ m < l.length, ∃ c ∈ segCells p false, q = cAt u (slot c (n - m))
  | [], h => by simp [segRunCells] at h
  | _ :: l, h => by
      simp only [segRunCells, List.mem_append, List.mem_map] at h
      rcases h with ⟨c, hc, rfl⟩ | h
      · exact ⟨l.length, by simp, c, hc, rfl⟩
      · obtain ⟨m, hm, c, hc, rfl⟩ := mem_segRunCells_false l h
        exact ⟨m, by simp only [List.length_cons]; omega, c, hc, rfl⟩

/-- **Where the position schedule places** (row-free form of `placed_kind`): every position of
the pass over `b :: w` at `u` is a template cell of a piece at an admissible slot, a station
reading the row's bit at its slot. -/
theorem fullCells_kind {p b : Bool} {w : List Bool} {u : Position 3} {q : Position 3}
    (h : q ∈ fullCells p b w u) :
    ∃ κ k c, c ∈ kCells p κ ∧ PieceAt b w κ k ∧ q = cAt u (slot c k) := by
  simp only [fullCells, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨k, hk, c, hc, rfl⟩ := mem_stationRunCells (b :: w) h
    simp only [List.length_cons] at hk
    refine ⟨.st ((b :: w).getD (w.length - k) false), k, c, ?_, ⟨?_, ?_⟩, rfl⟩
    · have he : (b :: w).length - 1 - k = w.length - k := by
        simp only [List.length_cons]; omega
      rw [he] at hc
      exact hc
    · show k ≤ w.length
      omega
    · intro c' hc'
      cases hc'
      exact ⟨by omega, rfl⟩
  · simp only [List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨.pre, 0, c, hc, ⟨rfl, fun _ h => by cases h⟩, by rw [slot_zero]⟩
  · simp only [segRunCells, List.mem_append, List.mem_map] at h
    rcases h with ⟨c, hc, rfl⟩ | h
    · refine ⟨.segE, _, c, hc, ⟨?_, fun _ h => by cases h⟩, rfl⟩
      show _ = 0
      omega
    · obtain ⟨m, hm, c, hc, rfl⟩ := mem_segRunCells_false w h
      refine ⟨.segW, w.length - m, c, hc, ⟨?_, fun _ h => by cases h⟩, rfl⟩
      show 1 ≤ w.length - m ∧ w.length - m ≤ w.length
      omega
  · simp only [List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨.head, w.length, c, hc, ⟨rfl, fun _ h => by cases h⟩, rfl⟩

end Tile.Construction.Passes.Tdn.Chain



end

-- source: Tile.Construction.Prefix.Backwrite
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Backwrite

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- The bounds of every source segment. -/
theorem segBounds_of_mem {ab : Pt × Pt} (h : ab ∈ waypoints.zip waypoints.tail) :
    max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 ∧
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).1 ab.2.1 ≤ 8 ∧
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 ≤ 25 ∧
      -98 ≤ min (Tile.Geometry.Segments.firstStep ab.1 ab.2).1 ab.2.1 ∧
      ∀ c ∈ offCells, boxOff (Tile.Geometry.Segments.firstStep ab.1 ab.2) ab.2 c = true := by
  have h0 := profile_ok
  simp only [profile, Bool.and_eq_true, List.all_eq_true] at h0
  have hs := h0.1 ab h
  simp only [segBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  exact ⟨hs.1.1.1.1.1, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2⟩

/-- Every source segment lies at depth `z ≤ -3` or at height `y ≤ 12`, and at height
`y ≥ 1`. -/
theorem segLow_of_mem {ab : Pt × Pt} (h : ab ∈ waypoints.zip waypoints.tail) :
    (max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.2 ab.2.2.2 ≤ -3 ∨
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 ≤ 12) ∧
      1 ≤ min (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 := by
  have h0 := profile_ok
  simp only [profile, Bool.and_eq_true, List.all_eq_true] at h0
  have hs := h0.1 ab h
  simp only [segBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  exact hs.2

end Tile.Construction.Prefix.Backwrite



end

-- source: Tile.Construction.Passes.Lift.StationGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Station

/-- A station's cells are the reader prefix of its read bit followed by its suffix. -/
theorem positions_eq (b w tail trigger : Bool) :
    positions b w tail trigger = Tile.Checker.ReaderStock.readerPrefix b ++
        suffix b w tail trigger := by
  cases b <;>
  first
  | (simp only [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]; done)
  | rfl
  | (simp [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY]; done)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Chain.TdmBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TdmBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero stationRunCells segRunCells fullCells)

open Tile.Geometry.Segments (InReg region_of_covers)

theorem tdmLocal_cAt (w : List Bool) (u : Position 3) (c : Cell) :
    tdmLocal w u (cAt u c) = (c.1 + 32 * (w.length : ℤ), c.2.1, c.2.2) := by
  have h := tdmLocal_cAt_slot w u c 0
  rw [slot_zero] at h
  rw [h]; simp

theorem stationPart_eq_run (p : Bool) (u : Position 3) :
    ∀ (v : List Bool), stationPart p v u = stationRunCells p u v
  | [] => rfl
  | b :: w => by
      simp only [stationPart, sufStations, List.flatMap_cons, stationRunCells]
      congr 1
      exact stationPart_eq_run p u w

theorem segRun_false_eq (p : Bool) (u : Position 3) (n : ℕ) :
    ∀ (v : List Bool), v.length ≤ n →
      segRunCells p u n false v =
        (sufStations v).flatMap fun t =>
          (segCells p (decide (t.2 = n))).map fun c => cAt u (slot c (n - t.2))
  | [], _ => rfl
  | b :: w, h => by
      simp only [List.length_cons] at h
      have hd : decide (w.length = n) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [segRunCells, sufStations, List.flatMap_cons, hd]
      rw [segRun_false_eq p u n w (by omega)]

theorem segPart_eq_run (p b : Bool) (w : List Bool) (u : Position 3) :
    segPart p w (b :: w) u = segRunCells p u w.length true (b :: w) := by
  simp only [segPart, sufStations, List.flatMap_cons, segRunCells, decide_true]
  rw [segRun_false_eq p u w.length w le_rfl]

/-- **The TDM position schedule is the `TDN` position schedule** `fullCells`
(`Tile.Construction.Passes.Tdn.KCells`), placement for placement. -/
theorem tdmSched_eq_fullCells (p b : Bool) (w : List Bool) (u : Position 3) :
    tdmSched p b w u = fullCells p b w u := by
  simp only [tdmSched, fullCells, prefixPart, headPart, stationPart_eq_run, segPart_eq_run]

end Tile.Construction.Chain.TdmBox



end

-- source: Tile.Construction.Passes.Lift.SemanticGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry

/-- Source ordinary station geometry, for all read/write pairs. -/
theorem ordinary_geometry (b w : Bool) :
    positions b w false false = Tile.Construction.Prefix.Q6serGen.qgeom
      (if b then if w then 1 else 2 else if w then 3 else 0) := by
  cases b <;> cases w <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- Copying tail station geometry includes the double store and marker. -/
theorem tail_geometry (b : Bool) :
    positions b b true false = Tile.Construction.Prefix.Q6serGen.qgeom (if b then 6 else 5) := by
  cases b <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- The single trigger geometry inserts the source BACKWRITE polyline. -/
theorem trigger_geometry :
    positions false false false true = Tile.Construction.Prefix.Q6serGen.qgeom 4 := by
  first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Prefix.StationCellBounds
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationCellBounds

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.PathGeometry (firstStep axisSegment_inHalfBox polyline_drop_one_eq_pairSegments)

theorem fits_pos {x y z : ℤ} (h : Fits x y z) : CellFits (pos x y z) := h

theorem fits_northShift {y a b c : ℤ} (h : Fits a (b + if y ≤ b then 1 else 0) c) :
    CellFits (Tile.Construction.Prefix.StationShift.northShift y (pos a b c)) := h

theorem fits_point {q : Pt} (h : Fits q.1 q.2.1 q.2.2) : CellFits (pos q.1 q.2.1 q.2.2) :=
  fits_pos h

theorem allFits_append {A B : List (Position 3)} (hA : AllFits A) (hB : AllFits B) :
    AllFits (A ++ B) := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hA u hu
  · exact hB u hu

theorem allFits_ite {c : Prop} [Decidable c] {A : List (Position 3)} (hA : AllFits A) :
    AllFits (if c then A else []) := by
  split
  · exact hA
  · intro u hu
    simp at hu

theorem allFits_singleton {u : Position 3} (h : CellFits u) : AllFits [u] := by
  intro v hv
  rw [List.mem_singleton] at hv
  subst hv
  exact h

/-- A cell of a half-open source segment fits when the box from its first step to its end does. -/
theorem fits_of_segment {a b q : Pt} (hq : q ∈ Tile.Construction.Prefix.Guide.axisSegment a b)
    (h : boxFitsB (firstStep a b) b = true) : Fits q.1 q.2.1 q.2.2 := by
  have hr := axisSegment_inHalfBox a b q hq
  simp only [Tile.Construction.Prefix.PathGeometry.InBox, Tile.Geometry.Segments.InBox] at hr
  simp only [boxFitsB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  generalize firstStep a b = f at hr h
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩ := hr
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold Fits
  refine ⟨by omega, by omega, by omega, fun ha hb => ?_, fun ha => ?_, fun ha hb hc hd => ?_, ?_⟩
  · rcases h3 with (h3 | h3) | ⟨h3, h3'⟩ <;> omega
  · rcases h4 with h4 | h4 <;> omega
  · rcases h5 with (((h5 | h5) | h5) | h5) | ⟨⟨h5, h5'⟩, h5''⟩ <;> omega
  · rintro ⟨hy, hz⟩
    rcases h6 with ((h6 | h6) | h6) | h6 <;> omega

/-- The guide cells after LO are the half-open segments of its source corners. -/
theorem guide_points_fit (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints) :
    Fits q.1 q.2.1 q.2.2 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.PathGeometry.guideCorners.zip
      Tile.Construction.Prefix.PathGeometry.guideCorners.tail, boxFitsB (firstStep ab.1 ab.2) ab.2 =
          true := by
    decide
  have hg : Tile.Construction.Prefix.Guide.guidePoints = (7, 1, 0) ::
      Tile.Construction.Prefix.Guide.guidePoints.drop 1 := rfl
  rw [hg, List.mem_cons] at hq
  rcases hq with rfl | hq
  · change Fits 7 1 0
    unfold Fits
    omega
  · have hd : Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
        (Tile.Construction.Prefix.PathGeometry.guideCorners.zip
          Tile.Construction.Prefix.PathGeometry.guideCorners.tail).flatMap
            (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) :=
      polyline_drop_one_eq_pairSegments Tile.Construction.Prefix.PathGeometry.guideCorners
    rw [hd] at hq
    obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
    exact fits_of_segment hq (hb ab hab)

/-- The marker cells are the half-open segments of its source corners after LO. -/
theorem marker_points_fit (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) :
    Fits q.1 q.2.1 q.2.2 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.PathGeometry.markerCorners.zip
      Tile.Construction.Prefix.PathGeometry.markerCorners.tail,
      boxFitsB (firstStep ab.1 ab.2) ab.2 = true := by
    decide
  have hm : Tile.Construction.Prefix.Tail.markerPoints =
      (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
        Tile.Construction.Prefix.PathGeometry.markerCorners.tail).flatMap
          (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
    rw [← polyline_drop_one_eq_pairSegments]
    rfl
  rw [hm] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  exact fits_of_segment hq (hb ab hab)

/-- The eight BACKWRITE pieces are the half-open segments of the 79 source waypoints. -/
theorem backwrite_segments :
    Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  unfold Tile.Construction.Prefix.Backwrite.backwritePoints
  simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
    Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
    Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
    Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
    Tile.Construction.Prefix.Backwrite.part, polyline_drop_one_eq_pairSegments]
  simp only [← List.flatMap_append]
  congr 1

/-- The BACKWRITE cells fit, by the bounds of the source segments. -/
theorem backwrite_points_fit (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    Fits q.1 q.2.1 q.2.2 := by
  rw [backwrite_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  simp only [Tile.Construction.Prefix.PathGeometry.InBox, Tile.Geometry.Segments.InBox,
    Tile.Construction.Prefix.PathGeometry.firstStep] at hr
  obtain ⟨hneg, -, hy25, -, -⟩ := Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab
  obtain ⟨hlow, hy1⟩ := Tile.Construction.Prefix.Backwrite.segLow_of_mem hab
  generalize Tile.Geometry.Segments.firstStep ab.1 ab.2 = f at hr hneg hy25 hlow hy1
  obtain ⟨hx0, hx1, hy0, hy1', hz0, hz1⟩ := hr
  unfold Fits
  rcases hlow with hl | hl <;> omega

theorem reader_fits (b : Bool) :
    AllFits (([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
          (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b)) := by
  intro u hu
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
  cases b <;>
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Tile.Construction.Prefix.PrefixStructuralReader.readerPos,
        Tile.Construction.Prefix.PrefixStructuralReader.branchY, Bool.false_eq_true,
      ↓reduceIte] <;>
    exact fits_pos (by unfold Fits; omega)

/-- A native store cell after the north shift. -/
theorem rawStore_fits (b w : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.rawStore b w) :
    CellFits (Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w) q) := by
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.rawStore, List.mem_append,
      List.mem_cons, List.mem_map,
    List.mem_finRange, true_and, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals apply fits_northShift
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · have hi := i.isLt
    cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Tile.Construction.Prefix.Store.northRunCount, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
      unfold Fits <;> (try split_ifs) <;> omega
  all_goals
    cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
      unfold Fits <;> omega

theorem store_fits (b w : Bool) : AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.store b
    w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.store, List.mem_flatMap] at hu
  obtain ⟨q, hq, hu⟩ := hu
  have hraw := rawStore_fits b w q hq
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · apply fits_pos
      cases w <;>
        simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
        unfold Fits <;> omega
    · exact hraw
  · simp only [List.mem_singleton] at hu
    subst hu
    exact hraw

/-- An entry of a run `List.range n` read as integers lies in `[0, n)`. -/
theorem castRange_bound {n : ℕ} {k : ℤ} (h : k ∈ ((List.range n : List ℕ) : List ℤ)) :
    0 ≤ k ∧ k < n := by
  simp only [List.mem_flatMap, List.bind_eq_flatMap, List.pure_def, List.mem_singleton,
    List.mem_range] at h
  obtain ⟨a, ha, rfl⟩ := h
  omega

/-- A point of the odd native return. -/
theorem oddReturn_fits (w : Bool) (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.NativeReturn.oddReturnPoints w) :
    Fits q.1 (q.2.1 + if Tile.Construction.Prefix.Store.sourceStoreY w ≤ q.2.1 then 1 else 0)
        q.2.2 := by
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl
  unfold Tile.Construction.Prefix.NativeReturn.oddReturnPoints at hq
  generalize Tile.Construction.Prefix.Store.sourceStoreY w = Y at hq hY ⊢
  simp only [List.mem_append] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> unfold Fits <;> split_ifs <;>
      omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := castRange_bound hk
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · simp only [List.mem_singleton] at hq
    subst hq
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := castRange_bound hk
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> unfold Fits <;> split_ifs <;> omega

theorem returning_fits (w : Bool) :
    AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.returning w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.returning, List.mem_flatMap,
      List.mem_finRange, true_and] at hu
  obtain ⟨i, hu⟩ := hu
  have hq : Tile.Construction.Prefix.NativeReturn.returnPoint true w i ∈
      Tile.Construction.Prefix.NativeReturn.oddReturnPoints w :=
    List.getElem_mem i.isLt
  have hfit := oddReturn_fits w _ hq
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact fits_northShift hfit
    · apply fits_pos
      cases w <;>
        simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
        unfold Fits <;> omega
  · simp only [List.mem_singleton] at hu
    subst hu
    exact fits_northShift hfit

/-- A point of the double store at height `y`. -/
theorem double_point (y : ℤ) (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.doublePoints y) :
    2 ≤ q.1 ∧ q.1 ≤ 4 ∧ q.2.1 = y ∧ -14 ≤ q.2.2 ∧ q.2.2 ≤ -1 := by
  simp only [Tile.Construction.Prefix.Tail.doublePoints, List.mem_append, List.mem_cons,
      List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at hq
  rcases hq with ((((⟨k, hk, rfl⟩ | (rfl | rfl)) | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) <;>
    dsimp only <;> refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> omega

theorem double_fits (w : Bool) : AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.double
    w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.double, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  have hq : Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i ∈
      Tile.Construction.Prefix.Tail.doublePoints (Tile.Construction.Prefix.Store.sourceStoreY w +
          1) :=
    List.getElem_mem _
  obtain ⟨h1, h2, h3, h4, h5⟩ := double_point _ _ hq
  apply fits_point
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl
  generalize Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i = q
    at h1 h2 h3 h4 h5 ⊢
  generalize Tile.Construction.Prefix.Store.sourceStoreY w = Y at h3 hY
  unfold Fits
  omega

theorem marker_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.marker := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.marker, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (marker_points_fit _ (List.getElem_mem _))

theorem backwrite_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.backwrite := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.backwrite, List.mem_map,
      List.mem_finRange, true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (backwrite_points_fit _ (List.getElem_mem _))

theorem guide_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.guide := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.guide, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (guide_points_fit _ (List.getElem_mem _))

/-- **Every cell of an odd station fits.** -/
theorem positions_fits (b w tail trigger : Bool) :
    AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trigger) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  refine allFits_append (allFits_append (allFits_append (allFits_append (allFits_append
    (allFits_append (allFits_append (allFits_append (reader_fits b) (store_fits b w))
    (allFits_ite (double_fits w))) (returning_fits w)) (allFits_singleton ?_))
    (allFits_ite marker_fits)) (allFits_ite backwrite_fits)) guide_fits)
    (allFits_singleton (fits_pos (by unfold Fits; omega)))
  apply fits_northShift
  cases w <;>
    simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
    unfold Fits <;> omega

/-- **Every cell of the seven odd station geometries fits.** -/
theorem qgeom_fits {g : ℕ} (hg : g < 7) : AllFits (Q6serGen.qgeom g) := by
  have h7 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by omega
  rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false false false false =
        Q6serGen.qgeom 0 := ordinary_geometry false false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true true false false =
        Q6serGen.qgeom 1 := ordinary_geometry true true
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true false false false =
        Q6serGen.qgeom 2 := ordinary_geometry true false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false true false false =
        Q6serGen.qgeom 3 := ordinary_geometry false true
    rw [← h]; exact positions_fits _ _ _ _
  · rw [← trigger_geometry]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false false true false =
        Q6serGen.qgeom 5 := tail_geometry false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true true true false =
        Q6serGen.qgeom 6 := tail_geometry true
    rw [← h]; exact positions_fits _ _ _ _

/-- The coordinate facts of a cell of an odd station geometry. -/
theorem qgeom_cell {g : ℕ} (hg : g < 7) {u : Position 3} (hu : u ∈ Q6serGen.qgeom g) :
    Fits (u 0) (u 1) (u 2) :=
  qgeom_fits hg u hu

end Tile.Construction.Prefix.StationCellBounds



end

-- source: Tile.Construction.Chain.TableEqsLiftPass
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TableEqsLiftPass

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Tdn.KTables (stationCells prefixCells segCells headCells)

open Tile.Construction.Chain.LiftOutBox (sx liftSt liftPre liftSegE liftSegW liftHead liftPass stations route outPre outSegE outSegW outHead outRoute)

open Tile.Construction.Chain.TableEqsLift

open Tile.Construction.Chain.TdmBox (sufStations sufStations_lt tdmSched tdmLocal stationPart prefixPart segPart headPart tdmLocal_cAt_slot tdmLocal_cAt)

theorem sx_apply (d : ℤ) (c : C) : sx d c = (c.1 + d, c.2.1, c.2.2) := rfl

theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- **The TDM pass in its leg frame is the TDN pieces assembled** like `uPass`. -/
theorem tdm_local_eq (p b : Bool) (w : List Bool) (u : Position 3) :
    (tdmSched p b w u).map (tdmLocal w u) =
      stationsOf (stationCells p) w.length (b :: w) ++ sxL (32 * (w.length : ℤ)) (prefixCells p) ++
        segsOf (segCells p) w.length (b :: w) ++ headCells p := by
  unfold tdmSched
  rw [List.map_append, List.map_append, List.map_append]
  congr 1
  · congr 1
    · congr 1
      · unfold stationPart stationsOf
        rw [List.map_flatMap]
        congr 1
        funext t
        try beta_reduce
        rw [List.map_map]
        unfold sxL
        congr 1
        funext c
        change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u
          (Tile.Construction.Passes.Tdn.KPass.slot c t.2)) = _
        rw [tdmLocal_cAt_slot, sx_apply]
        congr 1
        ring
      · unfold prefixPart sxL
        rw [List.map_map]
        congr 1
        funext c
        change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u c) = _
        rw [tdmLocal_cAt, sx_apply]
    · unfold segPart segsOf
      rw [List.map_flatMap]
      apply flatMap_congr_mem
      intro t ht
      try beta_reduce
      have hlt := sufStations_lt _ t ht
      simp only [List.length_cons] at hlt
      rw [List.map_map]
      unfold sxL
      congr 1
      funext c
      change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u
        (Tile.Construction.Passes.Tdn.KPass.slot c (w.length - t.2))) = _
      rw [tdmLocal_cAt_slot, sx_apply]
      have hc : ((w.length - t.2 : ℕ) : ℤ) = (w.length : ℤ) - t.2 := by omega
      rw [hc]
      congr 1
      ring
  · unfold headPart
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (headCells p)]
    congr 1
    funext c
    change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u
      (Tile.Construction.Passes.Tdn.KPass.slot c w.length)) = c
    rw [tdmLocal_cAt_slot]
    change (c.1 - 32 * (w.length : ℤ) + 32 * (w.length : ℤ), c.2.1, c.2.2) = c
    rw [sub_add_cancel]

end Tile.Construction.Chain.TableEqsLiftPass



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.ServiceModel
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Intake.Lane
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Lane

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 SpatialOwner)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

variable {SL : Type} [DecidableEq SL]

section Cube

/-- **Bounds of every even Q6SER station geometry cell** (seven constant
geometries, one kernel check each). -/
theorem evenGeom_bounds : ∀ (g : ℕ), ∀ q ∈ Tile.Construction.Prefix.Q6serGenEven.qgeom g,
    -98 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 26 ∧ -16 ≤ q 2 ∧ q 2 ≤ 7
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | _ + 7 => by intro q hq; simp [Tile.Construction.Prefix.Q6serGenEven.qgeom] at hq

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

end Cube

end

end Tile.Construction.Intake.Lane

namespace Tile.Construction.Intake.Lane

end Tile.Construction.Intake.Lane



end

-- source: Tile.Construction.Model.ServiceSeam
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceSeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.KSep

open Tile.Construction.Passes.Tdn.Chain

open Tile.Construction.Chain.Chain (cp)

open Tile.Construction.Probe.RowReset (posCell)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM.R5Service (Edge)

/-- **Odd Q6SER**: a station's geometry is one of the seven and reads its bit. -/
theorem geo_odd (s : Tile.Construction.Prefix.Q6serGen.QState) : ∀ b,
    Tile.Construction.Prefix.Q6serGen.qgeoOf s b < 7 ∧
        geoBit (Tile.Construction.Prefix.Q6serGen.qgeoOf s b) = b := by
  cases s <;> intro b <;> cases b <;> decide

/-- Geometry extents used by the check: `y ≥ -1`. The odd geometries are the source station
cells (`Tile.Construction.Prefix.StationCellBounds.qgeom_cell`); the even ones are bounded by
`Tile.Construction.Intake.Lane.evenGeom_bounds`. -/
theorem qGeo_low (odd : Bool) {g : ℕ} (hg : g < 7) {q : Cell} (hq : q ∈ qGeo odd g) :
    -1 ≤ q.2.1 := by
  unfold qGeo at hq
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu
    exact (Tile.Construction.Intake.Lane.evenGeom_bounds g u hu).2.2.1
  · simp only [↓reduceIte] at hu
    exact (Tile.Construction.Prefix.StationCellBounds.qgeom_cell hg hu).1

theorem canMeet_sound (n k j : ℕ) (κ : Kind) (g : ℕ) (hk : slotOK n k κ) (hj : j ≤ n)
    (hbit : ∀ b, κ = .st b → k + j = n → geoBit g = b) :
    canMeet κ g ((n : ℤ) - k - j) = true := by
  cases κ with
  | st b =>
      simp only [canMeet, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
      by_cases h : k + j = n
      · right; exact hbit b rfl h
      · left; omega
  | pre => simp only [slotOK] at hk; simp only [canMeet, Bool.and_true, decide_eq_true_eq]; omega
  | segE => simp only [slotOK] at hk; simp only [canMeet, Bool.and_true, decide_eq_true_eq]; omega
  | segW => simp [canMeet]
  | head => simp only [slotOK] at hk; simp only [canMeet, Bool.and_true, decide_eq_true_eq]; omega

theorem seamOK_true : seamOK = true := by
  decide +kernel

/-- The consumer-frame coordinates of a TDN cell. -/
theorem cAt_consumer_coords (n k : ℕ) (c : Cell) :
    cAt (consumerBase n) (slot c k) 0 = c.1 - 32 * (k : ℤ) + 32 * (n : ℤ) ∧
    cAt (consumerBase n) (slot c k) 1 = c.2.1 - 17 ∧
    cAt (consumerBase n) (slot c k) 2 = c.2.2 + 7 := by
  rw [cAt_consumer]
  simp [pos]

theorem cp_coords (j : ℤ) (q : Cell) :
    cp j q 0 = 32 * j + q.1 ∧ cp j q 1 = q.2.1 ∧ cp j q 2 = q.2.2 := by
  simp [cp, Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
      Tile.Construction.Chain.Chain.col,
    Tile.Checker.TreeStock.pos]

/-- **The seam in the consumer frame, per delivery** (all `n`, all words): a
TDN cell of parity `p` at slot `k` and a cell of the Q6SER of parity `!p` at
column `j ≤ n` differ, when the station at slot `k` and the station at column
`j = n - k` read the same bit. -/
theorem seam_frame (p : Bool) (κ : Kind) {c : Cell} (hc : c ∈ kCells p κ) (n k : ℕ)
    (hk : slotOK n k κ) {g : ℕ} (hg : g < 7) {q : Cell} (hq : q ∈ qGeo (!p) g) (j : ℕ)
    (hj : j ≤ n) (hbit : ∀ b, κ = .st b → k + j = n → geoBit g = b)
    (heq : cAt (consumerBase n) (slot c k) = cp j q) : False := by
  obtain ⟨hx0, hy0, hz0⟩ := cAt_consumer_coords n k c
  obtain ⟨hx1, hy1, hz1⟩ := cp_coords j q
  have hx : c.1 - 32 * (k : ℤ) + 32 * (n : ℤ) = 32 * (j : ℤ) + q.1 := by
    rw [← hx0, ← hx1, heq]
  have hy : c.2.1 - 17 = q.2.1 := by rw [← hy0, ← hy1, heq]
  have hz : c.2.2 + 7 = q.2.2 := by rw [← hz0, ← hz1, heq]
  obtain ⟨-, -, -, hcy⟩ := kCells_bounds p κ hc
  have hqy := qGeo_low (!p) hg hq
  have hcan := canMeet_sound n k j κ g hk hj hbit
  have hΔ : (q.1 - c.1) / 32 = (n : ℤ) - k - j := by omega
  have hm : (q.1 - c.1) % 32 = 0 := by omega
  have h := seamOK_true
  simp only [seamOK, List.all_eq_true, List.mem_filter, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  have h1 := h p (by cases p <;> simp) κ (mem_kinds κ) g (List.mem_range.mpr hg) c
    ⟨hc, by omega⟩ q ⟨hq, by omega⟩
  simp only [pairHit, hΔ, hcan, hm, Bool.and_true, decide_true,
    decide_eq_false_iff_not] at h1
  exact h1 ⟨by omega, by omega⟩

/-- The bit a TDN piece at slot `k` of row `b :: w` copies (`BitAt`) is bit
`|w| - k` of the row. -/
theorem bitAt_getD {b : Bool} {w : List Bool} {k : ℕ} {c : Bool} (h : BitAt b w k c) :
    (b :: w).getD (w.length - k) false = c :=
  h.2

end Tile.Construction.Model.ServiceSeam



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

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Lift.TdnTailStation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailStation

/-- The structural station follows precisely the old table's ordered cells.
The two Boolean parameters choose local geometry, not a stock or control
state census.  This is the local bridge for an arbitrary-word pass. -/
theorem station_cells (p b : Bool) :
    (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.stationCells p b := by
  cases p <;> cases b <;> decide +kernel

end Tile.Construction.Passes.Lift.TdnTailStation



end

-- source: Tile.Construction.Passes.Lift.TdnTailRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailRoute

/-- The legacy prefix includes precisely the typed tail and its fork. -/
theorem prefix_cells (p : Bool) :
    Tile.Construction.Passes.Tdn.RouteJ.TR.map (fun m =>
        Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.prefixCells p := by
  cases p <;> decide

/-- A legacy return segment is the typed lower path followed by the west
chain and fork, in the same order. -/
theorem segment_cells (p first : Bool) :
    (Tile.Construction.Passes.Tdn.RouteJ.LoR first ++ Tile.Construction.Passes.Tdn.RouteJ.WR).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.segCells p first := by
  cases p <;> cases first <;> decide

/-- Both head lists include the final gate but exclude the next LU. -/
theorem head_cells (p : Bool) :
    Tile.Construction.Passes.Tdn.RouteJ.HR.map (fun m =>
        Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.headCells p := by
  cases p <;> decide

end Tile.Construction.Passes.Lift.TdnTailRoute



end

-- source: Tile.Construction.Passes.Lift.TdnTailRouteOrder
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailRouteOrder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Annotation retains the complete ordered position list. -/
theorem annotated_cells (pr : Tile.Construction.Model.Scale.Pt)
    (ms : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR) :
    (Tile.Construction.Passes.Tdn.RouteJ.annotateR pr ms).map
        Tile.Construction.Passes.Tdn.RouteJ.EntR.c = ms.map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  induction ms generalizing pr with
  | nil => rfl
  | cons m ms ih => simp only [Tile.Construction.Passes.Tdn.RouteJ.annotateR, List.map_cons, ih]

/-- A block shifted along the row has the shifted list of source cells. -/
theorem block_cells {L : Type} (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
    PhysicalTile 3 L)
    (x : ℤ) (es : List Tile.Construction.Passes.Tdn.RouteJ.EntR) :
    (es.map (Tile.Construction.Passes.Tdn.RouteJ.mvS M (x, 0, 0))).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Chain.TableEqsLift.sxL x (es.map
          Tile.Construction.Passes.Tdn.RouteJ.EntR.c) := by
  simp only [List.map_map, Tile.Construction.Chain.TableEqsLift.sxL]
  apply List.map_congr_left
  intro e he
  change (e.c.1 + x, e.c.2.1 + 0, e.c.2.2 + 0) =
    (e.c.1 + x, e.c.2.1, e.c.2.2)
  simp only [add_zero]

/-- Suffix lengths, in source station order, are the descending range. -/
theorem suffix_indices (w : List Bool) :
    (Tile.Construction.Chain.TdmBox.sufStations w).map Prod.snd =
        (List.range w.length).reverse := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [Tile.Construction.Chain.TdmBox.sufStations, List.map_cons, List.length_cons,
        List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ih]

/-- The segments over a word, read in source station order, are the segments over the
descending suffix lengths. -/
theorem segsOf_range (Q : Bool → List (ℤ × ℤ × ℤ)) (n : ℕ) (v : List Bool) :
    Tile.Construction.Chain.TableEqsLiftPass.segsOf Q n v =
      (List.range v.length).reverse.flatMap fun k : ℕ =>
        Tile.Construction.Chain.TableEqsLift.sxL (32 * (k : ℤ)) (Q (decide (k = n))) := by
  unfold Tile.Construction.Chain.TableEqsLiftPass.segsOf
  rw [← suffix_indices v, List.flatMap_map]

/-- Exact ordered route cells, in the station frame with the first station
at x=0.  Prefix and head include their forks/gate, but never the next LU. -/
theorem route_cells {L : Type} (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
    PhysicalTile 3 L)
    (p b : Bool) (w : List Bool) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody M (w.length + 1)).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Chain.TableEqsLift.sxL (32 * (w.length : ℤ))
          (Tile.Construction.Passes.Tdn.KTables.prefixCells p) ++
      Tile.Construction.Chain.TableEqsLiftPass.segsOf (Tile.Construction.Passes.Tdn.KTables.segCells
          p) w.length (b :: w) ++
      Tile.Construction.Passes.Tdn.KTables.headCells p := by
  have hT : Tile.Construction.Passes.Tdn.RouteJ.eT.map Tile.Construction.Passes.Tdn.RouteJ.EntR.c =
      Tile.Construction.Passes.Tdn.KTables.prefixCells p :=
    (annotated_cells _ _).trans (Tile.Construction.Passes.Lift.TdnTailRoute.prefix_cells p)
  have hH : Tile.Construction.Passes.Tdn.RouteJ.eH.map Tile.Construction.Passes.Tdn.RouteJ.EntR.c =
      Tile.Construction.Passes.Tdn.KTables.headCells p :=
    (annotated_cells _ _).trans (Tile.Construction.Passes.Lift.TdnTailRoute.head_cells p)
  have hS (first : Bool) : (Tile.Construction.Passes.Tdn.RouteJ.eLo
      first ++ Tile.Construction.Passes.Tdn.RouteJ.eW).map
      Tile.Construction.Passes.Tdn.RouteJ.EntR.c =
      Tile.Construction.Passes.Tdn.KTables.segCells p first := by
    unfold Tile.Construction.Passes.Tdn.RouteJ.eLo Tile.Construction.Passes.Tdn.RouteJ.eW
    rw [List.map_append, annotated_cells, annotated_cells, ← List.map_append]
    exact Tile.Construction.Passes.Lift.TdnTailRoute.segment_cells p first
  have hseg : (Tile.Construction.Passes.Tdn.RouteJ.segG Tile.Construction.Passes.Tdn.RouteJ.eLo
      Tile.Construction.Passes.Tdn.RouteJ.eW M (w.length + 1) (w.length + 1)).map
      (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
        Tile.Construction.Chain.TableEqsLiftPass.segsOf
            (Tile.Construction.Passes.Tdn.KTables.segCells p) w.length (b :: w) := by
    unfold Tile.Construction.Passes.Tdn.RouteJ.segG
    rw [List.map_flatMap, segsOf_range]
    simp only [List.length_cons, Tile.Construction.Passes.Tdn.RouteJ.sh32, block_cells, hS,
        Nat.add_right_cancel_iff]
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.map_append,
      Tile.Construction.Passes.Tdn.RouteJ.sh32]
  rw [block_cells, hT, block_cells, hH, hseg]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_zero,
    Tile.Construction.Chain.TableEqsLift.sxL]
  have hzero : Tile.Construction.Chain.LiftOutBox.sx 0 = id := by
    funext c
    change (c.1 + 0, c.2.1, c.2.2) = c
    simp only [add_zero]
  rw [hzero, List.map_id]
  exact (List.append_assoc _ _ _).symm

end Tile.Construction.Passes.Lift.TdnTailRouteOrder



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

-- source: Tile.Construction.Passes.Lift.TdnTailTraceGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailTraceGeometry

open Tile.ATAM Tile.Geometry

/-- The TDN position schedule has this exact ordered local geometry, independently of
the base. (The numeric pass `fullSched` places these positions:
`original_cells`, module `R5TdnNumericBridge`.) -/
theorem fullCells_local (p b : Bool) (w : List Bool) (u : Position 3) :
    (Tile.Construction.Passes.Tdn.KPass.fullCells p b w u).map
        (Tile.Construction.Chain.TdnBox.legLocal w u) = cells p b w := by
  rw [← Tile.Construction.Chain.TdmBox.tdmSched_eq_fullCells]
  exact Tile.Construction.Chain.TableEqsLiftPass.tdm_local_eq p b w u

end Tile.Construction.Passes.Lift.TdnTailTraceGeometry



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

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- The source station origin of column `j` is `32 j` east of the first station. -/
theorem q6_station_coords (L j : ℕ) (hj : j < L) (p : Position 3) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 0 =
        p 0 + 32 * j ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 1 =
        p 1 ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 2 =
        p 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = j + 1 + k := ⟨L - j - 1, by omega⟩
  have e1 : j + 1 + k - 1 = j + k := by omega
  have e2 : j + k - j = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp [Tile.Construction.Prefix.PrefixReader.q6serDriver, Tile.Checker.TreeStock.pos] <;> ring

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem at_inj (n : ℕ) (D : Position 3) {w w' : Tile.Construction.Model.Scale.Pt}
    (h : at_ n D w = at_ n D w') :
    w = w' := by
  rw [← Tile.Construction.Model.ServiceModel.centred_at n D w, h,
      Tile.Construction.Model.ServiceModel.centred_at]

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
        context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      Tile.Construction.Intake.Lane.lanePt
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  rfl

end

end Tile.Construction.Intake.Bands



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

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at at_inj)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem rotSide_inj (k : Fin 4) {u v : Tile.Construction.Model.Scale.Pt}
    (h : rotSide k u = rotSide k v) : u = v := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  fin_cases k <;> simp [rotSide] at h ⊢ <;> omega

/-- The context's lane placement is injective. -/
theorem place_inj (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q = q' := by
  rw [place_eq_at, place_eq_at] at h
  have h' := rotSide_inj _ (at_inj _ _ h)
  simp only [Prod.mk.injEq] at h'
  funext i
  fin_cases i
  · show q 0 = q' 0; omega
  · show q 1 = q' 1; omega
  · show q 2 = q' 2; omega

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Intake.DeliveryGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame HandoffTarget)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz)

open Tile.Construction.Model.ServiceInstallLayout (sideStep destination incoming opp exitSide)

variable {code : CanonicalTargetCode 2}

/-- **LanePlace.** The first native frame of a receiver context places every local point at its
lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (incoming c.receiver c.side) v 0
  rw [show Position.translate v (0 : Position 3) = v from add_zero v] at h
  show Position.translate (c.place 0) _ = Tile.Construction.Intake.Lane.laneCell _ _ v
  rw [h]
  show c.place 0 + _ = Tile.Construction.Family.FamNativeIntake.laneRot _ v + c.place 0
  rw [add_comm]
  rfl

variable {hcode : code.Valid} {hseed : code.seed.length = 1}

end Tile.Construction.Intake.DeliveryGeometry



end

-- source: Tile.Construction.Labels.ForeignIntakeDisjoint
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The source column has its exact suffix index in the native station list. -/
theorem suffix_at (v : List Bool) (k : Nat) (hk : k < v.length) :
    ∃ m, (v[k]'hk,m) ∈ Tile.Construction.Chain.TdmBox.sufStations v ∧ k+m+1=v.length := by
  induction v generalizing k with
  | nil => simp at hk
  | cons b v ih =>
    cases k with
    | zero => exact ⟨v.length,by simp [Tile.Construction.Chain.TdmBox.sufStations],by simp⟩
    | succ k =>
      obtain ⟨m,hm,hlen⟩ := ih k (by simp only [List.length_cons] at hk; omega)
      exact ⟨m,List.mem_cons_of_mem _ hm,by simp only [List.length_cons]; omega⟩

/-- A positioned structural TDN station belongs to the original ordered
station geometry. The source bit and its column are retained exactly. -/
theorem tdn_station_cells (word : WordVersion) (j : Fin 12) (p b : Bool) (w : List Bool)
    (hw : word.bits=b::w) (column : Fin word.bits.length) (turn : Fin 4) (mv : StringMove)
    (hm : mv ∈ (SourcePiece.tdnStation
      word j p column).moves turn) :
    Tile.Construction.Passes.Out.OutgoingFrames.ptOf mv.1 ∈
        Tile.Construction.Passes.Lift.TdnTailTraceGeometry.cells p b w := by
  rcases word with ⟨sender,anchor,job,version,bits⟩
  dsimp only at hw
  subst bits
  unfold SourcePiece.moves at hm
  obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
  unfold shiftMoves at hm
  obtain ⟨loc,hl,heLoc⟩ := List.mem_map.mp hm
  have hpos := (congrArg Prod.fst he).symm.trans (congrArg Prod.fst heLoc).symm
  rw [hpos]
  have hc : Tile.Construction.Passes.Lift.Lift1J.P3 loc.1 ∈
      Tile.Construction.Passes.Tdn.KTables.stationCells p ((b::w)[column.val]) := by
    rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq] at hl
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
    rw [← Tile.Construction.Passes.Lift.TdnTailStation.station_cells]
    exact List.mem_map_of_mem hm
  obtain ⟨m,hm,hlen⟩ := suffix_at (b::w) column.val column.isLt
  have hshift : 32*((w.length : Int)-(m : Int))=32*(column.val : Int) := by
    simp only [List.length_cons] at hlen
    have hc : (column.val : Int)+(m : Int)=(w.length : Int) := by
        exact_mod_cast (by omega : column.val+m=w.length)
    omega
  unfold Tile.Construction.Passes.Lift.TdnTailTraceGeometry.cells
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold Tile.Construction.Chain.TableEqsLiftPass.stationsOf
  apply List.mem_flatMap.mpr
  refine ⟨(_,m),hm,?_⟩
  unfold Tile.Construction.Chain.TableEqsLift.sxL
  apply List.mem_map.mpr
  refine ⟨Tile.Construction.Passes.Lift.Lift1J.P3 loc.1,hc,?_⟩
  rw [hshift,Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ column.isLt]
  change (loc.1 0+32*(column.val : Int),loc.1 1,loc.1 2) =
    (32*(column.val : Int)+loc.1 0,0+loc.1 1,0+loc.1 2)
  simp only [zero_add,add_comm]

/-- A structural TDN route belongs to the same exact native geometry. -/
theorem tdn_route_cells (word : WordVersion) (j : Fin 12) (p b : Bool) (w : List Bool)
    (hw : word.bits=b::w) (turn : Fin 4) (mv : StringMove)
    (hm : mv ∈ (SourcePiece.tdnRoute word j p).moves turn) :
    Tile.Construction.Passes.Out.OutgoingFrames.ptOf mv.1 ∈
        Tile.Construction.Passes.Lift.TdnTailTraceGeometry.cells p b w := by
  unfold SourcePiece.moves at hm
  obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
  rw [← congrArg Prod.fst he]
  rw [hw,List.length_cons] at hm
  have h := List.mem_map_of_mem (f := fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) hm
  rw [Tile.Construction.Passes.Lift.TdnTailRouteOrder.route_cells _ p b w] at h
  simpa only [Tile.Construction.Passes.Lift.TdnTailTraceGeometry.cells,List.mem_append,or_assoc,
    Tile.Construction.Passes.Out.OutgoingFrames.ptOf,Tile.Construction.Passes.Lift.Lift1J.P3] using
    (Or.inr h : Tile.Construction.Passes.Lift.Lift1J.P3 m.1 ∈
        Tile.Construction.Chain.TableEqsLiftPass.stationsOf
      (Tile.Construction.Passes.Tdn.KTables.stationCells p) w.length (b::w) ∨ _)

/-- Every TDN source atom is a cell of its exact native word trace. This
splits source constructors, with no enumeration of control states or stock. -/
theorem tdn_piece_cells (piece : SourcePiece) (turn : Fin 4) (mv : StringMove)
    (hm : mv ∈ piece.moves turn) (j : Fin 12) (p : Bool)
    (hkind : piece.context.kind=.tdn j p) (hne : piece.context.word.bits≠[]) :
    ∃ b w, piece.context.word.bits=b::w ∧
      Tile.Construction.Passes.Out.OutgoingFrames.ptOf mv.1 ∈
          Tile.Construction.Passes.Lift.TdnTailTraceGeometry.cells p b w := by
  cases piece
  case tdnStation word pass parity column =>
    change RunKind.tdn pass parity=.tdn j p at hkind
    obtain ⟨rfl,rfl⟩ := RunKind.tdn.inj hkind
    change word.bits≠[] at hne
    change ∃ b w, word.bits=b::w ∧ _
    cases hw : word.bits with
    | nil => exact False.elim (hne hw)
    | cons b w => exact ⟨b,w,rfl,tdn_station_cells word pass parity b w hw column turn mv hm⟩
  case tdnRoute word pass parity =>
    change RunKind.tdn pass parity=.tdn j p at hkind
    obtain ⟨rfl,rfl⟩ := RunKind.tdn.inj hkind
    change word.bits≠[] at hne
    change ∃ b w, word.bits=b::w ∧ _
    cases hw : word.bits with
    | nil => exact False.elim (hne hw)
    | cons b w => exact ⟨b,w,rfl,tdn_route_cells word pass parity b w hw turn mv hm⟩
  all_goals simp only [SourcePiece.context] at hkind; cases hkind

/-- The actual structural Q6 role has an exact native odd geometry,
including its read bit. Guard and port cells are retained. -/
theorem q6_native_geometry (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (index : Fin (c.q6Moves column).length) :
    ∃ g < 7, ∃ q ∈ Tile.Construction.Model.ServiceSeam.qGeo true g,
      Tile.Construction.Model.ServiceSeam.geoBit g=c.original.bits[column.val] ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1 =
        Tile.Construction.Intake.Lane.laneCell code.tiles.length
            (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side)
          (Tile.Construction.Chain.Chain.cp (column.val : Int) q) := by
  have hm := List.get_mem (c.q6Moves column) index
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,heq⟩ := List.mem_map.mp hm
  obtain ⟨S,hgeom⟩ := Tile.Construction.Seed.Intake.q6_geom c.original.bits c.word_eq
    c.fields.fields_length column.val column.isLt hmv
  let q := Tile.Construction.Probe.RowReset.posCell mv.1
  have hgeo : q ∈ Tile.Construction.Model.ServiceSeam.qGeo true
      (Tile.Construction.Prefix.Q6serGen.qgeoOf S (c.original.bits.get column)) :=
    List.mem_map_of_mem hgeom
  refine ⟨Tile.Construction.Prefix.Q6serGen.qgeoOf S (c.original.bits.get column),
    (Tile.Construction.Model.ServiceSeam.geo_odd S _).1,q,hgeo,
        (Tile.Construction.Model.ServiceSeam.geo_odd S _).2,?_⟩
  change ((c.q6Moves column).get index).1 = _
  unfold ReceiverContext.q6Moves
  rw [← congrArg Prod.fst heq]
  change c.place (Position.translate _ mv.1)=c.place
      (Tile.Construction.Chain.Chain.cp (column.val : Int) q)
  apply congrArg c.place
  obtain ⟨h0,h1,h2⟩ := Tile.Construction.Intake.ReceiverCube.q6_station_coords
      c.original.bits.length column.val column.isLt mv.1
  obtain ⟨c0,c1,c2⟩ := Tile.Construction.Model.ServiceSeam.cp_coords (column.val : Int) q
  apply Tile.Construction.Passes.Tdn.KPass.pos_ext
  · rw [h0,c0]; change mv.1 0+_= _+mv.1 0; omega
  · rw [h1,c1]; rfl
  · rw [h2,c2]; rfl

section ActualLane

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

omit materials

include materials

end ActualLane

end

end Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms tdn_station_cells

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms tdn_route_cells



end

-- source: Tile.Construction.Labels.ForeignIntakePrefix
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakePrefix

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section History

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

end History

/-- Retain the exact source word while putting a structural final-TDN
atom in the legacy consumer frame: a position of the TDN position schedule
(`fullCells`). This is a position-only adapter. -/
theorem tdn_native_consumer_cells (x : Occurrence) (hkind : x.source.context.kind=.tdn 11 false) :
    ∃ (b : Bool) (w : List Bool) (q : Position 3),
      x.source.context.word.bits=b::w ∧
      q ∈ Tile.Construction.Passes.Tdn.KPass.fullCells false b w
          (Tile.Construction.Passes.Tdn.KPass.consumerBase w.length) ∧
      x.localMove.1=Tile.Checker.TreeStock.pos 0 17 (-7)+q := by
  obtain ⟨b,w,hw,hcells⟩ := Tile.Construction.Labels.ForeignIntakeDisjoint.tdn_piece_cells x.source
      x.frame.turn
    x.localMove (List.getElem_mem _) 11 false hkind x.nonemptyWord
  rw [← Tile.Construction.Passes.Lift.TdnTailTraceGeometry.fullCells_local false b w
    (Tile.Construction.Passes.Tdn.KPass.consumerBase w.length)] at hcells
  obtain ⟨q,hq,heq⟩ := List.mem_map.mp hcells
  refine ⟨b,w,q,hw,hq,?_⟩
  have h0 := congrArg Prod.fst heq
  have h1 := congrArg (fun p : Tile.Construction.Model.Scale.Pt => p.2.1) heq
  have h2 := congrArg (fun p : Tile.Construction.Model.Scale.Pt => p.2.2) heq
  simp only [Tile.Construction.Chain.TdnBox.legLocal,
      Tile.Construction.Passes.Tdn.KPass.consumerBase,
      Tile.Construction.Passes.Out.OutgoingFrames.ptOf,
    Tile.Construction.Passes.Tdn.TDNPieceGenerated.pos,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h0 h1 h2
  apply Tile.Construction.Passes.Tdn.KPass.pos_ext <;>
    simp only [Pi.add_apply,Tile.Checker.TreeStock.pos,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;> omega

/-- Exact same-word final TDN and actual odd Q6 share no position. The
comparison covers guards and ports as well as ordinary lane positions. -/
theorem same_word_q6_miss_proof (c : ReceiverContext code) (x : Occurrence)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hkind : x.source.context.kind=.tdn 11 false)
    (hword : x.source.context.word.bits=c.original.bits)
    (hframe : x.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))=c.firstFrame)
    (hpoint : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := c) (.q6 column index)).1) : False := by
  obtain ⟨b,w,q0,hw,hq0,hlocal⟩ := tdn_native_consumer_cells x hkind
  obtain ⟨g,hg,q,hq,hread,hrole⟩ :=
      Tile.Construction.Labels.ForeignIntakeDisjoint.q6_native_geometry c column index
  have hplace : x.position=c.place q0 := by
    change x.frame.place x.localMove.1=_
    rw [hlocal,← Tile.Construction.Dispatch.Cube.shift_place,hframe,
        Tile.Construction.Intake.DeliveryGeometry.firstFrame_place]
  have hcoordinates : q0=Tile.Construction.Chain.Chain.cp (column.val : Int) q :=
    Tile.Construction.Intake.OwnIntakeRet.place_inj c (hplace.symm.trans (hpoint.trans hrole))
  obtain ⟨κ,k,cell,hcell,⟨hk,hcopy⟩,hpos⟩ := Tile.Construction.Passes.Tdn.Chain.fullCells_kind hq0
  have hbits : b::w=c.original.bits := hw.symm.trans hword
  have hj : column.val≤w.length := by
    have hc : column.val<c.original.bits.length := column.isLt
    have hlen := congrArg List.length hbits
    simp only [List.length_cons] at hlen
    omega
  apply Tile.Construction.Model.ServiceSeam.seam_frame false κ hcell w.length k hk hg (q := q) hq
    column.val hj
  · intro bit hκ hkj
    have hbit := Tile.Construction.Model.ServiceSeam.bitAt_getD (hcopy bit hκ)
    rw [hbits] at hbit
    have hi : w.length-k=column.val := by omega
    rw [hi,List.getD_eq_getElem _ _ column.isLt] at hbit
    exact hread.trans hbit
  · exact hpos.symm.trans hcoordinates

section History

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

end History

end

end Tile.Construction.Labels.ForeignIntakePrefix



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Labels in
open Tile.Construction.Labels.ForeignIntakePrefix in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Out.OutgoingLegs in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (c : ReceiverContext code) (x : Occurrence)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hkind : x.source.context.kind=.tdn 11 false)
    (hword : x.source.context.word.bits=c.original.bits)
    (hframe : x.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))=c.firstFrame)
    (hpoint : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := c) (.q6 column index)).1),
    False :=
  @Tile.Construction.Labels.ForeignIntakePrefix.same_word_q6_miss_proof
end
