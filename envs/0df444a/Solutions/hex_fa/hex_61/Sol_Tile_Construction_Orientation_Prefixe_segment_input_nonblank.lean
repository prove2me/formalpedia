-- Prove2me | solution 1 for Tile.Construction.Orientation.Prefixe.segment_input_nonblank
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T01:25:20.265951+00:00
-- url     : https://prove2.me/submissions/8c089f7c-2a1c-4362-a5f0-203b1aa5ae43

import Definitions.hex_7d.hex_9e.Def_Tile_Construction_Prefix_PostLoRoute
import Theorems.hex_98.hex_fd.Thm_Tile_Construction_Prefix_EvenLoMarkerReceivers_marker_source_spec
import Theorems.hex_6f.hex_da.Thm_Tile_Construction_Prefix_EvenDoubleReturnReceivers_ReturnDirections_ordinal_edge
import Definitions.hex_eb.hex_1f.Def_Tile_Construction_Prefix_ProbeTailRouteProbeGeom
import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
import Mathlib.Tactic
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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Init.Core
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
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
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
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
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Init.Control.StateRef
import Init.Data.Ord.UInt
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.ST
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.TreeMap.Basic
import Init.Coe
import Init.Control.Reader
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.System.IOError
import Mathlib.Data.Nat.Nth
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem signedStep_injective (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint ab cd hab)⟩

end Tile.Geometry.Segments



end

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Prefix.ProbeTailRoutePt
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

/-- The PROBE and Q6SER `toward` are the same function. -/
theorem probe_toward_eq (a b : Pt) :
    Tile.Construction.Prefix.ProbeNativeReturn.toward a b = toward a b := rfl

theorem toward_px (x y z : ℤ) : toward (x, y, z) (x + 1, y, z) = xp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_mx (x y z : ℤ) : toward (x, y, z) (x - 1, y, z) = xm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_py (x y z : ℤ) : toward (x, y, z) (x, y + 1, z) = yp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_my (x y z : ℤ) : toward (x, y, z) (x, y - 1, z) = ym := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_pz (x y z : ℤ) : toward (x, y, z) (x, y, z + 1) = zp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_mz (x y z : ℤ) : toward (x, y, z) (x, y, z - 1) = zm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem nbr_xp (x y z : ℤ) : nbr (pos x y z) xp = pos (x + 1) y z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, xp, pos,
                              AxisSign.coefficient] <;> ring

theorem nbr_xm (x y z : ℤ) : nbr (pos x y z) xm = pos (x - 1) y z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, xm, pos,
                              AxisSign.coefficient] <;> ring

theorem nbr_yp (x y z : ℤ) : nbr (pos x y z) yp = pos x (y + 1) z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, yp, pos,
                              AxisSign.coefficient] <;> ring

theorem nbr_ym (x y z : ℤ) : nbr (pos x y z) ym = pos x (y - 1) z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, ym, pos,
                              AxisSign.coefficient] <;> ring

theorem nbr_zp (x y z : ℤ) : nbr (pos x y z) zp = pos x y (z + 1) := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, zp, pos,
                              AxisSign.coefficient] <;> ring

theorem nbr_zm (x y z : ℤ) : nbr (pos x y z) zm = pos x y (z - 1) := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, zm, pos,
                              AxisSign.coefficient] <;> ring

/-- **The face toward the next point leads to the next cell.** -/
theorem toward_nbr (a b : Pt) (h : UnitStep a b) : nbr (cp a) (toward a b) = cp b := by
  obtain ⟨x, y, z⟩ := a
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [toward_px]; exact nbr_xp x y z
  · rw [toward_mx]; exact nbr_xm x y z
  · rw [toward_py]; exact nbr_yp x y z
  · rw [toward_my]; exact nbr_ym x y z
  · rw [toward_pz]; exact nbr_zp x y z
  · rw [toward_mz]; exact nbr_zm x y z

end Tile.Construction.Prefix.ProbeTailRoutePt



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup :=
  Tile.Geometry.Segments.pairSegments_nodup segments h

/-- The sixty-three guide roles and their fork are exactly the half-open source
segments after LO. This identity leaves the segment interpolator opaque. -/
theorem guide_source_segments :
    Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
      (guideCorners.zip guideCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  exact polyline_drop_one_eq_pairSegments guideCorners

/-- Twelve guide segment boxes are disjoint, including the final fork. -/
theorem guide_segments_apart :
    (guideCorners.zip guideCorners.tail).Pairwise SegmentApart := by decide

/-- The actual guide roles and final fork have no repeated position after LO. -/
theorem guidePoints_drop_one_nodup : (Tile.Construction.Prefix.Guide.guidePoints.drop 1).Nodup := by
  rw [guide_source_segments]
  exact pairSegments_nodup _ guide_segments_apart

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Prefix.Station
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Backwrite

theorem fork_guide_bond (p : Parity) (s : State) (b : Bool) :
    forkTile p s b xm = some (.guide p (step s b).2 .fork) := by
  simp [forkTile, xm]

end Tile.Construction.Prefix.Station



end

-- source: Tile.Construction.Prefix.PolylineAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PolylineAdjacency

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment)

/-- A unit grid step reverses its `toward` face at the receiver. -/
theorem toward_reverse_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward b a = e.opposite := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp [nbr,ptPos,pos,toward,Direction.opposite,Direction.step,
      Position.translate,AxisSign.coefficient,xp,xm,yp,ym,zp,zm] at hx hy hz ⊢ <;>
    split_ifs <;> simp_all [Direction.opposite,AxisSign.opposite] <;> omega

theorem toward_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward a b = e := by
  have hrev : nbr (ptPos b) e.opposite = ptPos a := by
    rw [← h]
    exact nbr_nbr_opposite _ _
  have hr := toward_reverse_of_nbr b a e.opposite hrev
  simpa only [Direction.opposite_opposite] using hr

/-- Consecutive interpolated cells in an x-directed source segment form one
grid edge, independent of its length. -/
theorem axisSegment_x_step (a b : Pt) (hx : b.1 ≠ a.1)
    (j : Nat) (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.1 - a.1 then xp else xm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdx : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
  have hplus : Matrix.vecHead (Pi.single (0 : Fin 3) (1 : Int)) =
      (1 : Int) := by decide
  have hminus : Matrix.vecHead (Pi.single (0 : Fin 3) (-1 : Int)) =
      (-1 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hdx,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,xp,xm] at hj ⊢
  split_ifs <;> simp_all [hplus,hminus,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The analogous uniform step for a y-directed source segment. -/
theorem axisSegment_y_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 ≠ a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.1 - a.2.1 then yp else ym) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdy : b.2.1 - a.2.1 ≠ 0 := sub_ne_zero.mpr hy
  have hplusX : Matrix.vecHead (Pi.single (1 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (1 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int))) = (1 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int))) = (-1 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hx,hdy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,yp,ym] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The final interpolation branch moves along z, including a zero-length
segment where the successor bound makes this statement vacuous. -/
theorem axisSegment_z_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 = a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.2 - a.2.2 then zp else zm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hplusX : Matrix.vecHead (Pi.single (2 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (2 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int)))) = (1 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int)))) = (-1 : Int) := by decide
  simp [axisSegment,hx,hy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,zp,zm] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- Every consecutive pair inside a source interpolated segment is a lattice
edge, and the receiving `toward` face is its reverse. -/
theorem axisSegment_indexed_step (a b : Pt) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    let q := (axisSegment a b)[j]'(by omega)
    let r := (axisSegment a b)[j+1]'hj
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hstep : ∃ e : Direction 3,
      nbr (ptPos ((axisSegment a b)[j]'(by omega))) e =
        ptPos ((axisSegment a b)[j+1]'hj) := by
    by_cases hx : b.1 = a.1
    · by_cases hy : b.2.1 = a.2.1
      · exact ⟨if 0 < b.2.2 - a.2.2 then zp else zm,
          axisSegment_z_step a b hx hy j hj⟩
      · exact ⟨if 0 < b.2.1 - a.2.1 then yp else ym,
          axisSegment_y_step a b hx hy j hj⟩
    · exact ⟨if 0 < b.1 - a.1 then xp else xm,
        axisSegment_x_step a b hx j hj⟩
  obtain ⟨e,he⟩ := hstep
  rw [toward_of_nbr _ _ e he]
  exact ⟨he,toward_reverse_of_nbr _ _ e he⟩

theorem Link.geometry {q r : Pt} (h : Link q r) :
    nbr (ptPos q) (toward q r) = ptPos r := by
  funext k
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

/-- An indexed edge equation gives the source list's recursive chain proof. -/
theorem chain_of_indexed (xs : List Pt)
    (h : ∀ j (hj : j + 1 < xs.length),
      Link (xs[j]'(by omega)) (xs[j+1]'hj)) : Chain xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest =>
      constructor
      · simpa [Link] using h 0 (by simp)
      · apply ih
        intro j hj
        have hh := h (j+1) (by simp at hj ⊢; omega)
        simpa using hh

theorem chain_indexed (xs : List Pt) (h : Chain xs)
    (j : Nat) (hj : j + 1 < xs.length) :
    Link (xs[j]'(by omega)) (xs[j+1]'hj) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases xs with
    | nil => simp at hj
    | cons b rest =>
      cases j with
      | zero => simpa using h.1
      | succ k =>
        have hk : k + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        simpa using ih h.2 k hk

theorem axisSegment_chain (a b : Pt) : Chain (axisSegment a b) := by
  apply chain_of_indexed
  intro j hj
  obtain ⟨hg,hf⟩ := axisSegment_indexed_step a b j hj
  exact ⟨congrFun hg 0,congrFun hg 1,congrFun hg 2,hf⟩

/-- Concatenating adjacent source chains preserves every internal edge. -/
theorem chain_append (xs ys : List Pt) (hx : Chain xs) (hy : Chain ys)
    (hb : ∀ q r, xs.getLast? = some q → ys.head? = some r → Link q r) :
    Chain (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b rest =>
        exact ⟨hb a b rfl rfl,hy⟩
    | cons b rest =>
      have hab : Link a b := hx.1
      have htail : Chain (b :: rest) := hx.2
      have hb' : ∀ q r, (b :: rest).getLast? = some q →
          ys.head? = some r → Link q r := by
        intro q r hq hr
        exact hb q r hq hr
      exact ⟨hab, ih htail hb'⟩

open Tile.Construction.Prefix.PathGeometry (firstStep)

theorem goodSegments_head {ab : Pt × Pt} {tail : List (Pt × Pt)}
    (h : GoodSegments (ab :: tail)) : GoodSegment ab := by
  cases tail with
  | nil => exact h
  | cons _ _ => exact h.1

/-- A waypoint list whose consecutive source segments meet at their corners
expands to a chain. This theorem is independent of the concrete Q6 paths. -/
theorem flatMap_axisSegment_chain (segs : List (Pt × Pt))
    (h : GoodSegments segs) :
    Chain (segs.flatMap (fun ab => axisSegment ab.1 ab.2)) := by
  induction segs with
  | nil => trivial
  | cons ab tail ih =>
    cases tail with
    | nil => simpa using axisSegment_chain ab.1 ab.2
    | cons cd rest =>
      have hab : GoodSegment ab := h.1
      have hjoin : ab.2 = cd.1 := h.2.1
      have htail : GoodSegments (cd :: rest) := h.2.2
      have hcd : GoodSegment cd := goodSegments_head htail
      change Chain (axisSegment ab.1 ab.2 ++
        (cd :: rest).flatMap (fun x => axisSegment x.1 x.2))
      apply chain_append _ _ (axisSegment_chain _ _) (ih htail)
      intro q r hq hr
      have hq' : q = ab.2 := by
        rw [hab.2.2] at hq
        cases hq
        rfl
      have hr' : r = firstStep cd.1 cd.2 := by
        simp only [List.flatMap_cons] at hr
        simp [hcd.1] at hr
        cases hr
        rfl
      subst q
      subst r
      rw [hjoin]
      exact hcd.2.1

end Tile.Construction.Prefix.PolylineAdjacency



end

-- source: Tile.Construction.Family.OwnedSpellInjChars
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | done => rfl
  | d0 p =>
      change "Q6SER.D0.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '0', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | d1 p =>
      change "Q6SER.D1.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '1', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | mark p =>
      change "Q6SER.MARK.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'M', 'A', 'R', 'K', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | a i saved p =>
      change "Q6SER.A." ++ toString (i.val + 1) ++ "." ++ bitSpell saved ++ ".p" ++
          bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'A', '.'] ++ natChars (i.val + 1) ++ ['.'] ++
          boolChars saved ++ ['.', 'p'] ++ bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitSpell_eq, bitsCode_eq]
      rfl
  | b i p =>
      change "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', '.'] ++ natChars (i.val + 1) ++ ['.', '0', '.', 'p'] ++
          bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitsCode_eq]
      rfl
  | body p =>
      change "Q6SER.BODY.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', 'O', 'D', 'Y', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | probe p =>
      change "Q6SER.P.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'P', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | ending p =>
      change "Q6SER.E.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'E', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | complete => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
station label. Symbolic: recursion on the `downDown` wrapper, constructor cases otherwise;
no label, state or index is enumerated. Each `change` exposes one branch of the recursive
`labelSpell` without generating its equation lemmas. -/
theorem labelSpell_eq : ∀ l : Label, labelSpell l = String.ofList (labelChars l)
  | .north g => northPortSpell_eq g
  | .downDown g => by
      change "z9-down[z9-down[" ++ labelSpell g ++ "]]" =
        String.ofList (['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'])
      rewrite [String.ofList_append, String.ofList_append, labelSpell_eq g]
      rfl
  | .entryRoute => by rfl
  | .guide p s port => guidePortSpell_eq p s port
  | .resetStart p key => by
      change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
          resetKeyChars key ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleIn p s b => by
      change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleOut p s b => by
      change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleEdge p s b i => by
      change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
          "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
          [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
          natChars i.val ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markIn p s => by
      change "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s GuidePort.entrance ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++
          guidePortChars p s GuidePort.entrance ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markEdge p s i => by
      change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s GuidePort.entrance ++ "," ++
          toString i ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
          guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteIn => by rfl
  | .backwriteEdge i => by
      change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++
          [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteResume => by rfl

end Tile.Construction.Family.OwnedSpellInjChars



end

-- source: Tile.Construction.Prefix.EvenStation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

open Tile.Construction.Prefix.Tail (markerPiece)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem double_source_size (s : State) (b : Bool) : (doublePiece s b).length = 28 := by
  simp [doublePiece]

end Tile.Construction.Prefix.EvenStation



end

-- source: Tile.Construction.Family.OwnedSpellInjFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

theorem free_of_all {a : List Char} (h : a.all fldB = true) : Free a :=
  fun c hc => List.all_eq_true.mp h c hc

theorem free_append {a b : List Char} (ha : Free a) (hb : Free b) : Free (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

theorem fld_of_digit {c : Char} (h : c.isDigit = true) : fldB c = true := by
  have h1 : c ≠ ',' := by rintro rfl; exact absurd h (by decide)
  have h2 : c ≠ ']' := by rintro rfl; exact absurd h (by decide)
  have h3 : c ≠ '@' := by rintro rfl; exact absurd h (by decide)
  simp [fldB, h1, h2, h3]

theorem digits_isDigit (n : Nat) : ∀ c ∈ natChars n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

theorem free_nat (n : Nat) : Free (natChars n) :=
  fun c hc => fld_of_digit (digits_isDigit n c hc)

theorem free_bool (b : Bool) : Free (boolChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_bits : ∀ w : List Bool, Free (bitsChars w)
  | [] => free_of_all (by decide)
  | false :: xs =>
      show Free (['0'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)
  | true :: xs =>
      show Free (['1'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)

/-- A source state name has no separator, bracket or `@`: literal stems, decimal counters
and bit words. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_bits _
      | exact free_nat _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

end Tile.Construction.Family.OwnedSpellInjFree



end

-- source: Tile.Construction.Family.OwnedSpellInjFields
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

/-- **Field separation.** Two `P`-lists, each followed by a character outside `P`, that give
the same list are equal, and so are the remainders. -/
theorem sep_gen {P : Char → Prop} {d d' : Char} {r r' : List Char}
    (hd : ¬ P d) (hd' : ¬ P d') :
    ∀ a a' : List Char, (∀ c ∈ a, P c) → (∀ c ∈ a', P c) →
      a ++ d :: r = a' ++ d' :: r' → a = a' ∧ d :: r = d' :: r' := by
  intro a
  induction a with
  | nil =>
      intro a' _ ha' h
      cases a' with
      | nil => exact ⟨rfl, h⟩
      | cons c a' =>
          have h : d :: r = c :: (a' ++ d' :: r') := h
          have h1 : d = c := (List.cons.inj h).1
          subst h1
          exact absurd (ha' _ (List.mem_cons.mpr (Or.inl rfl))) hd
  | cons c a ih =>
      intro a' ha ha' h
      cases a' with
      | nil =>
          have h : c :: (a ++ d :: r) = d' :: r' := h
          have h1 : c = d' := (List.cons.inj h).1
          subst h1
          exact absurd (ha _ (List.mem_cons.mpr (Or.inl rfl))) hd'
      | cons c' a' =>
          have h : c :: (a ++ d :: r) = c' :: (a' ++ d' :: r') := h
          obtain ⟨h1, h2⟩ := List.cons.inj h
          obtain ⟨h3, h4⟩ := ih a' (fun x hx => ha x (List.mem_cons.mpr (Or.inr hx)))
            (fun x hx => ha' x (List.mem_cons.mpr (Or.inr hx))) h2
          exact ⟨by rw [h1, h3], h4⟩

/-- Separation of a delimiter-free field from a following `,` or `]`. -/
theorem field_sep {a a' : List Char} {d : Char} {r r' : List Char}
    (ha : Free a) (ha' : Free a') (hd : fldB d = false)
    (h : a ++ d :: r = a' ++ d :: r') : a = a' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => fldB c = true) (by simp [hd]) (by simp [hd])
    a a' ha ha' h
  exact ⟨h1, (List.cons.inj h2).2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := congrArg String.ofList h
  simpa using h'

theorem nat_sep {n n' : ℕ} {d : Char} {r r' : List Char} (hd : d.isDigit = false)
    (h : natChars n ++ d :: r = natChars n' ++ d :: r') : n = n' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => c.isDigit = true) (by simp [hd]) (by simp [hd])
    _ _ (digits_isDigit n) (digits_isDigit n') h
  exact ⟨toDigits_inj h1, (List.cons.inj h2).2⟩

theorem parity_sep {p p' : Parity} {d : Char} {r r' : List Char}
    (h : parityChars p ++ d :: r = parityChars p' ++ d :: r') : p = p' ∧ r = r' := by
  cases p <;> cases p'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show 'e' :: d :: r = 'o' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show 'o' :: d :: r = 'e' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem bool_sep {b b' : Bool} {d : Char} {r r' : List Char}
    (h : boolChars b ++ d :: r = boolChars b' ++ d :: r') : b = b' ∧ r = r' := by
  cases b <;> cases b'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show '0' :: d :: r = '1' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show '1' :: d :: r = '0' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem dir_inj {b b' : Bool} {r r' : List Char}
    (h : dirChars b ++ r = dirChars b' ++ r') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd (List.cons.inj (show 'i' :: 'n' :: r = 'o' :: 'u' :: 't' :: r' from h)).1
      (by decide)
  · exact absurd (List.cons.inj (show 'o' :: 'u' :: 't' :: r = 'i' :: 'n' :: r' from h)).1
      (by decide)
  · rfl

theorem bitsChars_inj : ∀ w w' : List Bool, bitsChars w = bitsChars w' → w = w'
  | [], [], _ => rfl
  | [], false :: ys, h => by
      have h : ([] : List Char) = '0' :: bitsChars ys := h
      cases h
  | [], true :: ys, h => by
      have h : ([] : List Char) = '1' :: bitsChars ys := h
      cases h
  | false :: xs, [], h => by
      have h : '0' :: bitsChars xs = ([] : List Char) := h
      cases h
  | true :: xs, [], h => by
      have h : '1' :: bitsChars xs = ([] : List Char) := h
      cases h
  | false :: xs, false :: ys, h => by
      have h : '0' :: bitsChars xs = '0' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | true :: xs, true :: ys, h => by
      have h : '1' :: bitsChars xs = '1' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | false :: xs, true :: ys, h =>
      absurd (List.cons.inj (show '0' :: bitsChars xs = '1' :: bitsChars ys from h)).1
        (by decide)
  | true :: xs, false :: ys, h =>
      absurd (List.cons.inj (show '1' :: bitsChars xs = '0' :: bitsChars ys from h)).1
        (by decide)

theorem nameKey_eq (s : State) : nameKey (nameChars s) = nameIdx s := by
  cases s <;> rfl

/-- **Source state names are injective.** -/
theorem name_inj {s s' : State} (h : nameChars s = nameChars s') : s = s' := by
  have hk := congrArg nameKey h
  rw [nameKey_eq, nameKey_eq] at hk
  cases s with
  | head =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | bad =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | done =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | d0 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.d0 (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | d1 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.d1 (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | mark p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.mark (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | a i saved p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i i' saved' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hi, h⟩ := nat_sep (by decide) h
      obtain ⟨hs, h⟩ := bool_sep h
      have hp := bitsChars_inj _ _ (List.cons.inj h).2
      obtain rfl : i = i' := Fin.ext (by omega)
      subst hs
      obtain rfl : p = p' := Subtype.ext hp
      rfl
  | b i p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i i' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hi, h⟩ := nat_sep (by decide) h
      simp only [List.cons.injEq, true_and] at h
      obtain rfl : i = i' := Fin.ext (by omega)
      exact congrArg (State.b i) (Subtype.ext (bitsChars_inj _ _ h))
  | body p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.body (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | probe p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.probe (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | ending p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.ending (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))

theorem name_sep {s s' : State} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : nameChars s ++ d :: r = nameChars s' ++ d :: r') : s = s' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := field_sep (free_name s) (free_name s') hd h
  exact ⟨name_inj h1, h2⟩

theorem state_sep {p p' : Parity} {s s' : State} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : stateChars p s ++ d :: r = stateChars p' s' ++ d :: r') :
    p = p' ∧ s = s' ∧ r = r' := by
  dsimp only [stateChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨hs, h⟩ := name_sep hd (List.cons.inj h).2
  exact ⟨hp, hs, h⟩

/-- A transition key followed by `,` determines the transition. -/
theorem transition_sep {tr tr' : Transition} {r r' : List Char}
    (h : transitionChars tr ++ ',' :: r = transitionChars tr' ++ ',' :: r') :
    tr = tr' ∧ r = r' := by
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨p', c', rb', wb', n'⟩ := tr'
  dsimp only [transitionChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨-, hc, h⟩ := state_sep (by decide) h
  obtain ⟨hr, h⟩ := bool_sep h
  obtain ⟨hw, h⟩ := bool_sep h
  obtain ⟨-, hn, hfin⟩ := state_sep (by decide) h
  subst hp hc hr hw hn
  exact ⟨rfl, hfin⟩

theorem storeKey_eq (e : StoreEdge) (r : List Char) :
    storeKey (storeEdgeChars e ++ r) = storeIdx e := by
  cases e <;> rfl

theorem storeEdge_sep {e e' : StoreEdge} {r r' : List Char}
    (h : storeEdgeChars e ++ r = storeEdgeChars e' ++ r') : e = e' ∧ r = r' := by
  have hk := congrArg storeKey h
  rw [storeKey_eq, storeKey_eq] at hk
  cases e <;> cases e' <;> simp [storeIdx] at hk <;>
    exact ⟨rfl, List.append_cancel_left h⟩

theorem resetKeyKey_eq (k : ResetKey) (r : List Char) :
    resetKeyKey (resetKeyChars k ++ r) = resetKeyIdx k := by
  cases k <;> rfl

theorem resetKey_sep {k k' : ResetKey} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : resetKeyChars k ++ d :: r = resetKeyChars k' ++ d :: r') : k = k' ∧ r = r' := by
  have hk := congrArg resetKeyKey h
  rw [resetKeyKey_eq, resetKeyKey_eq] at hk
  cases k with
  | complete =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | dormant s =>
      cases k' <;> simp [resetKeyIdx] at hk
      rename_i s'
      dsimp only [resetKeyChars] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hs, h⟩ := name_sep hd h
      exact ⟨congrArg ResetKey.dormant hs, h⟩

end Tile.Construction.Family.OwnedSpellInjFields



end

-- source: Tile.Construction.Family.OwnedSpellInjNorth
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjNorth

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

theorem northKey_eq (g : NorthPort) : northKey (northPortChars g) = northIdx g := by
  cases g <;> rfl

/-- **The north-port spelling is injective.** -/
theorem north_inj {g g' : NorthPort} (h : northPortChars g = northPortChars g') : g = g' := by
  have hk := congrArg northKey h
  rw [northKey_eq, northKey_eq] at hk
  cases g with
  | lo p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      subst hp hs hn
      rfl
  | ln p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      obtain rfl : n = n' := Fin.ext hn
      subst hp hs
      rfl
  | bi p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | cp p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | branch p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | q p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | d p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | sa p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | store tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := storeEdge_sep h
      subst ht he
      rfl
  | northPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | evenJog tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | evenDrop tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | oddRepair tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | returnPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | bridge tr number outgoing =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' number' outgoing'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨hn, h⟩ := nat_sep (by decide) h
      have ho := dir_inj h
      obtain rfl : number = number' := Fin.ext hn
      subst ht ho
      rfl

end Tile.Construction.Family.OwnedSpellInjNorth



end

-- source: Tile.Construction.Prefix.ProbeTailSealGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSealGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline axisSegment)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.PolylineAdjacency

open Tile.Construction.Prefix.ProbeTailRoutePt (cp)

open Tile.Construction.Prefix.SealLN (Phase points producer)

/-- The coordinate embedding retains every component of the source point. -/
theorem cp_injective : Function.Injective cp := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  simp only [cp, pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

/-- At three consecutive distinct cells of a unit grid chain, the middle
cell's backward and forward directions differ. No finite index check is used. -/
theorem chain_no_backtrack (xs : List Pt) (hn : xs.Nodup) (hc : Chain xs)
    (j : Nat) (hj : j + 2 < xs.length) :
    toward (xs[j+1]'(by omega)) (xs[j]'(by omega)) ≠
      toward (xs[j+1]'(by omega)) (xs[j+2]'hj) := by
  intro he
  have hleft := chain_indexed xs hc j (by omega)
  have hright := chain_indexed xs hc (j+1) (by omega)
  have hforward : nbr (cp (xs[j]'(by omega)))
      (toward (xs[j]'(by omega)) (xs[j+1]'(by omega))) = cp (xs[j+1]'(by omega)) :=
    hleft.geometry
  have hback : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j]'(by omega))) = cp (xs[j]'(by omega)) := by
    rw [hleft.2.2.2, ← hforward]
    exact nbr_nbr_opposite _ _
  have hnext : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j+2]'hj)) = cp (xs[j+2]'hj) :=
    hright.geometry
  rw [he] at hback
  have hp : (xs[j]'(by omega)) = xs[j+2]'hj :=
    cp_injective (hback.symm.trans hnext)
  have hi : j = j + 2 := hn.getElem_inj_iff.mp hp
  omega

end Tile.Construction.Prefix.ProbeTailSealGeometry



end

-- source: Tile.Construction.Prefix.ProbeTailRouteProbeGeom
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt Tile.Construction.Probe.TailRouteReset

open Tile.Construction.Prefix.ProbeNativeReturn (Pt toward returnPoints returnPoint predecessor successor)

open Tile.Construction.Prefix.ProbeStore (sourceStoreY)

open Tile.Construction.Prefix.ProbeStationShift (northShift crossesDown crossesIn)

open Tile.Construction.Prefix.ProbeGuide (guidePoints thisPoint prevPoint nextPoint sourcePoint)

theorem guide_in_succ : ∀ i : Fin 63, ∀ h : i.val + 1 < 63,
    gin ⟨i.val + 1, h⟩ = (gout i).opposite := by decide

theorem guide_unit : ∀ i : Fin 63, ∀ h : i.val + 1 < 63,
    UnitStep (thisPoint i) (thisPoint ⟨i.val + 1, h⟩) := by decide

theorem next_eq_this (i : Fin 63) (h : i.val + 1 < 63) :
    nextPoint i = thisPoint ⟨i.val + 1, h⟩ := rfl

/-- **Consecutive guide cells are neighbours through the output face.** -/
theorem guide_adj (i : Fin 63) (h : i.val + 1 < 63) :
    nbr (cp (thisPoint i)) (gout i) = cp (thisPoint ⟨i.val + 1, h⟩) := by
  unfold gout
  rw [next_eq_this i h, probe_toward_eq]
  exact toward_nbr _ _ (guide_unit i h)

end Tile.Construction.Prefix.ProbeTailRouteProbeGeom



end

-- source: Tile.Construction.Prefix.OddContinuation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddContinuation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

theorem pt_of_pos_eq {q r : Tile.Construction.Prefix.NativeReturn.Pt}
    (h : pos q.1 q.2.1 q.2.2 = pos r.1 r.2.1 r.2.2) : q = r := by
  apply Prod.ext
  · simpa [pos] using congr_fun h 0
  · apply Prod.ext
    · simpa [pos] using congr_fun h 1
    · simpa [pos] using congr_fun h 2

/-- The source guide positions identify their indices, independent of the
first-role input patch. -/
theorem guide_position_injective (s : State) (b : Bool) :
    Function.Injective (fun i : Fin 63 => (guideCell s b i).1) := by
  intro i j he
  have hp : Tile.Construction.Prefix.Guide.thisPoint i =
      Tile.Construction.Prefix.Guide.thisPoint j :=
    pt_of_pos_eq he
  have hnodup := Tile.Construction.Prefix.PathGeometry.guidePoints_drop_one_nodup
  have hi : i.val < (Tile.Construction.Prefix.Guide.guidePoints.drop 1).length := by
    simp [Tile.Construction.Prefix.Guide.guide_length]
    omega
  have hj : j.val < (Tile.Construction.Prefix.Guide.guidePoints.drop 1).length := by
    simp [Tile.Construction.Prefix.Guide.guide_length]
    omega
  have hp' : (Tile.Construction.Prefix.Guide.guidePoints.drop 1)[i.val]'hi =
      (Tile.Construction.Prefix.Guide.guidePoints.drop 1)[j.val]'hj := by
    simpa only [List.getElem_drop, Tile.Construction.Prefix.Guide.thisPoint,
      Tile.Construction.Prefix.Guide.sourcePoint, Nat.add_comm] using hp
  exact Fin.ext (hnodup.getElem_inj_iff.mp hp')

end Tile.Construction.Prefix.OddContinuation



end

-- source: Tile.Construction.Family.OwnedSpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInj

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Family.OwnedSpellInjNorth

theorem guideKey_eq (p : Parity) (s : State) (port : GuidePort) :
    guideKey (guidePortChars p s port) = guideIdx port := by
  cases port <;> rfl

theorem guide_inj {p p' : Parity} {s s' : State} {port port' : GuidePort}
    (h : guidePortChars p s port = guidePortChars p' s' port') :
    p = p' ∧ s = s' ∧ port = port' := by
  have hk := congrArg guideKey h
  rw [guideKey_eq, guideKey_eq] at hk
  cases port with
  | entrance =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩
  | edge i =>
      cases port' <;> simp [guideIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact ⟨hp, hs, congrArg GuidePort.edge (Fin.ext hi)⟩
  | fork =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩

theorem labelKey_eq (l : Label) : labelKey (labelChars l) = labelIdx l := by
  cases l with
  | north g => cases g <;> rfl
  | guide p s port => cases port <;> rfl
  | _ => rfl

theorem labelIdx_of_eq {l l' : Label} (h : labelChars l = labelChars l') :
    labelIdx l = labelIdx l' := by
  have hk := congrArg labelKey h
  rwa [labelKey_eq, labelKey_eq] at hk

/-- **The character grammar of the station labels is injective.** -/
theorem labelChars_inj : ∀ l l' : Label, labelChars l = labelChars l' → l = l' := by
  intro l
  induction l with
  | north g =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      exact congrArg Label.north (north_inj (show northPortChars g = northPortChars g' from h))
  | downDown g ih =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      have h : ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'] =
          ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g' ++ [']', ']'] := h
      exact congrArg Label.downDown
        (ih g' (List.append_cancel_left (List.append_cancel_right h)))
  | entryRoute  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | guide p s port =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' port'
      obtain ⟨hp, hs, hq⟩ := guide_inj
        (show guidePortChars p s port = guidePortChars p' s' port' from h)
      subst hp hs hq
      rfl
  | resetStart p key =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' key'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hq, -⟩ := resetKey_sep (by decide) h
      subst hp hq
      rfl
  | doubleIn p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleOut p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleEdge p s b i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b' i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, h⟩ := bool_sep h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      obtain rfl : i = i' := Fin.ext hi
      subst hp hs hb
      rfl
  | markIn p s =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      subst hp hs
      rfl
  | markEdge p s i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) (List.cons.inj h).2
      subst hp hs hi
      rfl
  | backwriteIn  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | backwriteEdge i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact congrArg Label.backwriteEdge (Fin.ext hi)
  | backwriteResume  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl

/-- **The string spelling of the typed Q6SER station labels is injective.** -/
theorem labelSpell_injective : Function.Injective labelSpell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [labelSpell_eq l, labelSpell_eq l', String.toList_ofList, String.toList_ofList] at h2
  exact labelChars_inj l l' h2

end Tile.Construction.Family.OwnedSpellInj



end

-- source: Tile.Construction.Prefix.EvenRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

theorem spellMoves_nil : spellMoves [] = [] := rfl

theorem spellMoves_length (l : List (Position 3 × PhysicalTile 3 Label)) :
    (spellMoves l).length = l.length := List.length_map ..

/-- **Indexing law**: occurrence `segStart X + i` of the route is cell `i` of segment `X`. -/
theorem cell_seg (s : State) (b : Bool) (X : Seg) (i : ℕ) (hi : i < (seg s b X).length) :
    cell s b (segStart s b X + i) = (seg s b X)[i] := by
  unfold cell segStart
  rw [route_split s b X, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

theorem outDir_eq {s : State} {b : Bool} {k : ℕ} {d : Direction 3}
    (h : nbr (cell s b k).1 d = (cell s b (k + 1)).1) : outDir s b k = d := by
  unfold outDir
  rw [dif_pos ⟨d, h⟩]
  exact nbr_dir_inj ((Classical.choose_spec (⟨d, h⟩ : ∃ d, nbr (cell s b k).1 d =
    (cell s b (k + 1)).1)).trans h.symm)

theorem mem_family_iff (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ) (hj : j < (route s b).length),
      ((route s b)[j]).2 = x := by
  change x ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  constructor
  · rintro ⟨⟨⟨s, b⟩, j⟩, rfl⟩
    exact ⟨s, b, j.val, j.isLt, rfl⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨⟨⟨s, b⟩, ⟨j, hj⟩⟩, rfl⟩

theorem spellTile_face (t : PhysicalTile 3 Label) (d : Direction 3) :
    spellTile t d = (t d).map evenSpell := rfl

/-- `evenSpell` is `labelSpell` except at the two even-private detour ports. -/
theorem evenSpell_cases (l : Label) :
    evenSpell l = labelSpell l ∨ (l = .backwriteIn ∧ evenSpell l = backwriteIn) ∨
      (l = .backwriteResume ∧ evenSpell l = backwriteResume) := by
  cases l <;> simp [evenSpell]

theorem backwriteIn_ofList : backwriteIn = String.ofList backwriteInC := rfl

theorem backwriteResume_ofList : backwriteResume = String.ofList backwriteResumeC := rfl

theorem chars_of_spell_eq (l : Label) (cs : List Char)
    (h : labelSpell l = String.ofList cs) : Tile.Construction.Family.OwnedSpellInjChars.labelChars
        l = cs := by
  have h2 := congrArg String.toList h
  rwa [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq, String.toList_ofList,
      String.toList_ofList] at h2

theorem idx_of_spell_eq (l : Label) (cs : List Char)
    (h : labelSpell l = String.ofList cs) :
    Tile.Construction.Family.OwnedSpellInj.labelIdx l =
        Tile.Construction.Family.OwnedSpellInj.labelKey cs := by
  rw [← Tile.Construction.Family.OwnedSpellInj.labelKey_eq, chars_of_spell_eq l cs h]

/-- No typed station label spells the even-private BACKWRITE entry. -/
theorem labelSpell_ne_backwriteIn (l : Label) : labelSpell l ≠ backwriteIn := by
  intro h
  rw [backwriteIn_ofList] at h
  have hk := idx_of_spell_eq l _ h
  have hv : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteInC = 10 := by decide
  rw [hv] at hk
  cases l <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk
  exact absurd (chars_of_spell_eq _ _ h) (by decide)

/-- No typed station label spells the even-private BACKWRITE resume. -/
theorem labelSpell_ne_backwriteResume (l : Label) : labelSpell l ≠ backwriteResume := by
  intro h
  rw [backwriteResume_ofList] at h
  have hk := idx_of_spell_eq l _ h
  have hv : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteResumeC = 12 := by decide
  rw [hv] at hk
  cases l <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk
  exact absurd (chars_of_spell_eq _ _ h) (by decide)

theorem backwriteIn_ne_resume : backwriteIn ≠ backwriteResume := by
  intro h
  rw [backwriteIn_ofList, backwriteResume_ofList] at h
  have h2 := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at h2
  exact absurd h2 (by decide)

/-- **The even spelling of typed station labels is injective.** -/
theorem evenSpell_injective : Function.Injective evenSpell := by
  intro l l' h
  rcases evenSpell_cases l with hl | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;>
    rcases evenSpell_cases l' with hl' | ⟨rfl, hl'⟩ | ⟨rfl, hl'⟩
  · exact Tile.Construction.Family.OwnedSpellInj.labelSpell_injective (hl.symm.trans (h.trans hl'))
  · exact absurd (hl.symm.trans (h.trans hl')) (labelSpell_ne_backwriteIn l)
  · exact absurd (hl.symm.trans (h.trans hl')) (labelSpell_ne_backwriteResume l)
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) (labelSpell_ne_backwriteIn l')
  · rfl
  · exact absurd (hl.symm.trans (h.trans hl')) backwriteIn_ne_resume
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) (labelSpell_ne_backwriteResume l')
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) backwriteIn_ne_resume
  · rfl

/-- A spelled typed tile carries the even spelling of `l` on `d` exactly when the typed
tile carries `l` there. -/
theorem spell_face_iff (t : PhysicalTile 3 Label) (d : Direction 3) (l : Label) :
    spellTile t d = some (evenSpell l) ↔ t d = some l := by
  rw [spellTile_face]
  constructor
  · intro h
    obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.mp h
    rw [hl', evenSpell_injective he]
  · intro h
    rw [h]
    rfl

theorem spellTile_blank (t : PhysicalTile 3 Label) (d : Direction 3) :
    spellTile t d = none ↔ t d = none := by
  rw [spellTile_face]
  simp

/-- Every face label of a detour tile is the entry port, the resume port, or an edge. -/
theorem detour_face (i : Fin detour.length) (d : Direction 3) (L : String)
    (h : detourTile i d = some L) :
    L = backwriteIn ∨ L = backwriteResume ∨ ∃ j, L = backwriteEdge j := by
  unfold detourTile at h
  split_ifs at h <;> cases h <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨_, rfl⟩)

end Tile.Construction.Prefix.EvenRoute



end

-- source: Tile.Construction.Prefix.EvenReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole out)

noncomputable section

theorem readerQuery_key (s : State) (b : Bool) (k : Edge) :
    readerKey (readerQuery s b k) = some (readerPort s b k) := by
  cases k <;> unfold readerQuery <;> split_ifs <;> rfl

theorem readerQuery_spell (s : State) (b : Bool) (k : Edge) :
    evenSpell (readerQuery s b k) =
      Tile.Construction.Prefix.Spelling.labelSpell (readerQuery s b k) := by
  unfold readerQuery
  split_ifs <;> rfl

theorem reader_normal (s : State) (b : Bool) (r : Role)
    (d : Direction 3) :
    reader s b r d =
      if hasTail s && !(r == .lu && d = zm) then
        (rawTile false s b r d).map Label.downDown
      else rawTile false s b r d := by
  by_cases hh : s = .head
  · subst s
    by_cases hr : r = .lu
    · subst r
      simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, hasTail]
    · simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, hasTail, hr]
  · simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, hh]

theorem reader_key_raw (s : State) (b : Bool) (r : Role)
    (d : Direction 3) :
    (reader s b r d).bind readerKey =
      (rawTile false s b r d).bind readerKey := by
  rw [reader_normal]
  split_ifs
  · cases h : rawTile false s b r d <;> simp [h, readerKey]
  · rfl

theorem reader_input_typed (s : State) (b : Bool) (k : Edge) :
    reader s b (targetRole k) (out b k).opposite =
      some (readerQuery s b k) := by
  rw [reader_normal]
  cases k <;> cases b <;> by_cases ht : hasTail s = true <;>
    simp [readerQuery, readerPort, targetRole, out, rawTile, ht,
      xm, xp, ym, yp, zm, zp, Direction.opposite, AxisSign.opposite]

theorem reader_input (s : State) (b : Bool) (k : Edge) :
    spellTile (reader s b (targetRole k)) (out b k).opposite =
      some (evenSpell (readerQuery s b k)) :=
  (Tile.Construction.Prefix.EvenRoute.spell_face_iff _ _ _).mpr
    (reader_input_typed s b k)

theorem raw_key_of_face
    (s s' : State) (b b' : Bool) (k : Edge) (r : Role)
    (d : Direction 3)
    (hf : reader s' b' r d = some (readerQuery s b k)) :
    (rawTile false s' b' r d).bind readerKey =
      some (readerPort s b k) := by
  have hk := congrArg (fun v : Option Label => v.bind readerKey) hf
  rw [reader_key_raw] at hk
  simpa only [Option.bind_some, readerQuery_key] using hk

theorem ln0_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xm = some (readerQuery s b .lu)) :
    reader s' b' r = reader s b .ln := by
  have hk := raw_key_of_face s s' b b' .lu r xm hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem ln1_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xm = some (readerQuery s b .ln)) :
    reader s' b' r = reader s b .pb := by
  have hk := raw_key_of_face s s' b b' .ln r xm hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem bi_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r zp = some (readerQuery s b .pb)) :
    reader s' b' r = reader s b .bl := by
  have hk := raw_key_of_face s s' b b' .pb r zp hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem cp_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xm = some (readerQuery s b .bl)) :
    reader s' b' r = reader s b .en := by
  have hk := raw_key_of_face s s' b b' .bl r xm hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem branch_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r (if b then ym else yp) =
      some (readerQuery s b .en)) :
    reader s' b' r = reader s b .branch := by
  have hk := raw_key_of_face s s' b b' .en r
    (if b then ym else yp) hf
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem q_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xp = some (readerQuery s b .branch)) :
    reader s' b' r = reader s b .branchBack := by
  have hk := raw_key_of_face s s' b b' .branch r xp hf
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem d_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r (if b then ym else yp) =
      some (readerQuery s b .back)) :
    reader s' b' r = reader s b .branchLow := by
  have hk := raw_key_of_face s s' b b' .back r
    (if b then ym else yp) hf
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem reader_typed_unique
    (s s' : State) (b b' : Bool) (k : Edge) (r : Role)
    (hf : reader s' b' r (out b k).opposite =
      some (readerQuery s b k)) :
    reader s' b' r = reader s b (targetRole k) := by
  cases k with
  | lu => exact ln0_typed_unique s s' b b' r hf
  | ln => exact ln1_typed_unique s s' b b' r hf
  | pb => exact bi_typed_unique s s' b b' r hf
  | bl => exact cp_typed_unique s s' b b' r hf
  | en =>
    cases b <;> exact branch_typed_unique s s' _ b' r hf
  | branch => exact q_typed_unique s s' b b' r hf
  | back =>
    cases b <;> exact d_typed_unique s s' _ b' r hf

theorem tile2_noKey (A B : Direction 3) (l r : Label)
    (hl : readerKey l = none) (hr : readerKey r = none) :
    NoReaderKey (tile2 A l B r) := by
  intro d
  unfold tile2
  split_ifs
  · exact hl
  · exact hr
  · rfl

theorem wrap_noKey (s : State) (t : PhysicalTile 3 Label)
    (ht : NoReaderKey t) : NoReaderKey (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases h : t d <;> simpa [h, readerKey] using ht d
  · exact ht d

theorem rawStore_noKey (s : State) (b : Bool) :
    ∀ m ∈ rawStorePiece false s b, NoReaderKey m.2 := by
  intro m hm
  simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with (hstart | hrun) | hterminal
  · rcases hstart with rfl | rfl | rfl
    all_goals exact tile2_noKey _ _ _ _ rfl rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrun
    exact tile2_noKey _ _ _ _ rfl rfl
  · simp only [evenTerminal, List.mem_cons,
      List.not_mem_nil, or_false] at hterminal
    rcases hterminal with rfl | rfl | rfl | rfl | rfl
    all_goals exact tile2_noKey _ _ _ _ rfl rfl

theorem shiftedStoreTile_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (shiftedStoreTile false s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact ht d

theorem shiftedStore_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ shiftedStorePiece false s b) : NoReaderKey t := by
  unfold shiftedStorePiece at hm
  obtain ⟨⟨q0,t0⟩, hraw, hchoice⟩ := List.mem_flatMap.mp hm
  have ht0 := rawStore_noKey s b (q0,t0) hraw
  dsimp only at hchoice
  split_ifs at hchoice
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchoice
    rcases hchoice with he | he
    · simp only [storeBridge, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact tile2_noKey _ _ _ _ rfl rfl
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact shiftedStoreTile_noKey s b q0 t0 ht0
  · have he := List.mem_singleton.mp hchoice
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact shiftedStoreTile_noKey s b q0 t0 ht0

theorem nativeStore_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (nativeStoreTile false s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noKey s t ht d

theorem double_noKey (s : State) (b : Bool) (i : Fin 28) :
    NoReaderKey (Tile.Construction.Prefix.EvenStation.doubleTile s b i) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStation.doubleTile
  split_ifs <;> rfl

theorem returnTile_noKey (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoReaderKey (shiftedReturnTile false s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem shiftedReturn_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ shiftedReturnPiece false s b) : NoReaderKey t := by
  unfold shiftedReturnPiece at hm
  obtain ⟨i, hi, hchoice⟩ := List.mem_flatMap.mp hm
  dsimp only at hchoice
  split_ifs at hchoice
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchoice
    rcases hchoice with he | he
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact returnTile_noKey s b i
    · simp only [returnBridge, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact tile2_noKey _ _ _ _ rfl rfl
  · have he := List.mem_singleton.mp hchoice
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact returnTile_noKey s b i

theorem nativeReturn_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (nativeReturnTile false s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noKey s t ht d

theorem shiftedLo_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ shiftedLoTail false s b) : NoReaderKey t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals exact tile2_noKey _ _ _ _ rfl rfl

theorem nativeLo_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noKey s t ht d

theorem marker_noKey (next : State) (i : Fin 90) :
    NoReaderKey (Tile.Construction.Prefix.Tail.markerTile false next i) := by
  intro d
  unfold Tile.Construction.Prefix.Tail.markerTile Tile.Construction.Prefix.Tail.markerIncoming
    Tile.Construction.Prefix.Tail.markerOutgoing
  split_ifs <;> rfl

theorem guide_noKey (s : State) (b : Bool)
    (q : Position 3) (i : Fin 63) :
    NoReaderKey (firstGuideTile false s b q
      (guideTile false (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noKey (s : State) (b : Bool) :
    NoReaderKey (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

theorem prefix_ne (a c : String) (i : Nat)
    (ha : i < a.toList.length) (hc : i < c.toList.length)
    (hne : a.toList[i]? ≠ c.toList[i]?) (x y : String) :
    a ++ x ≠ c ++ y := by
  intro h
  apply hne
  have hi := congrArg (fun z : String => z.toList[i]?) h
  simpa only [String.toList_append,
    List.getElem?_append_left ha, List.getElem?_append_left hc] using hi

theorem readerQuery_prefix (s : State) (b : Bool) (k : Edge) :
    (∃ suffix, evenSpell (readerQuery s b k) =
      "c43-r1-north[north17[base," ++ suffix) ∨
    (∃ suffix, evenSpell (readerQuery s b k) =
      "z9-down[z9-down[" ++ suffix) := by
  simp only [readerQuery_spell]
  unfold readerQuery
  split_ifs
  · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    right
    refine ⟨Tile.Construction.Prefix.Spelling.northPortSpell (readerPort s b k) ++ "]]", ?_⟩
    simp only [String.append_assoc]
  · cases k <;>
      dsimp only [readerPort, Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
            Tile.Construction.Prefix.Spelling.northBase]
    all_goals
      left
      simp only [String.append_assoc]
      exact ⟨_,rfl⟩

theorem readerQuery_ne_detourEdge
    (s : State) (b : Bool) (k : Edge) (j : Nat) :
    evenSpell (readerQuery s b k) ≠ Tile.Construction.Prefix.EvenStation.backwriteEdge j := by
  dsimp only [Tile.Construction.Prefix.EvenStation.backwriteEdge]
  rcases readerQuery_prefix s b k with ⟨suffix,hs⟩ | ⟨suffix,hs⟩
  · rw [hs]
    simpa only [String.append_assoc] using
      (prefix_ne "c43-r1-north[north17[base," "c43-r1-edge[Q6SER,backwrite,e," 7
        (by decide) (by decide) (by decide) suffix (toString j ++ "]"))
  · rw [hs]
    simpa only [String.append_assoc] using
      (prefix_ne "z9-down[z9-down[" "c43-r1-edge[Q6SER,backwrite,e," 0
        (by decide) (by decide) (by decide) suffix (toString j ++ "]"))

theorem spelled_rejects (t : PhysicalTile 3 Label)
    (ht : NoReaderKey t) : RejectsQueries (spellTile t) := by
  intro s b k d hf
  have htyped := (Tile.Construction.Prefix.EvenRoute.spell_face_iff t d
    (readerQuery s b k)).mp hf
  have hn := ht d
  rw [htyped, Option.bind_some, readerQuery_key] at hn
  cases hn

theorem detour_rejects (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) :
    RejectsQueries (Tile.Construction.Prefix.EvenStation.detourTile i) := by
  intro s b k d hf
  rcases Tile.Construction.Prefix.EvenRoute.detour_face i d _ hf with
    h | h | ⟨j,h⟩
  · exact Tile.Construction.Prefix.EvenRoute.labelSpell_ne_backwriteIn _
      ((readerQuery_spell s b k).symm.trans h)
  · exact Tile.Construction.Prefix.EvenRoute.labelSpell_ne_backwriteResume _
      ((readerQuery_spell s b k).symm.trans h)
  · exact readerQuery_ne_detourEdge s b k j h

theorem spellMoves_rejects
    (xs : List (Position 3 × PhysicalTile 3 Label))
    (hx : ∀ m ∈ xs, NoReaderKey m.2) :
    ∀ m ∈ Tile.Construction.Prefix.EvenRoute.spellMoves xs, RejectsQueries m.2 := by
  intro m hm
  unfold Tile.Construction.Prefix.EvenRoute.spellMoves at hm
  obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
  exact spelled_rejects t (hx (q,t) ht)

theorem nonreader_seg_rejects (s : State) (b : Bool)
    (X : Tile.Construction.Prefix.EvenRoute.Seg) (hX : X ≠ .reader) :
    ∀ m ∈ Tile.Construction.Prefix.EvenRoute.seg s b X, RejectsQueries m.2 := by
  cases X with
  | reader => exact False.elim (hX rfl)
  | store =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    exact nativeStore_noKey s b q t (shiftedStore_noKey s b q t ht)
  | double =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    split_ifs at hm
    · unfold Tile.Construction.Prefix.EvenStation.doublePiece at hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact double_noKey s b i
    · simp at hm
  | ret =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    exact nativeReturn_noKey s b q t (shiftedReturn_noKey s b q t ht)
  | lo =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    exact nativeLo_noKey s b q t (shiftedLo_noKey s b q t ht)
  | marker =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    split_ifs at hm
    · unfold Tile.Construction.Prefix.Tail.markerPiece at hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact marker_noKey (step s b).2 i
    · simp at hm
  | detour =>
    intro m hm
    change m ∈ (if isTrigger s b then Tile.Construction.Prefix.EvenStation.detourPiece else [])
        at hm
    split_ifs at hm
    · unfold Tile.Construction.Prefix.EvenStation.detourPiece at hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact detour_rejects i
    · simp at hm
  | guide =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    unfold patchedGuidePiece at hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    unfold guidePiece at ht
    obtain ⟨i, hi, he⟩ := List.mem_map.mp ht
    cases he
    exact guide_noKey s b _ i
  | fork =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    have he := List.mem_singleton.mp hm
    subst m
    exact fork_noKey s b

theorem route_reader_or_rejects (s : State) (b : Bool)
    (m : PhysicalMove 3 String) (hm : m ∈ Tile.Construction.Prefix.EvenRoute.route s b) :
    (∃ r : Role, m.2 = spellTile (reader s b r)) ∨ RejectsQueries m.2 := by
  rw [Tile.Construction.Prefix.EvenRoute.route_eq] at hm
  simp only [List.mem_append] at hm
  rcases hm with (((((((hm | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm
  · simp only [Tile.Construction.Prefix.EvenRoute.seg,
      Tile.Construction.Prefix.EvenRoute.spellMoves, List.map_map] at hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact Or.inl ⟨r,rfl⟩
  · exact Or.inr (nonreader_seg_rejects s b .store (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .double (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .ret (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .lo (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .marker (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .detour (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .guide (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .fork (by intro h; cases h) m hm)

theorem family_query_unique (s : State) (b : Bool) (k : Edge)
    (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (hf : x (out b k).opposite = some (evenSpell (readerQuery s b k))) :
    x = spellTile (reader s b (targetRole k)) := by
  obtain ⟨s',b',j,hj,he⟩ := (Tile.Construction.Prefix.EvenRoute.mem_family_iff x).mp hx
  have hm : (Tile.Construction.Prefix.EvenRoute.route s' b')[j] ∈
      Tile.Construction.Prefix.EvenRoute.route s' b' := List.getElem_mem hj
  have hf0 : ((Tile.Construction.Prefix.EvenRoute.route s' b')[j]).2 (out b k).opposite =
      some (evenSpell (readerQuery s b k)) := by
    rw [he]
    exact hf
  rcases route_reader_or_rejects s' b' _ hm with ⟨r,hr⟩ | hn
  · have hf1 : spellTile (reader s' b' r) (out b k).opposite =
        some (evenSpell (readerQuery s b k)) := by
      rw [← hr]
      exact hf0
    have htyped := (Tile.Construction.Prefix.EvenRoute.spell_face_iff
      (reader s' b' r) (out b k).opposite (readerQuery s b k)).mp hf1
    have ht := reader_typed_unique s s' b b' k r htyped
    exact he.symm.trans (hr.trans (congrArg spellTile ht))
  · exact False.elim (hn s b k (out b k).opposite hf0)

theorem reader_mem (s : State) (b : Bool) (r : Role) :
    spellTile (reader s b r) ∈ Tile.Construction.Prefix.EvenStation.family.stock := by
  have hr : r ∈ Tile.Construction.Prefix.EvenRoute.readerRoles := by
    cases r <;> simp [Tile.Construction.Prefix.EvenRoute.readerRoles]
  have hseg : (readerPos b r, spellTile (reader s b r)) ∈
      Tile.Construction.Prefix.EvenRoute.seg s b .reader := by
    simp only [Tile.Construction.Prefix.EvenRoute.seg,
      Tile.Construction.Prefix.EvenRoute.spellMoves, List.map_map]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hroute : (readerPos b r, spellTile (reader s b r)) ∈
      Tile.Construction.Prefix.EvenRoute.route s b := by
    rw [Tile.Construction.Prefix.EvenRoute.route_split s b .reader]
    simp only [Tile.Construction.Prefix.EvenRoute.before, List.nil_append]
    exact List.mem_append_left _ hseg
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hroute
  exact (Tile.Construction.Prefix.EvenRoute.mem_family_iff _).mpr
    ⟨s,b,j,hj,congrArg Prod.snd he⟩

/-- Equivalent explicit-Some form; the query/output identity is reader_output. -/
theorem reader_query_fibre (s : State) (b : Bool) (k : Edge) :
    Tile.Construction.Prefix.EvenStation.family.fibre (out b k).opposite
      (some (evenSpell (readerQuery s b k))) =
      {spellTile (reader s b (targetRole k))} := by
  classical
  ext x
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨hx,hf⟩
    exact family_query_unique s b k x hx hf
  · rintro rfl
    exact ⟨reader_mem s b (targetRole k), reader_input s b k⟩

end

end Tile.Construction.Prefix.EvenReaderRoute



end

-- source: Tile.Construction.Prefix.EvenReaderGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

/-- Exact original reader entry at every one of its eight ordinals. -/
theorem reader_cell (s : State) (b : Bool) (i : Fin 8) :
    cell s b i.val =
      (readerPos b (readerRoles[i.val]),
        Tile.Construction.Prefix.EvenStation.spellTile
          (Tile.Construction.Prefix.EvenStation.reader s b (readerRoles[i.val]))) := by
  have bound : i.val < (seg s b .reader).length := by
    simpa only [seg, spellMoves, List.length_map, readerRoles, List.length_cons,
      List.length_nil] using i.isLt
  have entry := cell_seg s b .reader i.val bound
  simpa only [segStart, before, List.length_nil, Nat.zero_add, seg, spellMoves,
    List.getElem_map] using entry

theorem source_ordinal (k : Edge) : ordinal k < 8 := by cases k <;> decide

theorem next_ordinal (k : Edge) : ordinal k + 1 < 8 := by cases k <;> decide

/-- The source edge's current cell is the same full emitted reader move. -/
theorem reader_current (s : State) (b : Bool) (k : Edge) :
    cell s b (ordinal k) =
      (readerPos b (sourceRole k), Tile.Construction.Prefix.EvenStation.spellTile
        (Tile.Construction.Prefix.EvenStation.reader s b (sourceRole k))) := by
  have entry := reader_cell s b ⟨ordinal k, source_ordinal k⟩
  cases k <;> exact entry

/-- The next cell is the original chronological reader successor. -/
theorem reader_next (s : State) (b : Bool) (k : Edge) :
    cell s b (ordinal k + 1) =
      (readerPos b (targetRole k), Tile.Construction.Prefix.EvenStation.spellTile
        (Tile.Construction.Prefix.EvenStation.reader s b (targetRole k))) := by
  have entry := reader_cell s b ⟨ordinal k + 1, next_ordinal k⟩
  cases k <;> exact entry

/-- The reader's source positions step along the reader's own output faces. -/
theorem readerPos_step (b : Bool) (k : Edge) :
    nbr (readerPos b (sourceRole k)) (out b k) = readerPos b (targetRole k) := by
  cases k <;> cases b <;> decide

/-- Source constructor geometry, independent of semantic-state enumeration. -/
theorem reader_step (s : State) (b : Bool) (k : Edge) :
    nbr (cell s b (ordinal k)).1 (out b k) = (cell s b (ordinal k + 1)).1 := by
  rw [reader_current, reader_next]
  exact readerPos_step b k

/-- The interface's geometrically chosen output is the original source output. -/
theorem reader_outDir (s : State) (b : Bool) (k : Edge) :
    outDir s b (ordinal k) = out b k := outDir_eq (reader_step s b k)

/-- The first original even reader exposes the original incoming zm face. -/
theorem reader_lu_input (s : State) (b : Bool) :
    (cell s b 0).2 zm ≠ none := by
  change (cell s b (ordinal .lu)).2 zm ≠ none
  rw [reader_current]
  apply (spellTile_blank _ _).not.mpr
  by_cases head : s = .head <;>
    simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile, sourceRole, head, zm,
        xp]

end Tile.Construction.Prefix.EvenReaderGeometry



end

-- source: Tile.Construction.Prefix.EvenStoreStart
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreStart

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.Guide (guideTile guidePiece)

open Tile.Construction.Prefix.EvenStation (reader native evenSpell spellTile family doubleTile doublePiece detour detourTile detourPiece backwriteIn backwriteResume backwriteEdge)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling (labelSpell)

theorem rawStore_eq (s : State) (b : Bool) :
    rawStorePiece false s b = rawFront s b ++ rawRun s b ++ evenTerminal false s b := by
  simp [rawStorePiece,rawFront,rawRun,storeX,List.append_assoc]

theorem start_below (b w : Bool) : sourceStartY b < sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem start_ne_shift_site (b : Bool) (z : Int) :
    pos 0 (sourceStartY b) 0 ≠ pos (storeX false) z 2 := by
  intro h
  have hz := congrArg (fun q : Position 3 => q 2) h
  change (0 : Int) = 2 at hz
  omega

theorem startCell_position (s : State) (b : Bool) :
    (startCell s b).1 = pos 0 (sourceStartY b) 0 := by
  change pos 0 (sourceStartY b +
    if sourceStoreY (step s b).1 ≤ sourceStartY b then 1 else 0) 0 = _
  simp only [if_neg (not_le_of_gt (start_below b (step s b).1)), add_zero]

theorem rawStore_prefix (s : State) (b : Bool) :
    ∃ rest, rawStorePiece false s b =
      (pos 0 (sourceStartY b) 0, startTile false s b) :: rest := by
  refine ⟨[(pos 0 (sourceStartY b) 1, bridgeStartTile false s b),
    (pos 0 (sourceStartY b) 2, northCornerTile false s b)] ++
      rawRun s b ++ evenTerminal false s b, ?_⟩
  exact rawStore_eq s b

theorem store_prefix (s : State) (b : Bool) :
    ∃ rest, seg s b .store =
      ((startCell s b).1, spellTile (startCell s b).2) :: rest := by
  obtain ⟨rawRest, hr⟩ := rawStore_prefix s b
  have shifted_prefix : ∃ rest, shiftedStorePiece false s b =
      (northShift (sourceStoreY (step s b).1) (pos 0 (sourceStartY b) 0),
        shiftedStoreTile false s b (pos 0 (sourceStartY b) 0)
          (startTile false s b)) :: rest := by
    dsimp only [shiftedStorePiece]
    rw [hr, List.flatMap_cons]
    dsimp only
    rw [if_neg (start_ne_shift_site b (sourceStoreY (step s b).1))]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ := shifted_prefix
  refine ⟨spellMoves (rest.map (fun (q, t) =>
    (q, nativeStoreTile false s b q t))), ?_⟩
  simp only [seg, spellMoves, hrest, List.map_cons, startCell]

theorem store_nonempty (s : State) (b : Bool) :
    0 < (seg s b .store).length := by
  obtain ⟨rest, hr⟩ := store_prefix s b
  rw [hr]
  exact Nat.zero_lt_succ _

theorem store_start_index (s : State) (b : Bool) :
    segStart s b .store = 8 := by
  simp [segStart, before, seg, spellMoves, readerRoles]

theorem store_cell (s : State) (b : Bool) :
    cell s b 8 = ((startCell s b).1, spellTile (startCell s b).2) := by
  obtain ⟨rest, hr⟩ := store_prefix s b
  have h := cell_seg s b .store 0 (store_nonempty s b)
  rw [store_start_index, Nat.add_zero] at h
  simpa only [hr, List.getElem_cons_zero] using h

theorem branchLow_cell (s : State) (b : Bool) :
    cell s b 7 = (readerPos b .branchLow,
      spellTile (reader s b .branchLow)) :=
  Tile.Construction.Prefix.EvenReaderGeometry.reader_next s b .back

/-- The low branch cell steps west onto the store start, for either read bit. -/
theorem branchLow_pos_step (b : Bool) :
    nbr (readerPos b .branchLow) xm = pos 0 (sourceStartY b) 0 := by
  cases b <;> decide

theorem branchLow_step (s : State) (b : Bool) :
    nbr (cell s b 7).1 xm = (cell s b 8).1 := by
  rw [branchLow_cell, store_cell, startCell_position]
  exact branchLow_pos_step b

theorem branchLow_outDir (s : State) (b : Bool) :
    outDir s b 7 = xm := outDir_eq (branchLow_step s b)

end Tile.Construction.Prefix.EvenStoreStart



end

-- source: Tile.Construction.Prefix.EvenStoreReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile)

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

theorem source_bounds (b w : Bool) :
    12 ≤ northRunCount b w ∧
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w ∧
    sourceStartY b < sourceStoreY w - 1 := by
  cases b <;> cases w <;> decide

theorem input_face (s : State) (b : Bool) (r : StoreRole) :
    tile s b r (input r) = some (inputPort s b r) := by simp [tile,tile2]

theorem roles_length (s : State) (b : Bool) : (roles s b).length = count s b+9 := by
  simp [roles] <;> omega

theorem ordinal_bound (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    ordinal s b r < count s b+9 := by
  cases r <;> simp only [ordinal,Valid] at * <;> omega

theorem role_of_ordinal (s : State) (b : Bool) (i : Nat) (hi : i<count s b+9) :
    ∃ r, Valid s b r ∧ ordinal s b r=i := by
  by_cases h0 : i=0
  · exact ⟨.start,trivial,h0.symm⟩
  by_cases h1 : i=1
  · exact ⟨.up,trivial,h1.symm⟩
  by_cases h2 : i=2
  · exact ⟨.corner,trivial,h2.symm⟩
  by_cases hn : i<count s b+3
  · exact ⟨.run (i-3),by dsimp [Valid]; omega,by dsimp [ordinal]; omega⟩
  have hcases : i=count s b+3 ∨ i=count s b+4 ∨ i=count s b+5 ∨
      i=count s b+6 ∨ i=count s b+7 ∨ i=count s b+8 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact ⟨.bridge,trivial,h.symm⟩
  · exact ⟨.turn,trivial,h.symm⟩
  · exact ⟨.jog,trivial,h.symm⟩
  · exact ⟨.dropTop,trivial,h.symm⟩
  · exact ⟨.drop,trivial,h.symm⟩
  · exact ⟨.last,trivial,h.symm⟩

theorem pos_eq_iff (x y z x' y' z' : Int) :
    pos x y z = pos x' y' z' ↔ x=x' ∧ y=y' ∧ z=z' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0,
      by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem northShift_pos (y x a z : Int) :
    northShift y (pos x a z) = pos x (a + if y≤a then 1 else 0) z := rfl

theorem wrap_pair (s : State) (d e : Direction 3) (l m : Label) :
    wrapNative s (tile2 d l e m) = tile2 d (wrapped s l) e (wrapped s m) := by
  funext f
  cases h : hasTail s <;> by_cases hd : f=d <;> by_cases he : f=e <;>
    simp [wrapNative,wrapped,h,tile2,hd,he] <;> split_ifs <;> rfl

theorem native_away (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hq : q ≠ storeSite s b) : nativeStoreTile false s b q t = wrapNative s t := by
  funext e
  simp [nativeStoreTile,hq]

theorem native_flatMap (s : State) (b : Bool) :
    (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t)) =
      (rawStorePiece false s b).flatMap (liftRaw s b) := by
  have generic {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ) :
      (l.flatMap f).map g = l.flatMap (fun a => (f a).map g) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons,List.map_append,ih]
  rw [shiftedStorePiece,generic]
  apply congrArg (fun f => (rawStorePiece false s b).flatMap f)
  funext a
  rcases a with ⟨q,t⟩
  simp only [liftRaw,storeX,Bool.false_eq_true,if_false,height]
  by_cases hq : q=pos 0 (sourceStoreY (step s b).1) 2 <;>
    simp only [hq,if_true,if_false,List.map_cons,List.map_nil]

theorem lift_front (s : State) (b : Bool) :
    (Tile.Construction.Prefix.EvenStoreStart.rawFront s b).flatMap (liftRaw s b) =
      [move s b .start,move s b .up,move s b .corner] := by
  have h := source_bounds b (step s b).1
  have low : ¬ height s b ≤ sourceStartY b := by dsimp [height]; omega
  have ne : sourceStartY b ≠ height s b := by dsimp [height]; omega
  have ne' : sourceStartY b ≠ height s b-1 := by dsimp [height]; omega
  have patched (z : Int) (t : PhysicalTile 3 Label) :
      shiftedStoreTile false s b (pos 0 (sourceStartY b) z) t = t := by
    funext e
    simp [shiftedStoreTile,storeX,pos_eq_iff,ne,ne']
  have native (z : Int) (t : PhysicalTile 3 Label) :
      nativeStoreTile false s b (pos 0 (sourceStartY b) z) t = wrapNative s t := by
    apply native_away
    simp [storeSite,pos_eq_iff]
  simp only [Tile.Construction.Prefix.EvenStoreStart.rawFront,List.flatMap_cons,List.flatMap_nil,
    liftRaw,northShift_pos,if_neg low,add_zero,patched,native,
    show ¬pos 0 (sourceStartY b) 0=pos 0 (height s b) 2 by simp [pos_eq_iff],
    show ¬pos 0 (sourceStartY b) 1=pos 0 (height s b) 2 by simp [pos_eq_iff],
    show ¬pos 0 (sourceStartY b) 2=pos 0 (height s b) 2 by simp [pos_eq_iff,ne],
    if_false,List.singleton_append,List.cons_append,List.nil_append]
  simp only [startTile,Bool.false_eq_true,if_false,bridgeStartTile,northCornerTile,
    wrap_pair,move,position,tile,input,output,inputPort,query]

theorem lift_run (s : State) (b : Bool) (j : Fin (count s b)) :
    liftRaw s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2,northRunTile false s b j) =
      [move s b (.run j.val)] := by
  have h := source_bounds b (step s b).1
  have low : sourceStartY b+1+(j.val:Int) < height s b := by
    have hj := j.isLt
    dsimp [height,count] at *
    omega
  have below : sourceStartY b+1+(j.val:Int)=height s b-1 ↔ j.val+1=count s b := by
    dsimp [height,count] at *
    omega
  have shift : northShift (height s b) (pos 0 (sourceStartY b+1+(j.val:Int)) 2) =
      pos 0 (sourceStartY b+1+(j.val:Int)) 2 := by
    simp [northShift_pos,not_le_of_gt low]
  have native (t : PhysicalTile 3 Label) :
      nativeStoreTile false s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2) t =
        wrapNative s t := by
    apply native_away
    simp [storeSite,pos_eq_iff]
  have shiftTile :
      shiftedStoreTile false s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2)
        (northRunTile false s b j) =
      tile2 ym (.north (.northPath (trans s b) j.val)) yp
        (if j.val+1<count s b then .north (.northPath (trans s b) (j.val+1))
          else .north (.bridge (trans s b) 0 false)) := by
    funext e
    by_cases hj : j.val+1<count s b
    · have hn : j.val+1≠count s b := by omega
      simp [shiftedStoreTile,storeX,pos_eq_iff,below,ne_of_lt low,hn,
        northRunTile,tile2,hj]
    · have heq : j.val+1=count s b := by have := j.isLt; omega
      by_cases he : e=yp
      · subst e
        simp [shiftedStoreTile,storeX,pos_eq_iff,below,heq,tile2,hj,yp,ym]
      · simp [shiftedStoreTile,storeX,pos_eq_iff,below,ne_of_lt low,he,
          northRunTile,tile2,hj]
  simp only [liftRaw,shift,shiftTile,native,
    show ¬pos 0 (sourceStartY b+1+(j.val:Int)) 2=pos 0 (height s b) 2 by
      simp [pos_eq_iff,ne_of_lt low],if_false]
  rw [wrap_pair]
  by_cases hj : j.val+1<count s b <;>
    simp [move,position,tile,input,output,inputPort,query,hj]

theorem lift_terminal (s : State) (b : Bool) :
    (evenTerminal false s b).flatMap (liftRaw s b) =
      [move s b .bridge,move s b .turn,move s b .jog,
       move s b .dropTop,move s b .drop,move s b .last] := by
  have shift (x z : Int) : northShift (height s b) (pos x (height s b) z) =
      pos x (height s b+1) z := by simp [northShift_pos]
  have away (x z : Int) (t : PhysicalTile 3 Label)
      (h : ¬(x=2 ∧ z=0)) :
      nativeStoreTile false s b (pos x (height s b+1) z) t=wrapNative s t := by
    apply native_away
    simpa [storeSite,pos_eq_iff] using h
  have bridgeNative : nativeStoreTile false s b (storeBridge false s b).1
      (storeBridge false s b).2=wrapNative s (storeBridge false s b).2 := by
    apply native_away
    simp [storeBridge,storeSite,storeX,pos_eq_iff]
  have shiftTile (x z : Int) (t : PhysicalTile 3 Label) :
      shiftedStoreTile false s b (pos x (height s b) z) t =
        fun e => if x=0 ∧ z=2 ∧ e=ym then
          some (.north (.bridge (trans s b) 0 true)) else t e := by
    funext e
    have hy : height s b≠height s b-1 := by omega
    simp [shiftedStoreTile,storeX,pos_eq_iff,hy,and_assoc,trans]
  have lastNative :
      nativeStoreTile false s b (pos 2 (height s b+1) 0)
        (tile2 zp (.north (.evenDrop (trans s b) 1)) xp
          (.north (.returnPath (trans s b) 0))) = tile s b .last := by
    funext e
    cases ht : hasTail s <;> by_cases hz : e=zp <;> by_cases hx : e=xp <;>
      by_cases hm : e=zm <;>
      simp_all [nativeStoreTile,storeSite,wrapNative,wrapped,tile,tile2,
        input,output,inputPort,query,ht,xp,zp,zm]
  simp only [evenTerminal,List.flatMap_cons,List.flatMap_nil,liftRaw,shift,
    shiftTile,storeX,bridgeNative]
  simp only [pos_eq_iff]
  simp only [show (0:Int)≠2 by decide,show (1:Int)≠0 by decide,
    show (1:Int)≠2 by decide,show (2:Int)≠0 by decide,
    and_self,true_and,and_true,false_and,and_false,if_true,if_false,
    List.cons_append,List.nil_append]
  have no00 : ¬((0:Int)=2 ∧ (2:Int)=0) := by decide
  have no12 : ¬((1:Int)=2 ∧ (2:Int)=0) := by decide
  have no22 : ¬((2:Int)=2 ∧ (2:Int)=0) := by decide
  have no21 : ¬((2:Int)=2 ∧ (1:Int)=0) := by decide
  have away02 := fun t => away 0 2 t no00
  have away12 := fun t => away 1 2 t no12
  have away22 := fun t => away 2 2 t no22
  have away21 := fun t => away 2 1 t no21
  simp only [away02,away12,away22,away21]
  have first : (fun e => if e=ym then some (.north (.bridge (trans s b) 0 true))
      else tile2 ym (.north (.northPath (trans s b) (count s b))) xp
        (.north (.evenJog (trans s b) 0)) e) =
      tile2 ym (.north (.bridge (trans s b) 0 true)) xp
        (.north (.evenJog (trans s b) 0)) := by
    funext e; simp only [tile2]; split_ifs <;> rfl
  rw [first,lastNative]
  simp [storeBridge,wrap_pair,move,position,tile,input,output,inputPort,query,storeX]

theorem store_source (s : State) (b : Bool) :
    (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t)) = (roles s b).map (move s b) := by
  rw [native_flatMap,Tile.Construction.Prefix.EvenStoreStart.rawStore_eq]
  simp only [List.flatMap_append,lift_front,lift_terminal]
  have run : (Tile.Construction.Prefix.EvenStoreStart.rawRun s b).flatMap (liftRaw s b) =
      (List.finRange (count s b)).map (fun j => move s b (.run j.val)) := by
    change ((List.finRange (count s b)).map _).flatMap _ = _
    rw [List.flatMap_map]
    have hf : (fun j : Fin (count s b) => liftRaw s b
        (pos 0 (sourceStartY b+1+(j.val:Int)) 2,northRunTile false s b j)) =
        fun j => [move s b (.run j.val)] := by funext j; exact lift_run s b j
    rw [hf]
    have singleton_map {α β : Type} (l : List α) (f : α → β) :
        (l.flatMap fun x => [f x]) = l.map f := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons,List.map_cons,List.singleton_append,ih]
    exact singleton_map _ _
  rw [run]
  simp [roles,List.map_append,List.map_map]

theorem store_segment (s : State) (b : Bool) :
    seg s b .store = (roles s b).map (spelledMove s b) := by
  simp only [seg,spellMoves,store_source,List.map_map] <;> rfl

theorem store_length (s : State) (b : Bool) :
    (seg s b .store).length=count s b+9 := by rw [store_segment,List.length_map,roles_length]

theorem roles_index (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    (roles s b)[ordinal s b r]?=some r := by
  have hc := (source_bounds b (step s b).1).1
  cases r with
  | run j =>
    have hj : j<count s b := hr
    have hmap : j<((List.finRange (count s b)).map (fun j => StoreRole.run j.val)).length := by
      simpa using hj
    simp only [roles,ordinal,List.append_assoc]
    rw [List.getElem?_append_right (by simp <;> omega)]
    simp only [List.length_cons,List.length_nil]
    rw [show 3+j-3=j by omega,List.getElem?_append_left hmap,
      List.getElem?_eq_getElem hmap]
    simp
  | _ =>
    simp only [roles,ordinal,List.append_assoc,List.getElem?_append,
      List.length_cons,List.length_nil,List.length_map,List.length_finRange] <;>
      (split_ifs <;> first | (exfalso; omega) | (simp_all <;> omega))

theorem cell_role (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    cell s b (8+ordinal s b r)=spelledMove s b r := by
  have bound : ordinal s b r < (seg s b .store).length := by
    rw [store_length]; exact ordinal_bound s b r hr
  have h := cell_seg s b .store (ordinal s b r) bound
  rw [Tile.Construction.Prefix.EvenStoreStart.store_start_index] at h
  have hh : (seg s b .store)[ordinal s b r]?=some (spelledMove s b r) := by
    rw [store_segment,List.getElem?_map,roles_index s b r hr] <;> rfl
  rw [List.getElem?_eq_getElem bound] at hh
  exact h.trans (Option.some.inj hh)

theorem next_valid (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    Valid s b (nextRole s b r) := by
  cases r with
  | corner =>
    change 0<count s b
    have hc : 12≤count s b := (source_bounds b (step s b).1).1
    omega
  | run j =>
    simp only [nextRole]
    split_ifs with hj
    · exact hj
    · trivial
  | _ => trivial

theorem next_ordinal (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r)
    (hne : r≠.last) : ordinal s b (nextRole s b r)=ordinal s b r+1 := by
  cases r <;> simp only [nextRole,ordinal,Valid] at * <;> try contradiction
  all_goals try omega
  split_ifs <;> simp only [ordinal] <;> omega

theorem doubleFirst_position (s : State) (b : Bool) :
    (doubleFirst s b).1=pos 2 (height s b+1) (-1) := by
  simp [doubleFirst,Tile.Construction.Prefix.EvenStation.doublePoint,
      Tile.Construction.Prefix.EvenStation.doublePoints]

theorem returnFirst_position (s : State) (b : Bool) :
    (returnFirst s b).1=pos 3 (height s b+1) 0 := by
  cases hw : (step s b).1 <;>
    simp [returnFirst,returnPoint,returnPoints,evenReturnPoints,hw,height,sourceStoreY,
      northShift_pos]

theorem returnFirst_faces (s : State) (b : Bool) (ht : hasTail s=false) :
    (returnFirst s b).2=tile2 xm (.north (.returnPath (trans s b) 0))
      (if (step s b).1 then yp else zp) (.north (.returnPath (trans s b) 1)) := by
  funext d
  cases hw : (step s b).1 <;>
    simp [returnFirst,nativeReturnTile,wrapNative,ht,shiftedReturnTile,crossesDown,crossesIn,
      returnTile,returnPoint,returnPoints,evenReturnPoints,predecessor,successor,toward,
      hw,sourceStoreY,tile2]

theorem finRange_map_prefix {α : Type} (n : Nat) (hn : 0<n) (f : Fin n → α) :
    ∃ rest, (List.finRange n).map f=f ⟨0,hn⟩::rest := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ,List.map_cons]
    exact ⟨_,rfl⟩

theorem finRange_flatMap_prefix {α : Type} (n : Nat) (hn : 0<n)
    (f : Fin n → List α) (a : α) (l : List α) (hf : f ⟨0,hn⟩=a::l) :
    ∃ rest, (List.finRange n).flatMap f=a::rest := by
  cases n with
  | zero => omega
  | succ n =>
    have hz : (0 : Fin (n+1))=⟨0,hn⟩ := Fin.ext (by simp)
    have hf0 : f (0 : Fin (n+1))=a::l := (congrArg f hz).trans hf
    rw [List.finRange_succ,List.flatMap_cons,hf0]
    exact ⟨_,rfl⟩

theorem double_prefix (s : State) (b : Bool) :
    ∃ rest, Tile.Construction.Prefix.EvenStation.doublePiece s b=doubleFirst s b::rest := by
  let f : Fin 28 → PhysicalMove 3 Label := fun i =>
    let pt := Tile.Construction.Prefix.EvenStation.doublePoint (height s b+1) i
    (pos pt.1 pt.2.1 pt.2.2,Tile.Construction.Prefix.EvenStation.doubleTile s b i)
  have h := finRange_map_prefix 28 (by decide) f
  have hz : (⟨0, by decide⟩ : Fin 28) = 0 := Fin.ext (by simp)
  rw [hz] at h
  simpa only [Tile.Construction.Prefix.EvenStation.doublePiece,doubleFirst,height,f] using h

theorem return_prefix (s : State) (b : Bool) :
    ∃ rest, (shiftedReturnPiece false s b).map (fun (q,t) =>
      (q,nativeReturnTile false s b q t))=returnFirst s b::rest := by
  have firstNotDown : crossesDown false (step s b).1 ⟨0,return_count_pos _⟩=false := by
    cases hw : (step s b).1 <;>
      simp [crossesDown,returnPoint,returnPoints,evenReturnPoints,successor,hw,sourceStoreY]
  have head : ∃ rest, shiftedReturnPiece false s b =
      (let i : Fin (returnPoints false (step s b).1).length := ⟨0,return_count_pos _⟩
       let pt := returnPoint false (step s b).1 i
       (northShift (height s b) (pos pt.1 pt.2.1 pt.2.2),shiftedReturnTile false s b i))::rest := by
    unfold shiftedReturnPiece
    apply finRange_flatMap_prefix _ (return_count_pos _) _ _ []
    simp only [firstNotDown,Bool.false_eq_true,if_false]
  obtain ⟨rest,he⟩ := head
  rw [he,List.map_cons]
  exact ⟨_,rfl⟩

theorem after_store_prefix (s : State) (b : Bool) :
    ∃ rest, after s b .store=spellMove (exitMove s b)::rest := by
  cases ht : hasTail s with
  | true =>
    obtain ⟨rest,he⟩ := double_prefix s b
    simp only [after,seg,exitMove,ht,if_true,spellMoves,he,List.map_cons,List.cons_append]
    exact ⟨_,rfl⟩
  | false =>
    obtain ⟨rest,he⟩ := return_prefix s b
    simp only [after,seg,exitMove,ht,Bool.false_eq_true,if_false,spellMoves,List.map_nil,
      List.nil_append,he,List.map_cons,List.cons_append]
    exact ⟨_,rfl⟩

theorem cell_exit (s : State) (b : Bool) :
    cell s b (8+(count s b+9))=spellMove (exitMove s b) := by
  obtain ⟨rest,he⟩ := after_store_prefix s b
  unfold cell
  rw [route_split s b .store,he]
  have hbefore : (before s b .store).length=8 :=
    Tile.Construction.Prefix.EvenStoreStart.store_start_index s b
  rw [List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (by rw [hbefore]; omega)]
  rw [hbefore,show 8+(count s b+9)-8=count s b+9 by omega,
    List.getElem?_append_right (by rw [store_length])]
  rw [store_length,Nat.sub_self,List.getElem?_cons_zero] <;> rfl

theorem cell_next (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    cell s b (8+ordinal s b r+1)=spellMove (nextMove s b r) := by
  by_cases he : r=.last
  · subst r
    rw [show 8+ordinal s b .last+1=8+(count s b+9) by simp only [ordinal]; omega,cell_exit] <;> rfl
  · have h := cell_role s b (nextRole s b r) (next_valid s b r hr)
    rw [next_ordinal s b r hr he] at h
    simpa only [nextMove,if_neg he,Nat.add_assoc,spelledMove,spellMove,move] using h

theorem role_geometry (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    nbr (position s b r) (output s r)=(nextMove s b r).1 := by
  have hc := source_bounds b (step s b).1
  cases r with
  | run j =>
    have hj : j<count s b := hr
    by_cases hn : j+1<count s b
    · simp only [nextMove,nextRole,hn,if_true,if_false,move,position,output] <;>
        (ext axis; fin_cases axis <;>
          simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
            xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)
    · have he : sourceStartY b+1+(j:Int)+1=height s b := by dsimp [height,count] at *; omega
      simp only [nextMove,nextRole,hn,if_true,if_false,move,position,output] <;>
        (ext axis; fin_cases axis <;>
          simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
            xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)
  | last =>
    simp only [nextMove,if_pos rfl,exitMove,output,position]
    cases ht : hasTail s <;> simp only [ht,Bool.false_eq_true,if_true,if_false]
    · rw [returnFirst_position]
      ext axis; fin_cases axis <;> simp [nbr,Position.translate,pos,Direction.step,
          AxisSign.coefficient,
        xp,xm,yp,ym,zp,zm]
    · rw [doubleFirst_position]
      ext axis; fin_cases axis <;> simp [nbr,Position.translate,pos,Direction.step,
          AxisSign.coefficient,
        xp,xm,yp,ym,zp,zm]
  | _ =>
    simp only [nextMove,nextRole,move,position,output] <;>
      (ext axis; fin_cases axis <;>
        simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
            xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)

theorem role_outDir (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    outDir s b (8+ordinal s b r)=output s r := by
  apply outDir_eq
  rw [cell_role s b r hr,cell_next s b r hr]
  exact role_geometry s b r hr

theorem role_inDir (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    inDir s b (8+ordinal s b r)=input r := by
  have hc := (source_bounds b (step s b).1).1
  have prev (a c : StoreRole) (ha : Valid s b a)
      (hindex : 8+ordinal s b c=(8+ordinal s b a)+1)
      (hdir : (output s a).opposite=input c) :
      inDir s b (8+ordinal s b c)=input c := by
    rw [hindex]
    change (outDir s b (8+ordinal s b a)).opposite=_
    rw [role_outDir s b a ha,hdir]
  cases r with
  | start =>
    change (outDir s b 7).opposite=xp
    rw [Tile.Construction.Prefix.EvenStoreStart.branchLow_outDir] <;> rfl
  | up => exact prev .start .up trivial rfl rfl
  | corner => exact prev .up .corner trivial rfl rfl
  | run j =>
    cases j with
    | zero => exact prev .corner (.run 0) trivial rfl rfl
    | succ j =>
      exact prev (.run j) (.run (j+1)) (by dsimp [Valid] at *; omega)
        (by simp only [ordinal]; omega) rfl
  | bridge =>
    exact prev (.run (count s b-1)) .bridge (by dsimp only [Valid,count]; omega)
      (by simp only [ordinal,count]; omega) rfl
  | turn => exact prev .bridge .turn trivial (by simp only [ordinal]; omega) rfl
  | jog => exact prev .turn .jog trivial (by simp only [ordinal]; omega) rfl
  | dropTop => exact prev .jog .dropTop trivial (by simp only [ordinal]; omega) rfl
  | drop => exact prev .dropTop .drop trivial (by simp only [ordinal]; omega) rfl
  | last => exact prev .drop .last trivial (by simp only [ordinal]; omega) rfl

end Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenStoreReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Recover the exact original source role and its chronological directions.
The role index is derived from the actual STORE ordinal. -/
theorem store_source_spec (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .store).length) :
    ∃ r : StoreRole, Valid s b r ∧ ordinal s b r = i ∧
      cell s b (segStart s b .store + i) = spelledMove s b r ∧
      inDir s b (segStart s b .store + i) = NativeGeometry.input r ∧
      outDir s b (segStart s b .store + i) = output s r := by
  rw [store_length] at hi
  obtain ⟨r, hr, he⟩ := role_of_ordinal s b i hi
  refine ⟨r, hr, he, ?_, ?_, ?_⟩
  · rw [Tile.Construction.Prefix.EvenStoreStart.store_start_index, ← he]
    exact cell_role s b r hr
  · rw [Tile.Construction.Prefix.EvenStoreStart.store_start_index, ← he]
    exact role_inDir s b r hr
  · rw [Tile.Construction.Prefix.EvenStoreStart.store_start_index, ← he]
    exact role_outDir s b r hr

end Tile.Construction.Prefix.EvenStoreReceivers



end

-- source: Tile.Construction.Prefix.EvenLoMarkerReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.OutputLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute (evenSpell_injective)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

end Tile.Construction.Prefix.EvenLoMarkerReceivers.OutputLabels

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

theorem lo_input_ne_output (s : State) (b : Bool) (r : LoRole) :
    xm ≠ lo_output s b r := by
  cases r <;> simp only [lo_output]
  all_goals first | exact (by decide) | (split_ifs <;> decide)

theorem lo_input_face (s : State) (b : Bool) (r : LoRole) :
    lo_tile s b r xm = some (lo_inputPort s b r) := by
  simp only [lo_tile, tile2, if_pos rfl, if_true]

theorem lo_output_face (s : State) (b : Bool) (r : LoRole) :
    lo_tile s b r (lo_output s b r) = some (lo_query s b r) := by
  simp only [lo_tile, tile2, if_neg (lo_input_ne_output s b r).symm,
    if_pos rfl, if_true]

theorem lo_shift (w : Bool) (x : Int) :
    northShift (sourceStoreY w) (pos x 1 0) = pos x 1 0 := by
  cases w <;> rfl

theorem lo_native_first (s : State) (b : Bool) :
    nativeLoTile false s b (pos 5 1 0)
      (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1))) = lo_tile s b .first := by
  have hp : pos 5 1 0 ≠ pos 7 1 0 := by
    intro he
    have hx := ((Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.pos_eq_iff
      5 1 0 7 1 0).mp he).1
    omega
  simp only [nativeLoTile, hp, decide_false, Bool.false_and,
    Bool.false_eq_true, if_false]
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair s _ _ _ _

theorem lo_native_middle (s : State) (b : Bool) :
    nativeLoTile false s b (pos 6 1 0)
      (tile2 xm (.north (.lo false (step s b).2 1))
        xp (.north (.lo false (step s b).2 2))) = lo_tile s b .middle := by
  have hp : pos 6 1 0 ≠ pos 7 1 0 := by
    intro he
    have hx := ((Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.pos_eq_iff
      6 1 0 7 1 0).mp he).1
    omega
  simp only [nativeLoTile, hp, decide_false, Bool.false_and,
    Bool.false_eq_true, if_false]
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair s _ _ _ _

theorem lo_native_last (s : State) (b : Bool) :
    nativeLoTile false s b (pos 7 1 0)
      (tile2 xm (.north (.lo false (step s b).2 2))
        zp (.north (.lo false (step s b).2 3))) = lo_tile s b .last := by
  funext d
  rcases d with ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    simp [nativeLoTile, wrapNative, lo_tile, lo_inputPort, lo_output, lo_query,
      lo_ordinal, lo_wrapped,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped,
      tile2, ht, hb, xm, xp, zp, zm]

theorem lo_source (s : State) (b : Bool) :
    (shiftedLoTail false s b).map
      (fun (q,t) => (q,nativeLoTile false s b q t)) =
      [lo_move s b .first,lo_move s b .middle,lo_move s b .last] := by
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,
    List.map_cons,List.map_nil,lo_shift]
  rw [lo_native_first,lo_native_middle,lo_native_last]
  rfl

theorem lo_segment (s : State) (b : Bool) :
    seg s b .lo =
      [lo_spelledMove s b .first,lo_spelledMove s b .middle,lo_spelledMove s b .last] := by
  simp only [seg,spellMoves,lo_source,List.map_cons,List.map_nil]
  rfl

theorem lo_length (s : State) (b : Bool) : (seg s b .lo).length=3 := by
  rw [lo_segment]
  rfl

theorem lo_ordinal_bound (r : LoRole) : lo_ordinal r<3 := by cases r <;> decide

theorem lo_role_of_ordinal (i : Nat) (hi : i<3) :
    ∃ r : LoRole,lo_ordinal r=i := by
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with h | h | h
  · exact ⟨.first,h.symm⟩
  · exact ⟨.middle,h.symm⟩
  · exact ⟨.last,h.symm⟩

theorem lo_cell_role (s : State) (b : Bool) (r : LoRole) :
    cell s b (segStart s b .lo+lo_ordinal r)=lo_spelledMove s b r := by
  rw [cell_seg s b .lo (lo_ordinal r) (by rw [lo_length]; exact lo_ordinal_bound r)]
  cases r <;> simp only [lo_segment,lo_ordinal,List.getElem_cons_zero,List.getElem_cons_succ]

theorem lo_detourFirst_position : lo_detourFirst.1=pos 7 1 (-1) := by
  have h : Tile.Construction.Prefix.EvenStation.detour[0]'lo_detour_pos = (7,1,-1) := by
    have hh := lo_detour_head
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem lo_detour_pos] at hh
    exact Option.some.inj hh
  exact congrArg (fun q : ℤ × ℤ × ℤ => pos q.1 q.2.1 q.2.2) h

theorem lo_marker_prefix (next : State) :
    ∃ rest,spellMoves (Tile.Construction.Prefix.Tail.markerPiece false next)=lo_markerFirst
        next::rest := by
  unfold spellMoves Tile.Construction.Prefix.Tail.markerPiece
  rw [List.map_map]
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.finRange_map_prefix 90
      (by decide) _

theorem lo_detour_prefix :
    ∃ rest,Tile.Construction.Prefix.EvenStation.detourPiece=lo_detourFirst::rest := by
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.finRange_map_prefix
    Tile.Construction.Prefix.EvenStation.detour.length lo_detour_pos _

theorem lo_guide_prefix (s : State) (b : Bool) :
    ∃ rest,spellMoves (patchedGuidePiece false s b)=lo_guideFirst s b::rest := by
  unfold spellMoves patchedGuidePiece Tile.Construction.Prefix.Guide.guidePiece
  rw [List.map_map,List.map_map]
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.finRange_map_prefix 63
      (by decide) _

theorem lo_after_prefix (s : State) (b : Bool) :
    ∃ rest,after s b .lo=lo_exitMove s b::rest := by
  cases ht : hasTail s with
  | true =>
    obtain ⟨rest,he⟩ := lo_marker_prefix (step s b).2
    simp only [after,seg,lo_exitMove,ht,if_true,he,List.cons_append]
    exact ⟨_,rfl⟩
  | false =>
    cases hb : isTrigger s b with
    | true =>
      obtain ⟨rest,he⟩ := lo_detour_prefix
      simp only [after,seg,lo_exitMove,ht,hb,Bool.false_eq_true,if_false,if_true,
        spellMoves_nil,List.nil_append,he,List.cons_append]
      exact ⟨_,rfl⟩
    | false =>
      obtain ⟨rest,he⟩ := lo_guide_prefix s b
      simp only [after,seg,lo_exitMove,ht,hb,Bool.false_eq_true,if_false,
        spellMoves_nil,List.nil_append,he,List.cons_append]
      exact ⟨_,rfl⟩

theorem lo_cell_exit (s : State) (b : Bool) :
    cell s b (segStart s b .lo+3)=lo_exitMove s b := by
  obtain ⟨rest,he⟩ := lo_after_prefix s b
  unfold cell segStart
  rw [route_split s b .lo,he,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [lo_length])]
  rw [lo_length,Nat.sub_self,List.getElem?_cons_zero]
  rfl

theorem lo_cell_next (s : State) (b : Bool) (r : LoRole) :
    cell s b (segStart s b .lo+lo_ordinal r+1)=lo_nextMove s b r := by
  cases r with
  | first => simpa only [lo_ordinal,lo_nextMove,Nat.add_zero] using lo_cell_role s b .middle
  | middle => simpa only [lo_ordinal,lo_nextMove,Nat.add_assoc] using lo_cell_role s b .last
  | last => simpa only [lo_ordinal,lo_nextMove,Nat.add_assoc] using lo_cell_exit s b

theorem lo_role_geometry (s : State) (b : Bool) (r : LoRole) :
    nbr (lo_position r) (lo_output s b r)=(lo_nextMove s b r).1 := by
  cases r <;> cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    simp only [lo_position,lo_output,lo_nextMove,lo_exitMove,lo_spelledMove,
      lo_markerFirst,lo_guideFirst,lo_detourFirst_position,ht,hb,
      Bool.false_or,Bool.true_or,Bool.false_eq_true,if_false,if_true]
  all_goals
    ext a
    fin_cases a <;>
      simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,xp,zm]

theorem lo_role_outDir (s : State) (b : Bool) (r : LoRole) :
    outDir s b (segStart s b .lo+lo_ordinal r)=lo_output s b r := by
  apply outDir_eq
  rw [lo_cell_role,lo_cell_next]
  exact lo_role_geometry s b r

theorem finRange_suffix (n : Nat) (hn : 0<n) :
    ∃ (pre : List (Fin n)) (i : Fin n),
      List.finRange n = pre ++ [i] ∧ i.val + 1 = n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ_last]
    exact ⟨_, Fin.last n, rfl, rfl⟩

theorem lo_return_last_geometry (w : Bool)
    (i : Fin (returnPoints false w).length)
    (hi : i.val+1=(returnPoints false w).length) :
    returnPoint false w i=(4,1,0) ∧ crossesDown false w i=false := by
  cases w with
  | false =>
    have hv : i.val = 24 := by
      have hlen : (returnPoints false false).length = 25 := rfl
      omega
    have he : i = ⟨24, by decide⟩ := Fin.ext hv
    subst i
    exact ⟨rfl, rfl⟩
  | true =>
    have hv : i.val = 26 := by
      have hlen : (returnPoints false true).length = 27 := rfl
      omega
    have he : i = ⟨26, by decide⟩ := Fin.ext hv
    subst i
    exact ⟨rfl, rfl⟩

theorem lo_return_suffix (s : State) (b : Bool) :
    ∃ rest t,seg s b .ret=rest++[(pos 4 1 0,t)] := by
  obtain ⟨pre,i,hpre,hi⟩ := finRange_suffix (returnPoints false (step s b).1).length
    (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.return_count_pos (step s b).1)
  obtain ⟨hp,hc⟩ := lo_return_last_geometry (step s b).1 i hi
  dsimp only [seg, spellMoves, shiftedReturnPiece]
  rw [hpre,List.flatMap_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hp,hc,Bool.false_eq_true,if_false,
      lo_shift,
    List.map_append,List.map_cons,List.map_nil]
  exact ⟨_,_,rfl⟩

theorem lo_before_suffix (s : State) (b : Bool) :
    ∃ rest t,before s b .lo=rest++[(pos 4 1 0,t)] := by
  obtain ⟨rest,t,he⟩ := lo_return_suffix s b
  refine ⟨seg s b .reader++seg s b .store++seg s b .double++rest,t,?_⟩
  simp only [before,he,List.append_assoc]

theorem lo_start_pos (s : State) (b : Bool) : 0<segStart s b .lo := by
  obtain ⟨rest,t,he⟩ := lo_before_suffix s b
  simp only [segStart,he,List.length_append,List.length_singleton]
  omega

theorem lo_predecessor_position (s : State) (b : Bool) :
    (cell s b (segStart s b .lo-1)).1=pos 4 1 0 := by
  obtain ⟨rest,t,he⟩ := lo_before_suffix s b
  have hn : segStart s b .lo-1=rest.length := by
    simp only [segStart,he,List.length_append,List.length_singleton]
    omega
  rw [hn]
  unfold cell
  rw [route_split s b .lo,he,List.getD_eq_getElem?_getD]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem lo_role_inDir (s : State) (b : Bool) (r : LoRole) :
    inDir s b (segStart s b .lo+lo_ordinal r)=xm := by
  cases r with
  | first =>
    have hn := lo_start_pos s b
    have hi : segStart s b .lo = (segStart s b .lo - 1) + 1 := by omega
    simp only [lo_ordinal, Nat.add_zero]
    rw [hi]
    change (outDir s b (segStart s b .lo - 1)).opposite = xm
    have hstep : nbr (pos 4 1 0) xp = pos 5 1 0 := by decide
    have hd : outDir s b (segStart s b .lo - 1) = xp := by
      apply outDir_eq
      rw [lo_predecessor_position, ← hi]
      have hf := lo_cell_role s b .first
      simp only [lo_ordinal, Nat.add_zero] at hf
      rw [hf]
      exact hstep
    rw [hd]
    rfl
  | middle =>
    change (outDir s b (segStart s b .lo)).opposite = xm
    have h := lo_role_outDir s b .first
    have hop : xp.opposite = xm := rfl
    simpa only [lo_ordinal, Nat.add_zero, lo_output, hop] using
      congrArg Direction.opposite h
  | last =>
    change (outDir s b (segStart s b .lo + 1)).opposite = xm
    have h := lo_role_outDir s b .middle
    have hop : xp.opposite = xm := rfl
    simpa only [lo_ordinal, lo_output, hop] using
      congrArg Direction.opposite h

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

theorem marker_input_face (s : State) (b : Bool) (i : Fin 90) :
    (marker_move s b i).2 (marker_input i) =
      some (markerIncoming false (step s b).2 i) := by
  change (if marker_input i = marker_input i then
      some (markerIncoming false (step s b).2 i)
    else if marker_input i = marker_output i then
      some (markerOutgoing false (step s b).2 i) else none) =
    some (markerIncoming false (step s b).2 i)
  exact if_pos rfl

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.PrefixeTypedEven (PureE)

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (reader native evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenLoMarkerReceivers

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open NativeGeometry

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem lo_role_output_label (s : State) (b : Bool) (r : LoRole) :
    (cell s b (segStart s b .lo + lo_ordinal r)).2
        (outDir s b (segStart s b .lo + lo_ordinal r)) =
      some (evenSpell (lo_query s b r)) := by
  rw [lo_role_outDir, lo_cell_role]
  change spellTile (lo_tile s b r) (lo_output s b r) =
    some (evenSpell (lo_query s b r))
  exact (spell_face_iff _ _ _).mpr (lo_output_face s b r)

/-- All original LO roles, including the conditional last output.
The entire original tile is retained by the source equation. -/
theorem lo_source_spec (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .lo).length) :
    ∃ r : LoRole, lo_ordinal r = i ∧
      cell s b (segStart s b .lo + i) = lo_spelledMove s b r ∧
      inDir s b (segStart s b .lo + i) = xm ∧
      outDir s b (segStart s b .lo + i) = lo_output s b r ∧
      (cell s b (segStart s b .lo + i)).2
          (outDir s b (segStart s b .lo + i)) =
        some (evenSpell (lo_query s b r)) := by
  rw [lo_length] at hi
  obtain ⟨r, he⟩ := lo_role_of_ordinal i hi
  refine ⟨r, he, ?_, ?_, ?_, ?_⟩
  · simpa only [he] using lo_cell_role s b r
  · simpa only [he] using lo_role_inDir s b r
  · simpa only [he] using lo_role_outDir s b r
  · simpa only [he] using lo_role_output_label s b r

end Tile.Construction.Prefix.EvenLoMarkerReceivers



end

-- source: Tile.Construction.Prefix.EvenReaderReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenReaderRoute

open Tile.Construction.Prefix.EvenReaderGeometry

open Tile.Construction.Prefix.EvenStoreStart (saKey startPort store_cell branchLow_cell branchLow_outDir)

open Tile.Construction.Prefix.Spelling (northPortSpell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The reader is the unchanged eight-cell prefix of the original source. -/
theorem reader_length (s : State) (b : Bool) :
    (seg s b .reader).length = 8 := by
  simp only [seg, spellMoves, List.length_map, readerRoles,
    List.length_cons, List.length_nil]

theorem reader_start_index (s : State) (b : Bool) :
    segStart s b .reader = 0 := by
  simp only [segStart, before, List.length_nil]

end Tile.Construction.Prefix.EvenReaderReceivers



end

-- source: Tile.Construction.Prefix.EvenDoubleReturnReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Closed form of the two original fourteen-cell geometric runs. -/
theorem point_eq (y : Int) (i : Fin 28) :
    doublePoint y i = if i.val<14 then (2,y,-(i.val:Int)-1) else (3,y,(i.val:Int)-28) := by
  let low : List Pt := (List.range 14).map (fun k => (2,y,-((k+1:Nat):Int)))
  let high : List Pt := (List.range 14).map (fun k => (3,y,-((14-k:Nat):Int)))
  have hlow : low.length=14 := by simp [low]
  have hhigh : high.length=14 := by simp [high]
  have hb : i.val<(low++high).length := by
    simpa only [List.length_append,hlow,hhigh] using i.isLt
  change (low++high)[i.val]'hb = _
  by_cases hi : i.val<14
  · simp only [hi,if_true]
    rw [List.getElem_append_left (by omega)]
    simp only [low,List.getElem_map,List.getElem_range]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · dsimp only
        omega
  · simp only [hi,if_false]
    rw [List.getElem_append_right (by omega)]
    simp only [high,hlow,List.getElem_map,List.getElem_range]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · have hib := i.isLt
        dsimp only
        omega

theorem position_eq (s : State) (b : Bool) (i : Fin 28) :
    position s b i = if i.val<14 then pos 2 (height s b+1) (-(i.val:Int)-1)
      else pos 3 (height s b+1) ((i.val:Int)-28) := by
  unfold position
  rw [point_eq]
  split_ifs <;> rfl

theorem toward_prev (y : Int) (i : Fin 28) :
    toward (doublePoint y i) (prev y i)=input i := by
  by_cases h0 : i.val=0
  · have he : i=0 := Fin.ext h0
    subst i
    simp [prev,point_eq,input,toward] <;> omega
  by_cases hl : i.val<14
  · have hp : i.val-1<14 := by omega
    have hc : ((i.val-1:Nat):Int)=(i.val:Int)-1 := by omega
    simp only [prev,h0,if_false,point_eq,hl,hp,if_true,input]
    simp only [toward]
    split_ifs <;> first | rfl | omega
  by_cases he : i.val=14
  · have he' : i=14 := Fin.ext he
    subst i
    simp [prev,point_eq,input,toward] <;> omega
  · have hp : ¬i.val-1<14 := by omega
    have hc : ((i.val-1:Nat):Int)=(i.val:Int)-1 := by omega
    simp only [prev,h0,if_false,point_eq,hl,hp,input,he]
    simp only [toward]
    split_ifs <;> first | rfl | omega

theorem toward_next (y : Int) (i : Fin 28) :
    toward (doublePoint y i) (next y i)=output i := by
  by_cases hl : i.val<13
  · have hn : i.val+1<28 := by omega
    have h0 : i.val<14 := by omega
    have h1 : i.val+1<14 := by omega
    simp only [next,hn,↓reduceDIte,point_eq,h0,h1,if_true,output,hl]
    simp only [toward]
    split_ifs <;> first | rfl | omega
  by_cases he : i.val=13
  · have he' : i=13 := Fin.ext he
    subst i
    simp [next,point_eq,output,toward] <;> omega
  by_cases hn : i.val+1<28
  · have h0 : ¬i.val<14 := by omega
    have h1 : ¬i.val+1<14 := by omega
    simp only [next,hn,↓reduceDIte,point_eq,h0,h1,if_false,output,hl,he]
    simp only [toward]
    split_ifs <;> first | rfl | omega
  · have he' : i=27 := Fin.ext (by have hb := i.isLt; omega)
    subst i
    simp [next,point_eq,output,toward] <;> omega

theorem tile_eq (s : State) (b : Bool) (i : Fin 28) :
    doubleTile s b i=tile2 (input i) (inputPort s b i) (output i) (query s b i) := by
  funext d
  change (if d=toward (doublePoint (height s b+1) i) (prev (height s b+1) i)
    then some (inputPort s b i)
    else if d=toward (doublePoint (height s b+1) i) (next (height s b+1) i)
      then some (query s b i) else none)=_
  rw [toward_prev,toward_next]
  rfl

theorem input_face (s : State) (b : Bool) (i : Fin 28) :
    doubleTile s b i (input i)=some (inputPort s b i) := by rw [tile_eq]; simp [tile2]

theorem geometry (s : State) (b : Bool) (i : Fin 28) :
    nbr (position s b i) (output i)=(nextMove s b i).1 := by
  have hb := i.isLt
  unfold nextMove
  split_ifs with hn
  · simp only [move,position_eq,output]
    split_ifs <;>
      (ext axis; fin_cases axis <;>
       simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
         xp,xm,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)
  · rw [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.returnFirst_position]
    simp only [position_eq,output]
    split_ifs <;>
      (ext axis; fin_cases axis <;>
       simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
         xp,xm,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)

/-- Exact preservation of original source list and ordering. -/
theorem piece_source (s : State) (b : Bool) :
    doublePiece s b=(List.finRange 28).map (move s b) := rfl

theorem segment_source (s : State) (b : Bool) (ht : hasTail s=true) :
    seg s b .double=(List.finRange 28).map (spelledMove s b) := by
  simp only [seg,ht,if_true,spellMoves,piece_source,List.map_map]
  rfl

theorem segment_length (s : State) (b : Bool) (ht : hasTail s=true) :
    (seg s b .double).length=28 := by rw [segment_source s b ht]; simp

theorem source_spec (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    cell s b (segStart s b .double+i.val)=spelledMove s b i := by
  have hb : i.val<(seg s b .double).length := by
    simpa only [segment_length s b ht] using i.isLt
  rw [cell_seg s b .double i.val hb]
  simpa [segment_source s b ht] using
    (rfl : spelledMove s b i=spelledMove s b i)

theorem after_prefix (s : State) (b : Bool) :
    ∃ rest, after s b .double=
      spellMove (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.returnFirst s
          b)::rest := by
  obtain ⟨rest,he⟩ := Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.return_prefix s b
  simp only [after,seg,spellMoves,he,List.map_cons,List.cons_append]
  exact ⟨_,rfl⟩

theorem cell_exit (s : State) (b : Bool) (ht : hasTail s=true) :
    cell s b (segStart s b .double+28)=
      spellMove (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.returnFirst s b) := by
  obtain ⟨rest,he⟩ := after_prefix s b
  unfold cell
  rw [route_split s b .double,he,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (by unfold segStart; omega)]
  rw [show segStart s b .double+28-(before s b .double).length=28 by
    unfold segStart; omega]
  rw [
    List.getElem?_append_right (by rw [segment_length s b ht]),
    segment_length s b ht,Nat.sub_self,List.getElem?_cons_zero]
  rfl

theorem cell_next (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    cell s b (segStart s b .double+i.val+1)=spellMove (nextMove s b i) := by
  by_cases hi : i.val+1<28
  · rw [show segStart s b .double+i.val+1=segStart s b .double+(i.val+1) by omega,
      source_spec s b ht ⟨i.val+1,hi⟩]
    simp only [nextMove,hi,↓reduceDIte,spellMove,move,spelledMove]
  · have he : i.val=27 := by have hb := i.isLt; omega
    rw [show segStart s b .double+i.val+1=segStart s b .double+28 by omega,cell_exit s b ht]
    simp only [nextMove,hi,↓reduceDIte]

theorem source_outDir (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    outDir s b (segStart s b .double+i.val)=output i := by
  apply outDir_eq
  rw [source_spec s b ht i,cell_next s b ht i]
  exact geometry s b i

theorem start_index (s : State) (b : Bool) :
    segStart s b .double=8+(Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.count s
        b+9) := by
  simp only [segStart,before,List.length_append]
  rw [show (seg s b .reader).length=8 from Tile.Construction.Prefix.EvenStoreStart.store_start_index
      s b,
    Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.store_length]

theorem source_inDir (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    inDir s b (segStart s b .double+i.val)=input i := by
  by_cases h0 : i.val=0
  · have he : i=0 := Fin.ext h0
    subst i
    simp only [start_index,Fin.val_zero]
    have hindex : 8+(Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.count s b+9)+0=
        (8+Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal s b
          Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole.last)+1 := by
      simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal]; omega
    rw [hindex]
    change (outDir s b (8+Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal s b
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole.last)).opposite=input 0
    rw [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.role_outDir s b .last trivial]
    simp [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.output,ht,input,zm,zp,
      Direction.opposite,AxisSign.opposite]
  · have hp : i.val-1<28 := by have hb := i.isLt; omega
    have hindex : segStart s b .double+i.val=(segStart s b .double+(i.val-1))+1 := by omega
    rw [hindex]
    change (outDir s b (segStart s b .double+(i.val-1))).opposite=input i
    rw [source_outDir s b ht ⟨i.val-1,hp⟩]
    unfold output input
    split_ifs <;> simp_all [xp,xm,zp,zm,Direction.opposite,AxisSign.opposite] <;> omega

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem returnPoints_cons (w : Bool) :
    returnPoints false w = (3,sourceStoreY w,0) :: tailPoints w := by
  cases w <;> simp [returnPoints,evenReturnPoints,tailPoints]

/-- No point after the source head is translated to the native return site. -/
theorem tail_not_start (w : Bool) (p : Pt) (hp : p ∈ tailPoints w) :
    northShift (sourceStoreY w) (pos p.1 p.2.1 p.2.2) ≠
      pos 3 (sourceStoreY w+1) 0 := by
  intro he
  have hx := congrArg (fun q : Position 3 => q 0) he
  have hy := congrArg (fun q : Position 3 => q 1) he
  have hz := congrArg (fun q : Position 3 => q 2) he
  simp only [tailPoints,List.mem_append,or_assoc] at hp
  rcases hp with hr | ht | hd | hb
  · cases w with
    | false => simp at hr
    | true =>
      simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [sourceStoreY,northShift,pos, Matrix.cons_val_two] at hy
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num [northShift,pos, Matrix.cons_val_two] at hz
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    norm_num [northShift,pos, Matrix.cons_val_two] at hz
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · norm_num [northShift,pos, Matrix.cons_val_two] at hz
    · norm_num [northShift,pos, Matrix.cons_val_two] at hz
    · cases w <;> norm_num [sourceStoreY,northShift,pos, Matrix.cons_val_two] at hy
    · norm_num [northShift,pos, Matrix.cons_val_two] at hx

/-- Only source index zero can occupy the native return entrance. -/
theorem return_first_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hq : northShift (sourceStoreY w)
      (pos (returnPoint false w i).1 (returnPoint false w i).2.1
        (returnPoint false w i).2.2) = pos 3 (sourceStoreY w+1) 0) :
    i.val=0 := by
  rcases i with ⟨i,hi⟩
  cases i with
  | zero => rfl
  | succ n =>
    have hn : n < (tailPoints w).length := by
      simpa only [returnPoints_cons,List.length_cons,Nat.succ_lt_succ_iff] using hi
    have he : returnPoint false w ⟨n+1,hi⟩ = (tailPoints w)[n] := by
      simp only [returnPoint,returnPoints_cons,List.getElem_cons_succ]
    rw [he] at hq
    exact (tail_not_start w _ (List.getElem_mem hn) hq).elim

theorem native_return_away (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hq : q≠returnSite s b) :
    nativeReturnTile false s b q t=wrapNative s t := by
  funext d
  simp [nativeReturnTile,hq]

theorem loFirst_input (s : State) (b : Bool) :
    (loFirst s b).2 xm=some (wrapped s (.north (.lo false (step s b).2 0))) := by
  simp [loFirst,tile2]

theorem crossesIn_next (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true)
    (hn : i.val+1<(returnPoints false w).length) :
    crossesIn false w ⟨i.val+1,hn⟩=true := by
  have hv := crossing_index w i hc
  cases w with
  | false =>
    rcases i with ⟨n,hi⟩
    change n=3 at hv
    subst n
    rfl
  | true =>
    rcases i with ⟨n,hi⟩
    change n=7 at hv
    subst n
    rfl

theorem bridge_tile (s : State) (b : Bool) :
    (bridgeMove s b).2=
      tile2 yp (wrapped s (.north (.bridge (transition false s b) 1 false)))
        ym (wrapped s (.north (.bridge (transition false s b) 1 true))) := by
  have hq : (returnBridge false s b).1≠returnSite s b := by
    intro he
    have hz := congrArg (fun q : Position 3 => q 2) he
    norm_num [returnBridge,returnSite,pos, Matrix.cons_val_two] at hz
  change nativeReturnTile false s b (returnBridge false s b).1
    (returnBridge false s b).2=_
  rw [native_return_away s b _ _ hq]
  change wrapNative s
    (tile2 yp (.north (.bridge (transition false s b) 1 false))
      ym (.north (.bridge (transition false s b) 1 true)))=_
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair s yp ym _ _

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The authentic no-tail branch contributes no DOUBLE occurrence. -/
theorem double_segment_empty (s : State) (b : Bool) (ht : hasTail s=false) :
    seg s b .double=[] := by
  simp only [seg,ht,Bool.false_eq_true,if_false,spellMoves_nil]

/-- The authentic tail branch retains all twenty-eight original DOUBLE cells. -/
theorem double_segment_length (s : State) (b : Bool) (ht : hasTail s=true) :
    (seg s b .double).length=28 := by
  simp only
      [seg,ht,if_true,spellMoves_length,Tile.Construction.Prefix.EvenStation.double_source_size]

/-- Original source concatenation, independently of tail presence. -/
theorem double_start_eq_store_end (s : State) (b : Bool) :
    segStart s b .double=segStart s b .store+(seg s b .store).length := by
  simp only [segStart,before,List.length_append]

/-- Original source concatenation, independently of tail presence. -/
theorem return_start_eq_double_end (s : State) (b : Bool) :
    segStart s b .ret=segStart s b .double+(seg s b .double).length := by
  simp only [segStart,before,List.length_append]

/-- Empty DOUBLE makes RETURN the next original nonempty source segment. -/
theorem return_start_eq_store_end (s : State) (b : Bool) (ht : hasTail s=false) :
    segStart s b .ret=segStart s b .store+(seg s b .store).length := by
  rw [return_start_eq_double_end,double_segment_empty s b ht]
  simp only [List.length_nil,Nat.add_zero,double_start_eq_store_end]

/-- All twenty-eight original DOUBLE occurrences precede the RETURN head. -/
theorem return_start_eq_double_add28 (s : State) (b : Bool) (ht : hasTail s=true) :
    segStart s b .ret=segStart s b .double+28 := by
  rw [return_start_eq_double_end,double_segment_length s b ht]

/-- Generic head indexing, with its actual source bound derived from the prefix. -/
theorem segment_first_cell (s : State) (b : Bool) (X : Seg)
    (m : PhysicalMove 3 String) (rest : List (PhysicalMove 3 String))
    (hp : seg s b X=m::rest) : cell s b (segStart s b X)=m := by
  have hi : 0<(seg s b X).length := by rw [hp]; simp
  have hc := cell_seg s b X 0 hi
  simpa only [Nat.add_zero,hp,List.getElem_cons_zero] using hc

/-- The native, shifted RETURN source always begins with the installed returnFirst. -/
theorem return_segment_prefix (s : State) (b : Bool) :
    ∃ rest,seg s b .ret=spellMove (returnFirst s b)::rest := by
  obtain ⟨rest,he⟩ := return_prefix s b
  refine ⟨spellMoves rest,?_⟩
  simp only [seg,he,spellMoves,List.map_cons,spellMove]

/-- First RETURN cell, retaining both written-bit cases and the actual native patch. -/
theorem return_first_cell (s : State) (b : Bool) :
    cell s b (segStart s b .ret)=spellMove (returnFirst s b) := by
  obtain ⟨rest,he⟩ := return_segment_prefix s b
  exact segment_first_cell s b .ret _ rest he

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile returnSite firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell doubleTile)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Tail presence is recovered from an actual DOUBLE ordinal. -/
theorem double_hasTail (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .double).length) : hasTail s = true := by
  cases ht : hasTail s with
  | false => rw [double_segment_empty s b ht] at hi; simp at hi
  | true => rfl

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open ReturnSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The native entrance patch does not touch either north/south side face. -/
theorem nativeReturn_side (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d : Direction 3) (hx : d≠xm) (hz : d≠zm) :
    nativeReturnTile false s b q t d=
      (t d).map (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped s) := by
  cases hs : hasTail s <;> cases ht : t d <;>
    simp [nativeReturnTile,wrapNative,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped,hs,ht,hx,hz]

theorem path_bridge_input (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesIn false (step s b).1 i=true) :
    (pathMove s b i).2 yp=some (internalLabel s b (.bridge true)) := by
  change nativeReturnTile false s b _ (shiftedReturnTile false s b i) yp=_
  rw [nativeReturn_side s b _ _ yp (by decide) (by decide)]
  have he : shiftedReturnTile false s b i yp=
      some (.north (.bridge (transition false s b) 1 true)) := by
    simp [shiftedReturnTile,hc,yp,ym]
  rw [he]
  rfl

theorem bridge_input (s : State) (b : Bool) :
    (bridgeMove s b).2 yp=some (internalLabel s b (.bridge false)) := by
  rw [bridge_tile]
  simp only [tile2,if_pos rfl]
  rfl

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnLoFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnLoFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped pos_eq_iff)

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnOrdinary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

open ReturnSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem length_eq (w : Bool) : (returnPoints false w).length=rise w+25 := by
  cases w <;> simp [returnPoints,evenReturnPoints,rise]

theorem prefix_length_eq (w : Bool) : (prefixPoints w).length=rise w+4 := by
  cases w <;> simp [prefixPoints,rise]

/-- Only the short literal corner blocks are split. The seventeen-cell
straight section is handled by its arbitrary source range index. -/
theorem point_eq (w : Bool) (i : Fin (returnPoints false w).length) :
    returnPoint false w i=point w i.val := by
  rcases i with ⟨n,hn⟩
  apply Option.some.inj
  change some ((returnPoints false w)[n]'hn)=some (point w n)
  rw [← List.getElem?_eq_getElem hn,returnPoints_sections_nat,List.append_assoc]
  by_cases hp : n<(prefixPoints w).length
  · rw [List.getElem?_append_left hp,List.getElem?_eq_getElem hp]
    apply congrArg some
    cases w with
    | false =>
      have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by
        simp only [prefix_length_eq,rise,Bool.false_eq_true,if_false] at hp
        omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp [prefixPoints,point,rise,sourceStoreY]
    | true =>
      have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by
        simp only [prefix_length_eq,rise,if_true] at hp
        omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [prefixPoints,point,rise,sourceStoreY]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hp)]
    by_cases hm : n-(prefixPoints w).length<17
    · have hm' : n-(prefixPoints w).length <
          ((List.range 17).map (fun (k : Nat) => ((3:Int),17-(k:Int),(3:Int)))).length := by
        simpa only [List.length_map,List.length_range] using hm
      rw [List.getElem?_append_left hm',List.getElem?_eq_getElem hm']
      apply congrArg some
      simp only [List.getElem_map,List.getElem_range,prefix_length_eq]
      have hlo : rise w+4≤n := by rw [prefix_length_eq] at hp; omega
      have hhi : n≤rise w+20 := by rw [prefix_length_eq] at hm; omega
      have h0 : ¬n≤rise w := by omega
      have h1 : ¬n≤rise w+3 := by omega
      simp only [point,h0,h1,hhi,if_false,if_true]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · dsimp only
          omega
        · rfl
    · have hm' : ((List.range 17).map
          (fun (k : Nat) => ((3:Int),17-(k:Int),(3:Int)))).length ≤ n-(prefixPoints w).length := by
        simpa only [List.length_map,List.length_range] using Nat.le_of_not_gt hm
      rw [List.getElem?_append_right hm']
      simp only [List.length_map,List.length_range,prefix_length_eq]
      have hlo : rise w+21≤n := by rw [prefix_length_eq] at hp hm; omega
      have hhi : n<rise w+25 := by simpa only [length_eq] using hn
      have hc : n=rise w+21 ∨ n=rise w+22 ∨ n=rise w+23 ∨ n=rise w+24 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        cases w <;> simp [lowPoints,point,rise,sourceStoreY]

/-- Raw source successor and predecessor use the very same original indices. -/
theorem predecessor_next (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    predecessor false w ⟨i.val+1,hn⟩=returnPoint false w i := by
  simp only [predecessor,Nat.add_eq_zero_iff,one_ne_zero,and_false,if_false]
  congr 1

/-- The two raw faces on an ordinary edge are genuinely opposite. -/
theorem raw_direction_opposite (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    (toward (returnPoint false w i) (successor false w i)).opposite=
      toward (returnPoint false w ⟨i.val+1,hn⟩)
        (predecessor false w ⟨i.val+1,hn⟩) := by
  rw [predecessor_next w i hn]
  simp only [successor,dif_pos hn,point_eq,Fin.val_mk]
  have hb : i.val<rise w+24 := by have hlen := length_eq w; omega
  have hy : sourceStoreY w+(rise w:Int)=18 := by cases w <;> simp [sourceStoreY,rise]
  unfold point
  split_ifs <;> try omega
  all_goals simp only [toward]
  all_goals split_ifs <;>
    simp [xp,xm,yp,ym,zp,zm,Direction.opposite,AxisSign.opposite] <;> omega

/-- No ordinary edge arrives through the bridge's replaced input. -/
theorem successor_not_crossed (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) (hc : crossesDown false w i=false) :
    crossesIn false w ⟨i.val+1,hn⟩=false := by
  simpa only [crossesIn,crossesDown,successor,dif_pos hn,predecessor_next w i hn,
    and_comm] using hc

/-- The outgoing bridge edit never removes its own cell's original input. -/
theorem crossing_input_ne (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) :
    toward (returnPoint false w i) (predecessor false w i) ≠ ym := by
  have hv := crossing_index w i hc
  rcases i with ⟨n,hn⟩
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hv
  · subst n
    simp [predecessor,point_eq,point,rise,toward,sourceStoreY,ym,zm,yp]
  · subst n
    simp [predecessor,point_eq,point,rise,toward,sourceStoreY,ym,yp,zm]

theorem shifted_input (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesIn false (step s b).1 i=false) :
    shiftedReturnTile false s b i
      (toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i))=
      some (.north (.returnPath (transition false s b) i.val)) := by
  have hout : ¬(crossesDown false (step s b).1 i=true ∧
      toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i)=ym) := by
    rintro ⟨hd,he⟩
    exact crossing_input_ne _ i hd he
  simp [shiftedReturnTile,hout,hc,returnTile]

/-- The entire native patch is inactive away from source index zero. -/
theorem native_path_away (s : State) (b : Bool) (i : PathIndex s b) (hi : i.val≠0) :
    (pathMove s b i).2=wrapNative s (shiftedReturnTile false s b i) := by
  apply native_return_away
  intro hq
  exact hi (return_first_index (step s b).1 i hq)

/-- The actual next native RETURN tile accepts every ordinary internal path port. -/
theorem ordinary_edge_input (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (hc : crossesDown false (step s b).1 i=false) :
    (pathMove s b ⟨i.val+1,hn⟩).2
      (toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i)).opposite=
      some (wrapped s (.north (.returnPath (transition false s b) (i.val+1)))) := by
  rw [raw_direction_opposite _ i hn,native_path_away s b ⟨i.val+1,hn⟩ (by change i.val+1≠0; omega)]
  have hf := shifted_input s b ⟨i.val+1,hn⟩ (successor_not_crossed _ i hn hc)
  cases ht : hasTail s <;> simp [wrapNative,wrapped,ht,hf]

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnOrdinary

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem edge_input (s : State) (b : Bool) (e : Edge s b) :
    (next s b e).2 (out s b e).opposite=some (port s b e) := by
  cases e with
  | ordinary i hn hc => exact ReturnOrdinary.ordinary_edge_input s b i hn hc
  | intoBridge i hc => exact ReturnFibre.bridge_input s b
  | outOfBridge i hc =>
      exact ReturnFibre.path_bridge_input s b _ (crossesIn_next _ i hc _)
  | toLo i hl => exact Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource.loFirst_input
                  s b

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The original RETURN entrance remembers whether STORE or DOUBLE precedes it. -/
theorem first_inDir (s : State) (b : Bool) :
    inDir s b (segStart s b .ret)=(if hasTail s then zm else xm) := by
  cases ht : hasTail s with
  | false =>
    rw [return_start_eq_store_end s b ht,
      Tile.Construction.Prefix.EvenStoreStart.store_start_index,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.store_length]
    have hindex : 8+(Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.count s b+9)=
        (8+Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal s b
          Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole.last)+1 := by
      simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal]
      omega
    rw [hindex]
    change (outDir s b (8+Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal s b
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole.last)).opposite=_
    rw [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.role_outDir s b .last trivial]
    simp [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.output,ht,xp,xm,
      Direction.opposite,AxisSign.opposite]
  | true =>
    rw [return_start_eq_double_add28 s b ht,
      show segStart s b .double+28=(segStart s b .double+27)+1 by omega]
    change (outDir s b (segStart s b .double+27)).opposite=_
    have hdir : outDir s b (segStart s b .double+27)=zp := by
      exact NativeDouble.source_outDir s b ht (⟨27,by omega⟩ : Fin 28)
    rw [hdir]
    simp [ht,zp,zm,Direction.opposite,AxisSign.opposite]

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers



end

-- source: Tile.Construction.Prefix.EvenTailReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Construction.Prefix.Spelling (labelSpell)

open Tile.Construction.Prefix.EvenStoreStart (evenEdgeChars)

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment polyline guideTile thisPoint)

open Tile.Construction.Prefix.PathGeometry Tile.Construction.Prefix.PolylineAdjacency

/-- The 63 actual source runs are joined at their original corners. -/
theorem source_good : GoodSegments sourceSegments := by
  dsimp only [sourceSegments, Tile.Construction.Prefix.EvenStation.corners, List.zip, List.zipWith,
    List.tail, GoodSegments]
  repeat' apply And.intro
  all_goals decide

/-- The same source runs with their actual producer and final receiver. -/
theorem segments_good : GoodSegments segments := by
  dsimp only [segments, sourceSegments, Tile.Construction.Prefix.EvenStation.corners,
    List.zip, List.zipWith, List.tail, List.append, GoodSegments]
  repeat' apply And.intro
  all_goals decide

/-- Separation is checked at the source corner intervals; each interval's
interpolated cells remain symbolic. -/
theorem segments_apart : segments.Pairwise SegmentApart := by
  decide

theorem source_points :
    detour = sourceSegments.flatMap (fun ab => axisSegment ab.1 ab.2) :=
  polyline_drop_one_eq_pairSegments Tile.Construction.Prefix.EvenStation.corners

theorem extended_source :
    (7,1,0) :: (detour ++ [(8,1,0)]) =
      segments.flatMap (fun ab => axisSegment ab.1 ab.2) := by
  simp only [segments, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [← source_points]
  change (7,1,0) :: (detour ++ [(8,1,0)]) =
    [(7,1,0)] ++ detour ++ [(8,1,0)]
  rfl

theorem extended_chain : Chain ((7,1,0) :: (detour ++ [(8,1,0)])) := by
  rw [extended_source]
  exact flatMap_axisSegment_chain _ segments_good

theorem extended_nodup : ((7,1,0) :: (detour ++ [(8,1,0)])).Nodup := by
  rw [extended_source]
  exact pairSegments_nodup _ segments_apart

theorem last_exists {α : Type} (a : α) (xs : List α) :
    ∃ z, (a :: xs).getLast? = some z := by
  induction xs generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons b rest ih => exact ih b

theorem flatMap_last (xs : List (Pt × Pt)) (hg : GoodSegments xs) :
    (xs.flatMap (fun ab => axisSegment ab.1 ab.2)).getLast? =
      xs.getLast?.map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons ab xs ih =>
    cases xs with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hg.2.2
    | cons cd rest =>
      have ht : GoodSegments (cd :: rest) := hg.2.2
      obtain ⟨z, hz⟩ := last_exists cd rest
      rw [List.flatMap_cons, List.getLast?_append, ih ht, hz]
      simp only [List.getLast?_cons_cons, hz, Option.map_some, Option.some_or]

theorem points_last : detour.getLast? = some ((8,1,-1) : Pt) := by
  rw [source_points, flatMap_last _ source_good]
  have hlast : sourceSegments.getLast? =
      some (((8,1,-10) : Pt),((8,1,-1) : Pt)) := by decide
  rw [hlast]
  rfl

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

theorem finRange_get {n : Nat} (i : Fin n) :
    (List.finRange n)[i.val]'(by
      simpa only [List.length_finRange] using i.isLt) = i := by
  apply Fin.ext
  simp only [List.getElem_finRange, Fin.val_cast, Fin.val_mk]

theorem extended_bound (i : Fin detour.length) :
    i.val + 2 < ((7,1,0) :: (detour ++ [(8,1,0)])).length := by
  simpa only [List.length_cons, List.length_append, List.length_nil,
    Nat.add_zero, Nat.add_assoc] using Nat.add_lt_add_right i.isLt 2

theorem middle_get (i : Fin detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val+1]'
      (Nat.lt_trans (Nat.lt_succ_self _) (extended_bound i)) = point i := by
  simp only [List.getElem_cons_succ, List.getElem_append_left i.isLt, point]

theorem previous_get (i : Fin detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val]'
      (Nat.lt_trans (Nat.lt_succ_self _)
        (Nat.lt_trans (Nat.lt_succ_self _) (extended_bound i))) = previous i := by
  by_cases hi : i.val = 0
  · simp only [List.getElem_cons, dif_pos hi, previous, if_pos hi]
  · simp only [List.getElem_cons, dif_neg hi, previous, if_neg hi,
      List.getElem_append_left (show i.val-1 < detour.length by omega)]

theorem next_get (i : Fin detour.length) (hi : i.val+1 < detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val+2]'(extended_bound i) =
      detour[i.val+1]'hi := by
  simp only [List.getElem_cons_succ, List.getElem_append_left hi]

theorem final_get (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val+2]'(extended_bound i) = (8,1,0) := by
  simp only [List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have he : i.val+1-detour.length=0 := by omega
  simp only [he, List.getElem_cons_zero]

theorem last_point (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    point i = (8,1,-1) := by
  have h := points_last
  rw [List.getLast?_eq_getElem?] at h
  have hn : detour.length-1=i.val := by omega
  rw [hn, List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

theorem detour_last_position :
    (detourPiece.getLast?).map Prod.fst = some (pos 8 1 (-1)) := by
  have hpositions : detourPiece.map Prod.fst =
      detour.map (fun q => pos q.1 q.2.1 q.2.2) := by
    apply List.ext_getElem
    · simp only [detourPiece, List.length_map, List.length_finRange]
    · intro j hj hk
      simp only [detourPiece, List.getElem_map, List.getElem_finRange,
        Fin.val_cast, Fin.val_mk]
  simpa only [List.getLast?_map, points_last, Option.map_some] using
    congrArg (fun xs : List (Position 3) => xs.getLast?) hpositions

theorem final_toward (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    toward (point i) (8,1,0) = zp := by
  rw [last_point i hi]
  rfl

theorem input_ne_output (i : Fin detour.length) : incoming i ≠ outgoing i := by
  have h := Tile.Construction.Prefix.ProbeTailSealGeometry.chain_no_backtrack
    ((7,1,0) :: (detour ++ [(8,1,0)])) extended_nodup extended_chain
    i.val (extended_bound i)
  rw [middle_get i, previous_get i] at h
  by_cases hi : i.val+1 < detour.length
  · rw [next_get i hi] at h
    simpa only [incoming, outgoing, dif_pos hi] using h
  · rw [final_get i hi, final_toward i hi] at h
    simpa only [incoming, outgoing, dif_neg hi] using h

theorem tile_eq (i : Fin detour.length) :
    detourTile i = tile2 (incoming i) (inputLabel i) (outgoing i) (outputLabel i) := by
  funext e
  change
    (if e = incoming i then some (inputLabel i)
     else if h : i.val+1 < detour.length then
       if e = toward (point i) (detour[i.val+1]'h) then
         some (backwriteEdge i.val) else none
     else if e = zp then some backwriteResume else none) =
    (if e = incoming i then some (inputLabel i)
     else if e = outgoing i then some (outputLabel i) else none)
  by_cases hi : i.val+1 < detour.length
  · simp only [outgoing, outputLabel, dif_pos hi, if_pos hi]
  · simp only [outgoing, outputLabel, dif_neg hi, if_neg hi]

theorem input_face (i : Fin detour.length) :
    detourTile i (incoming i) = some (inputLabel i) := by
  rw [tile_eq, tile2, if_pos rfl]

theorem output_face (i : Fin detour.length) :
    detourTile i (outgoing i) = some (outputLabel i) := by
  rw [tile_eq, tile2, if_neg (Ne.symm (input_ne_output i)), if_pos rfl]

theorem next_geometry (i : Fin detour.length) (hi : i.val+1 < detour.length) :
    nbr (position i) (outgoing i) = position ⟨i.val+1,hi⟩ ∧
      incoming ⟨i.val+1,hi⟩ = (outgoing i).opposite := by
  have h := chain_indexed ((7,1,0) :: (detour ++ [(8,1,0)]))
    extended_chain (i.val+1) (extended_bound i)
  rw [middle_get i, next_get i hi] at h
  have hz : i.val+1 ≠ 0 := by omega
  constructor
  · have hg :
        nbr (position i) (toward (point i) (detour[i.val+1]'hi)) =
          position ⟨i.val+1,hi⟩ := by
      exact h.geometry
    simpa only [outgoing, dif_pos hi] using hg
  · simpa only [incoming, previous, point, outgoing, dif_pos hi, Fin.val_mk,
      if_neg hz, Nat.add_one_sub_one] using h.2.2.2

theorem final_geometry (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    nbr (position i) (outgoing i) = pos 8 1 0 := by
  have h := chain_indexed ((7,1,0) :: (detour ++ [(8,1,0)]))
    extended_chain (i.val+1) (extended_bound i)
  rw [middle_get i, final_get i hi] at h
  have hg :
      nbr (position i) (toward (point i) (8,1,0)) = pos 8 1 0 := by
    exact h.geometry
  rw [final_toward i hi] at hg
  simpa only [outgoing, dif_neg hi] using hg

theorem predecessor_geometry (i : Fin detour.length) :
    nbr (pos (previous i).1 (previous i).2.1 (previous i).2.2)
      (toward (previous i) (point i)) = position i ∧
      incoming i = (toward (previous i) (point i)).opposite := by
  have h := chain_indexed ((7,1,0) :: (detour ++ [(8,1,0)]))
    extended_chain i.val (Nat.lt_trans (Nat.lt_succ_self _) (extended_bound i))
  rw [previous_get i, middle_get i] at h
  exact ⟨h.geometry, h.2.2.2⟩

theorem trigger_not_tail (s : State) (b : Bool) (hs : isTrigger s b = true) :
    hasTail s = false := by
  obtain ⟨p, rfl, hp, rfl⟩ := (trigger_iff s b).mp hs
  simp only [hasTail, hp]
  rfl

theorem segment_length (s : State) (b : Bool) (hs : isTrigger s b = true) :
    (seg s b .detour).length = detour.length := by
  simp only [seg, hs, if_true, detourPiece, List.length_map, List.length_finRange]

theorem trigger_of_ordinal (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length) : isTrigger s b = true := by
  by_cases hs : isTrigger s b = true
  · exact hs
  · simp only [seg, if_neg hs, List.length_nil] at hi
    omega

theorem cell_detour (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    cell s b (segStart s b .detour + i.val) = move i := by
  have hi : i.val < (seg s b .detour).length := by
    rw [segment_length s b hs]
    exact i.isLt
  rw [cell_seg s b .detour i.val hi]
  simp only [seg, hs, if_true, detourPiece, List.getElem_map,
    finRange_get i, move, position, point]

theorem guide_length (s : State) (b : Bool) : (seg s b .guide).length = 63 := by
  simp only [seg, spellMoves, Tile.Construction.Prefix.Station.patchedGuidePiece,
    Tile.Construction.Prefix.Guide.guidePiece, List.length_map, List.length_finRange]

theorem cell_guide_first (s : State) (b : Bool) :
    cell s b (segStart s b .guide) = guideFirst s b := by
  have h := cell_seg s b .guide 0 (by rw [guide_length]; decide)
  have hfirst : (List.finRange 63)[0]'(by
      simpa only [List.length_finRange] using (show 0 < 63 by decide)) = (0 : Fin 63) :=
    finRange_get (0 : Fin 63)
  have hpoint : thisPoint (0 : Fin 63) = ((8,1,0) : Pt) := rfl
  simpa only [Nat.add_zero, seg, spellMoves, Tile.Construction.Prefix.Station.patchedGuidePiece,
    Tile.Construction.Prefix.Guide.guidePiece, List.getElem_map, hfirst, hpoint, guideFirst] using h

theorem guide_start (s : State) (b : Bool) (hs : isTrigger s b = true) :
    segStart s b .guide = segStart s b .detour + detour.length := by
  simp only [segStart, before, List.length_append]
  rw [segment_length s b hs]

theorem cell_after (s : State) (b : Bool) (hs : isTrigger s b = true) :
    cell s b (segStart s b .detour + detour.length) = guideFirst s b := by
  rw [← guide_start s b hs]
  exact cell_guide_first s b

theorem detour_adjacent (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    nbr (cell s b (segStart s b .detour+i.val)).1 (outgoing i) =
      (cell s b (segStart s b .detour+i.val+1)).1 := by
  rw [cell_detour s b hs i]
  by_cases hi : i.val+1 < detour.length
  · rw [Nat.add_assoc, cell_detour s b hs ⟨i.val+1,hi⟩]
    exact (next_geometry i hi).1
  · have hn : i.val+1=detour.length := by omega
    rw [Nat.add_assoc, hn, cell_after s b hs]
    exact final_geometry i hi

theorem detour_outDir (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    outDir s b (segStart s b .detour+i.val) = outgoing i :=
  outDir_eq (detour_adjacent s b hs i)

theorem lo_length (s : State) (b : Bool) : (seg s b .lo).length = 3 := by
  simp only [seg, spellMoves, Tile.Construction.Prefix.StationShift.shiftedLoTail,
    Tile.Construction.Prefix.NativeReturn.evenLoTail, Bool.false_eq_true, if_false,
    List.length_map, List.length_cons, List.length_nil]

theorem detour_start (s : State) (b : Bool) (hs : isTrigger s b = true) :
    segStart s b .detour = segStart s b .lo + 3 := by
  have ht := trigger_not_tail s b hs
  have hm : (seg s b .marker).length=0 := by
    simp only [seg, spellMoves, ht, Bool.false_eq_true, if_false, List.map_nil, List.length_nil]
  simp only [segStart, before, List.length_append, lo_length, hm]

theorem last_lo_position (s : State) (b : Bool) :
    (cell s b (segStart s b .lo+2)).1 = pos 7 1 0 := by
  rw [cell_seg s b .lo 2 (by rw [lo_length]; decide)]
  have hshift (w : Bool) :
      Tile.Construction.Prefix.StationShift.northShift (Tile.Construction.Prefix.Store.sourceStoreY
          w)
        (pos 7 1 0) = pos 7 1 0 := by cases w <;> rfl
  simpa only [seg, spellMoves, Tile.Construction.Prefix.StationShift.shiftedLoTail,
    Bool.false_eq_true, if_false, Tile.Construction.Prefix.NativeReturn.evenLoTail,
    List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero, hshift]

theorem before_position (s : State) (b : Bool) (hs : isTrigger s b = true) :
    0 < segStart s b .detour ∧
    (cell s b (segStart s b .detour-1)).1 = pos 7 1 0 := by
  rw [detour_start s b hs]
  constructor
  · omega
  · rw [show segStart s b .lo+3-1=segStart s b .lo+2 by omega]
    exact last_lo_position s b

theorem detour_inDir (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    inDir s b (segStart s b .detour+i.val) = incoming i := by
  have hstart := (before_position s b hs).1
  by_cases hi : i.val=0
  · have hpre := (before_position s b hs).2
    have hp := predecessor_geometry i
    have hprev : previous i = ((7,1,0) : Pt) := if_pos hi
    have hpoint : (cell s b (segStart s b .detour)).1=position i := by
      simpa only [hi, Nat.add_zero, move] using congrArg Prod.fst (cell_detour s b hs i)
    have hstep : nbr (cell s b (segStart s b .detour-1)).1
        (toward (previous i) (point i)) =
        (cell s b (segStart s b .detour-1+1)).1 := by
      rw [show segStart s b .detour-1+1=segStart s b .detour by omega,
        hpre, hpoint]
      simpa only [hprev] using hp.1
    have hd := outDir_eq hstep
    rw [hi, Nat.add_zero, show segStart s b .detour =
      (segStart s b .detour-1)+1 by omega, inDir, hd]
    exact hp.2.symm
  · let j : Fin detour.length := ⟨i.val-1, by omega⟩
    have hj : j.val+1 < detour.length := by dsimp [j]; omega
    have he : j.val+1=i.val := by dsimp [j]; omega
    have hdir := (next_geometry j hj).2
    have hji : (⟨j.val+1,hj⟩ : Fin detour.length)=i := Fin.ext he
    rw [hji] at hdir
    rw [show segStart s b .detour+i.val =
      (segStart s b .detour+j.val)+1 by omega, inDir, detour_outDir s b hs j]
    exact hdir.symm

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.PrefixeTypedEven

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

theorem position_zero : position 0 = pos 8 1 0 := rfl

theorem position_injective : Function.Injective position := by
  exact Tile.Construction.Prefix.OddContinuation.guide_position_injective .head false

theorem nonzero_position (i : Fin 63) (hi : i ≠ 0) :
    position i ≠ pos 8 1 0 := by
  intro h
  exact hi (position_injective (h.trans position_zero.symm))

theorem raw_input_zero : toward (thisPoint 0) (prevPoint 0) = xm := rfl

theorem output_last : output 62 = xp := rfl

theorem position_last : position 62 = pos 30 1 0 := rfl

theorem nonzero_tile (s : State) (b : Bool) (i : Fin 63) (hi : i ≠ 0) :
    tile s b i = guideTile false (step s b).2 i := by
  funext d
  simp [tile, firstGuideTile, nonzero_position i hi]

theorem tile_pair (s : State) (b : Bool) (i : Fin 63) :
    tile s b i =
      Tile.Construction.Prefix.Store.tile2 (input s b i) (inputPort s b i)
        (output i) (query s b i) := by
  by_cases hi : i = 0
  · subst i
    funext d
    cases ht : hasTail s <;> cases hr : isTrigger s b <;>
      by_cases hx : d = xm <;> by_cases hz : d = zm <;> by_cases hp : d = xp <;>
      simp_all [tile, firstGuideTile, position_zero, guideTile, raw_input_zero,
        output, show toward (thisPoint 0) (nextPoint 0) = xp from rfl,
        input, inputPort, query, incoming, outgoing,
        ht, hr, Tile.Construction.Prefix.Store.tile2, xp, xm, zm]
  · have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hin : input s b i = toward (thisPoint i) (prevPoint i) := by
      unfold input
      exact if_neg (fun h => hval h.1)
    have hport : inputPort s b i = .guide false (step s b).2 (incoming i) := by
      unfold inputPort
      exact if_neg (fun h => hval h.1)
    rw [nonzero_tile s b i hi, hin, hport] <;> rfl

theorem input_face (s : State) (b : Bool) (i : Fin 63) :
    tile s b i (input s b i) = some (inputPort s b i) := by
  rw [tile_pair]
  unfold Tile.Construction.Prefix.Store.tile2
  exact if_pos rfl

theorem successor_input_direction (s : State) (b : Bool)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    input s b ⟨i.val + 1, hi⟩ = (output i).opposite := by
  simp only [input, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    false_and, if_false]
  exact Tile.Construction.Prefix.ProbeTailRouteProbeGeom.guide_in_succ i hi

theorem adjacent (i : Fin 63) :
    nbr (position i) (output i) = nextPosition i := by
  by_cases hi : i.val + 1 < 63
  · rw [nextPosition, dif_pos hi]
    exact Tile.Construction.Prefix.ProbeTailRouteProbeGeom.guide_adj i hi
  · have he : i = 62 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [nextPosition, dif_neg hi, position_last, output_last]
    exact Tile.Construction.Prefix.ProbeTailRoutePt.nbr_xp 30 1 0

theorem length (s : State) (b : Bool) : (seg s b .guide).length = 63 := by
  simp only [seg, spellMoves_length, patchedGuidePiece, guidePiece, List.length_map,
    List.length_finRange]

theorem cell_role (s : State) (b : Bool) (i : Fin 63) :
    cell s b (segStart s b .guide + i.val) = move s b i := by
  have hbound : i.val < (List.finRange 63).length := by
    simpa only [List.length_finRange] using i.isLt
  have hindex : (List.finRange 63)[i.val]'hbound = i := by
    apply Fin.ext
    simp only [List.getElem_finRange, Fin.val_cast, Fin.val_mk]
  rw [cell_seg s b .guide i.val (by rw [length]; exact i.isLt)]
  simp only [seg, spellMoves, patchedGuidePiece, guidePiece, List.getElem_map]
  change move s b ((List.finRange 63)[i.val]'hbound) = move s b i
  exact congrArg (move s b) hindex

theorem fork_start (s : State) (b : Bool) :
    segStart s b .fork = segStart s b .guide + 63 := by
  unfold segStart
  have he : before s b .fork = before s b .guide ++ seg s b .guide := by
    simp only [before, List.append_assoc]
  rw [he, List.length_append, length]

theorem cell_fork (s : State) (b : Bool) :
    cell s b (segStart s b .guide + 63) =
      (pos 31 1 0, spellTile (forkTile false s b)) := by
  have hbound : 0 < (seg s b .fork).length := by
    change 0 < 1
    exact Nat.zero_lt_succ 0
  have h := cell_seg s b .fork 0 hbound
  change cell s b (segStart s b .fork + 0) =
    (pos 31 1 0, spellTile (forkTile false s b)) at h
  simpa only [Nat.add_zero, fork_start] using h

theorem cell_next (s : State) (b : Bool) (i : Fin 63) :
    cell s b (segStart s b .guide + i.val + 1) =
      (nextPosition i, spellTile (nextTile s b i)) := by
  by_cases hi : i.val + 1 < 63
  · rw [Nat.add_assoc, cell_role s b ⟨i.val + 1, hi⟩]
    simp only [nextPosition, nextTile, dif_pos hi, move]
  · have hn : i.val + 1 = 63 := by have := i.isLt; omega
    rw [Nat.add_assoc, hn, cell_fork]
    simp only [nextPosition, nextTile, dif_neg hi]

theorem role_outDir (s : State) (b : Bool) (i : Fin 63) :
    outDir s b (segStart s b .guide + i.val) = output i := by
  apply outDir_eq
  rw [cell_role, cell_next]
  exact adjacent i

theorem role_inDir_succ (s : State) (b : Bool) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    inDir s b (segStart s b .guide + i.val + 1) =
      input s b ⟨i.val + 1, hi⟩ := by
  change (outDir s b (segStart s b .guide + i.val)).opposite = _
  rw [role_outDir, successor_input_direction]

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.ProbeTailRoutePt (nbr_xp nbr_zp)

theorem last_finRange (n : Nat) (hn : 0 < n) :
    (List.finRange n).getLast? = some ⟨n - 1, by omega⟩ := by
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_finRange]
  rw [List.getElem?_eq_getElem
    (by simpa only [List.length_finRange] using (show n - 1 < n by omega))]
  apply congrArg some
  apply Fin.ext
  simp only [List.getElem_finRange, Fin.val_cast, Fin.val_mk]

theorem marker_last_position (s : State) (b : Bool)
    (ht : hasTail s = true) :
    ((seg s b .marker).map Prod.fst).getLast? = some (pos 8 1 (-1)) := by
  have he : (List.finRange 90).getLast? = some (89 : Fin 90) := by
    simpa using last_finRange 90 (by decide)
  simp only [seg, ht, if_true, spellMoves, markerPiece, List.map_map,
    Function.comp_def, List.getLast?_map, he, Option.map_some]
  rfl

theorem lo_last_position (s : State) (b : Bool) :
    ((seg s b .lo).map Prod.fst).getLast? = some (pos 7 1 0) := by
  simp only [seg, spellMoves, shiftedLoTail, Bool.false_eq_true, if_false,
    evenLoTail, List.map_cons, List.map_nil]
  change some (northShift (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1)
    (pos 7 1 0)) = some (pos 7 1 0)
  congr 1
  cases hw : (step s b).1 <;>
    simp [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.northShift_pos,
      Tile.Construction.Prefix.Store.sourceStoreY, hw]

theorem before_last_position (s : State) (b : Bool) :
    ((before s b .guide).map Prod.fst).getLast? =
      some (predecessorPosition s b) := by
  cases hd : isTrigger s b with
  | true =>
    have he : before s b .guide = before s b .detour ++ seg s b .detour := by
      simp only [before, List.append_assoc]
    have hlast : ((seg s b .detour).map Prod.fst).getLast? =
        some (pos 8 1 (-1)) := by
      simpa only [seg, hd, if_true, List.getLast?_map] using
        NativeGeometry.Detour.detour_last_position
    rw [he, List.map_append, List.getLast?_append, hlast]
    simp [predecessorPosition, hd]
  | false =>
    have hempty : seg s b .detour = [] := by
      simp only [seg, hd, Bool.false_eq_true, if_false]
    cases ht : hasTail s with
    | true =>
      have he : before s b .guide = before s b .marker ++ seg s b .marker := by
        simp only [before, hempty, List.append_nil, List.append_assoc]
      rw [he, List.map_append, List.getLast?_append, marker_last_position s b ht]
      simp [predecessorPosition, hd, ht]
    | false =>
      have hmarker : seg s b .marker = [] := by
        simp only [seg, ht, Bool.false_eq_true, if_false, spellMoves, List.map_nil]
      have he : before s b .guide = before s b .lo ++ seg s b .lo := by
        simp only [before, hempty, hmarker, List.append_nil, List.append_assoc]
      rw [he, List.map_append, List.getLast?_append, lo_last_position s b]
      simp [predecessorPosition, hd, ht]

attribute [local irreducible]
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.segStart
  Tile.Construction.Prefix.EvenRoute.outDir
  Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.position

theorem move_position (s : State) (b : Bool) (i : Fin 63) :
    (move s b i).1 = position i := rfl

theorem route_input_successor (s : State) (b : Bool) (k : Nat) :
    inDir s b (k + 1) = (outDir s b k).opposite := by
  simp only [inDir]

attribute [local irreducible] Tile.Construction.Prefix.EvenRoute.inDir
  Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.move

theorem cell_position_role (s : State) (b : Bool) (i : Fin 63) :
    (cell s b (segStart s b .guide + i.val)).1 = position i :=
  (congrArg (fun x : PhysicalMove 3 String => x.1) (cell_role s b i)).trans
    (move_position s b i)

theorem first_cell_position (s : State) (b : Bool) :
    (cell s b (segStart s b .guide)).1 = pos 8 1 0 := by
  have h := cell_position_role s b (0 : Fin 63)
  simp only [Fin.val_zero, Nat.add_zero] at h
  exact h.trans position_zero

/-- The first GUIDE input is determined by the actual preceding source:
the last marker or DETOUR cell below it, or ordinary LO to its west. -/
theorem first_inDir (s : State) (b : Bool) :
    inDir s b (segStart s b .guide) = input s b 0 := by
  have hlast := before_last_position s b
  rw [List.getLast?_map] at hlast
  obtain ⟨m, hm, hp⟩ := Option.map_eq_some_iff.mp hlast
  obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hm
  have hstart : segStart s b .guide = pre.length + 1 := by
    simp only [segStart, hpre, List.length_append, List.length_singleton]
  have hcell : cell s b pre.length = m := by
    unfold cell
    rw [route_split s b .guide, hpre]
    simp only [List.append_assoc]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_refl pre.length), Nat.sub_self] <;> rfl
  have hprev : (cell s b pre.length).1 = predecessorPosition s b :=
    (congrArg (fun x : PhysicalMove 3 String => x.1) hcell).trans hp
  have hnext : (cell s b (pre.length + 1)).1 = pos 8 1 0 :=
    (congrArg (fun k : Nat => (cell s b k).1) hstart.symm).trans
      (first_cell_position s b)
  let d : Direction 3 := if hasTail s || isTrigger s b then zp else xp
  have hstep : nbr (predecessorPosition s b) d = pos 8 1 0 := by
    cases h : hasTail s || isTrigger s b with
    | false =>
      simp only [predecessorPosition, d, h, Bool.false_eq_true, if_false]
      rw [nbr_xp]
      norm_num
    | true =>
      simp only [predecessorPosition, d, h, if_true]
      rw [nbr_zp]
      norm_num
  have hadj : nbr (cell s b pre.length).1 d =
      (cell s b (pre.length + 1)).1 :=
    (congrArg (fun q : Position 3 => nbr q d) hprev).trans
      (hstep.trans hnext.symm)
  have hinput : input s b (0 : Fin 63) = d.opposite := by
    change (if (0 : Nat) = 0 ∧ (hasTail s || isTrigger s b) = true then zm
        else toward (Tile.Construction.Prefix.Guide.thisPoint (0 : Fin 63))
          (Tile.Construction.Prefix.Guide.prevPoint (0 : Fin 63))) =
      (if hasTail s || isTrigger s b then zp else xp).opposite
    cases h : hasTail s || isTrigger s b <;>
      simp only [h, raw_input_zero, Bool.false_eq_true, and_false, and_true,
        if_true, if_false] <;> rfl
  calc
    inDir s b (segStart s b .guide) = inDir s b (pre.length + 1) :=
      congrArg (inDir s b) hstart
    _ = (outDir s b pre.length).opposite := route_input_successor s b pre.length
    _ = d.opposite := congrArg (fun e : Direction 3 => e.opposite) (outDir_eq hadj)
    _ = input s b 0 := hinput.symm

theorem role_inDir (s : State) (b : Bool) (i : Fin 63) :
    inDir s b (segStart s b .guide + i.val) = input s b i := by
  by_cases hz : i.val = 0
  · have hi : i = 0 := Fin.ext hz
    have hk : segStart s b .guide + i.val = segStart s b .guide := by
      simp only [hz, Nat.add_zero]
    exact (congrArg (inDir s b) hk).trans
      ((first_inDir s b).trans (congrArg (input s b) hi.symm))
  · let j : Fin 63 := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hj : j.val + 1 < 63 := by dsimp only [j]; have := i.isLt; omega
    have he : (⟨j.val + 1, hj⟩ : Fin 63) = i := Fin.ext (by dsimp only [j]; omega)
    have hk : segStart s b .guide + j.val + 1 =
        segStart s b .guide + i.val := by dsimp only [j]; omega
    have h := role_inDir_succ s b j hj
    rwa [he, hk] at h

theorem fork_inDir (s : State) (b : Bool) :
    inDir s b (segStart s b .fork) = xm := by
  have hk : segStart s b .fork = segStart s b .guide + 62 + 1 := by
    rw [fork_start] <;> omega
  have hout := role_outDir s b (62 : Fin 63)
  have hval : (62 : Fin 63).val = 62 := rfl
  simp only [hval] at hout
  calc
    inDir s b (segStart s b .fork) = inDir s b (segStart s b .guide + 62 + 1) :=
      congrArg (inDir s b) hk
    _ = (outDir s b (segStart s b .guide + 62)).opposite :=
      route_input_successor s b (segStart s b .guide + 62)
    _ = (output (62 : Fin 63)).opposite :=
      congrArg (fun e : Direction 3 => e.opposite) hout
    _ = xp.opposite := congrArg (fun e : Direction 3 => e.opposite) output_last
    _ = xm := rfl

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.Guide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Exact source role and chronological faces at every original GUIDE ordinal. -/
theorem guide_source_spec (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .guide).length) :
    ∃ j : Fin 63, j.val = i ∧
      cell s b (segStart s b .guide + i) = move s b j ∧
      inDir s b (segStart s b .guide + i) = input s b j ∧
      outDir s b (segStart s b .guide + i) = output j := by
  rw [NativeGeometry.Guide.length] at hi
  exact ⟨⟨i,hi⟩,rfl,cell_role s b ⟨i,hi⟩,
    role_inDir s b ⟨i,hi⟩,role_outDir s b ⟨i,hi⟩⟩

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The original ordinal determines its exact source tile and both faces. -/
theorem detour_source_spec (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length) :
    ∃ j : Fin detour.length, j.val=i ∧
      cell s b (segStart s b .detour+i)=NativeGeometry.Detour.move j ∧
      inDir s b (segStart s b .detour+i)=incoming j ∧
      outDir s b (segStart s b .detour+i)=outgoing j ∧
      detourTile j (incoming j)=some (inputLabel j) ∧
      detourTile j (outgoing j)=some (outputLabel j) := by
  have hs := trigger_of_ordinal s b i hi
  have hi' : i<detour.length := by
    rwa [segment_length s b hs] at hi
  let j : Fin detour.length := ⟨i,hi'⟩
  exact ⟨j,rfl,cell_detour s b hs j,detour_inDir s b hs j,
    detour_outDir s b hs j,input_face j,output_face j⟩

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

namespace Tile.Construction.Prefix.EvenTailReceivers.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station (forkTile resetKey)

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem fork_segment (s : State) (b : Bool) :
    seg s b .fork = [(pos 31 1 0,tile s b)] := rfl

theorem fork_length (s : State) (b : Bool) : (seg s b .fork).length = 1 := by
  rw [fork_segment, List.length_singleton]

theorem cell_fork (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .fork).length) :
    i = 0 ∧ cell s b (segStart s b .fork+i) = (pos 31 1 0,tile s b) := by
  have hi0 : i = 0 := by rw [fork_length] at hi; omega
  subst i
  refine ⟨rfl,?_⟩
  rw [cell_seg s b .fork 0 hi]
  rfl

theorem input_face (s : State) (b : Bool) :
    tile s b xm = some (evenSpell (.guide false (step s b).2 .fork)) := by
  change (forkTile false s b xm).map evenSpell = _
  rw [Tile.Construction.Prefix.Station.fork_guide_bond]
  rfl

theorem launch_face (s : State) (b : Bool) :
    tile s b zp = some (evenSpell (.north (.lo false (step s b).2 3))) := by
  change (forkTile false s b zp).map evenSpell = _
  have hf : forkTile false s b zp = some (.north (.lo false (step s b).2 3)) := by
    simp [forkTile,xp,xm,yp,ym,zp,zm]
  rw [hf]
  rfl

theorem reset_face (s : State) (b : Bool) :
    tile s b yp = some (evenSpell (.resetStart false (resetKey (step s b).2))) := by
  change (forkTile false s b yp).map evenSpell = _
  have hf : forkTile false s b yp = some (.resetStart false (resetKey (step s b).2)) := by
    simp [forkTile,xp,xm,yp,ym,zp,zm]
  rw [hf]
  rfl

end Tile.Construction.Prefix.EvenTailReceivers.Fork

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Complete source and face data for every original FORK ordinal. -/
theorem fork_source_spec (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .fork).length) :
    i = 0 ∧
    cell s b (segStart s b .fork + i) = (pos 31 1 0, Fork.tile s b) ∧
    inDir s b (segStart s b .fork + i) = xm ∧
    (cell s b (segStart s b .fork + i)).2 xm =
      some (evenSpell (.guide false (step s b).2 .fork)) ∧
    (cell s b (segStart s b .fork + i)).2 zp =
      some (evenSpell (.north (.lo false (step s b).2 3))) ∧
    (cell s b (segStart s b .fork + i)).2 yp =
      some (evenSpell (.resetStart false (Tile.Construction.Prefix.Station.resetKey
          (step s b).2))) := by
  obtain ⟨hi0,hcell⟩ := Fork.cell_fork s b i hi
  refine ⟨hi0,hcell,?_,?_,?_,?_⟩
  · rw [hi0,Nat.add_zero]
    exact NativeGeometry.Guide.fork_inDir s b
  · rw [hcell]
    exact Fork.input_face s b
  · rw [hcell]
    exact Fork.launch_face s b
  · rw [hcell]
    exact Fork.reset_face s b

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.Handoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers.Handoff



end

-- source: Tile.Construction.Orientation.Prefixe
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Prefixe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.stationPiece
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.seg
      Tile.Construction.Prefix.EvenRoute.segStart

theorem spelled_nonblank {t : PhysicalTile 3 Label} {d : Direction 3}
    {l : Label} (hf : t d = some l) : spellTile t d ≠ none := by
  rw [spellTile_face, hf]
  exact Option.some_ne_none _

section Reader

open Tile.Construction.Prefix.ReaderSchedule (Edge ordinal out targetRole)

open Tile.Construction.Prefix.EvenReaderGeometry Tile.Construction.Prefix.EvenReaderRoute

open Tile.Construction.Prefix.EvenReaderReceivers

theorem reader_receiver_input (s : State) (b : Bool) (k : Edge) :
    spellTile (Tile.Construction.Prefix.EvenStation.reader s b (targetRole k))
      (out b k).opposite ≠ none := by
  have hm : spellTile (Tile.Construction.Prefix.EvenStation.reader s b (targetRole k)) ∈
      Tile.Construction.Prefix.EvenStation.family.fibre (out b k).opposite
        (some (evenSpell (readerQuery s b k))) := by
    rw [reader_query_fibre]
    exact Finset.mem_singleton_self _
  rw [(Tile.Construction.Family.Family.mem_fibre.mp hm).2]
  exact Option.some_ne_none _

theorem reader_input_nonblank (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length) :
    (cell s b (segStart s b .reader + i)).2
      (inDir s b (segStart s b .reader + i)) ≠ none := by
  rw [reader_length] at hi
  rw [reader_start_index, Nat.zero_add]
  cases i with
  | zero => exact reader_lu_input s b
  | succ j =>
    have hj : j < 7 := by omega
    have he : ∃ k : Edge, ordinal k = j := by
      have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hs with h | h | h | h | h | h | h
      · exact ⟨.lu, h.symm⟩
      · exact ⟨.ln, h.symm⟩
      · exact ⟨.pb, h.symm⟩
      · exact ⟨.bl, h.symm⟩
      · exact ⟨.en, h.symm⟩
      · exact ⟨.branch, h.symm⟩
      · exact ⟨.back, h.symm⟩
    obtain ⟨k, hk⟩ := he
    rw [← hk]
    change (cell s b (ordinal k + 1)).2 (outDir s b (ordinal k)).opposite ≠ none
    rw [reader_next, reader_outDir]
    exact reader_receiver_input s b k

end Reader

section Return

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (returnFirst returnFirst_position returnFirst_faces)

open Tile.Construction.Prefix.EvenDoubleReturnReceivers

theorem return_first_input_nonblank (s : State) (b : Bool) :
    (cell s b (segStart s b .ret)).2 (inDir s b (segStart s b .ret)) ≠ none := by
  rw [return_first_cell, ReturnDirections.first_inDir]
  change spellTile (returnFirst s b).2 (if hasTail s then zm else xm) ≠ none
  apply (spellTile_blank _ _).not.mpr
  cases ht : hasTail s with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [returnFirst_faces s b ht]
    exact Option.some_ne_none _
  | true =>
    simp only [if_true]
    have hsite : (returnFirst s b).1 = Tile.Construction.Prefix.Station.returnSite s b := by
      rw [returnFirst_position]
      rfl
    have hf : (returnFirst s b).2 zm = some (.doubleOut false s b) := by
      change Tile.Construction.Prefix.Station.nativeReturnTile false s b (returnFirst s b).1 _ zm =
          _
      simp [Tile.Construction.Prefix.Station.nativeReturnTile, ht, hsite, xm, zm]
    rw [hf]
    exact Option.some_ne_none _

theorem return_input_nonblank (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .ret).length) :
    (cell s b (segStart s b .ret + i)).2
      (inDir s b (segStart s b .ret + i)) ≠ none := by
  cases i with
  | zero =>
    simpa only [Nat.add_zero] using return_first_input_nonblank s b
  | succ j =>
    obtain ⟨edge, _, hnext, hout, _⟩ :=
      ReturnDirections.ordinal_edge s b j (by omega)
    rw [show segStart s b .ret + (j + 1) = (segStart s b .ret + j) + 1 by omega]
    change (cell s b ((segStart s b .ret + j) + 1)).2
      (outDir s b (segStart s b .ret + j)).opposite ≠ none
    rw [hnext, hout]
    exact spelled_nonblank (ReturnEdges.edge_input s b edge)

end Return

/-- Original chronological input is nonblank for every authentic segment ordinal. -/
theorem segment_input_nonblank_proof (s : State) (b : Bool) (X : Seg) (i : Nat)
    (hi : i < (seg s b X).length) :
    (cell s b (segStart s b X + i)).2
      (inDir s b (segStart s b X + i)) ≠ none := by
  cases X with
  | reader => exact reader_input_nonblank s b i hi
  | store =>
    obtain ⟨r, _, _, hc, hd, _⟩ :=
      Tile.Construction.Prefix.EvenStoreReceivers.store_source_spec s b i hi
    rw [hc, hd]
    exact spelled_nonblank (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.input_face s
        b r)
  | double =>
    have ht := Tile.Construction.Prefix.EvenDoubleReturnReceivers.double_hasTail s b i hi
    have hb : i < 28 := by
      simpa only [Tile.Construction.Prefix.EvenDoubleReturnReceivers.double_segment_length s b ht]
          using hi
    let j : Fin 28 := ⟨i, hb⟩
    change (cell s b (segStart s b .double + j.val)).2
      (inDir s b (segStart s b .double + j.val)) ≠ none
    rw [Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble.source_spec s b ht j,
      Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble.source_inDir s b ht j]
    exact spelled_nonblank
        (Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble.input_face s b j)
  | ret => exact return_input_nonblank s b i hi
  | lo =>
    obtain ⟨r, _, hc, hd, _, _⟩ := Tile.Construction.Prefix.EvenLoMarkerReceivers.lo_source_spec s b
        i hi
    rw [hc, hd]
    exact spelled_nonblank
        (Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry.lo_input_face s b r)
  | marker =>
    obtain ⟨j, _, hc, hd, _, _⟩ := Tile.Construction.Prefix.EvenLoMarkerReceivers.marker_source_spec
        s b i hi
    rw [hc, hd]
    exact spelled_nonblank
        (Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry.marker_input_face s b j)
  | detour =>
    obtain ⟨j, _, hc, hd, _, hf, _⟩ := Tile.Construction.Prefix.EvenTailReceivers.detour_source_spec
        s b i hi
    rw [hc, hd]
    change Tile.Construction.Prefix.EvenStation.detourTile j
      (Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour.incoming j) ≠ none
    rw [hf]
    exact Option.some_ne_none _
  | guide =>
    obtain ⟨j, _, hc, hd, _⟩ := Tile.Construction.Prefix.EvenTailReceivers.guide_source_spec s b i
        hi
    rw [hc, hd]
    exact spelled_nonblank
        (Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.input_face s b j)
  | fork =>
    obtain ⟨_, hc, hd, hf, _, _⟩ := Tile.Construction.Prefix.EvenTailReceivers.fork_source_spec s b
        i hi
    rw [hd, hf]
    exact Option.some_ne_none _

end Tile.Construction.Orientation.Prefixe



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Prefixe in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock) in
open Tile.Construction.Prefix.ReaderSchedule (Edge ordinal out targetRole) in
open Tile.Construction.Prefix.EvenReaderGeometry in
open Tile.Construction.Prefix.EvenReaderRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (returnFirst) in
theorem solution :
    ∀ (s : State) (b : Bool) (X : Seg) (i : Nat)
    (hi : i < (seg s b X).length),
    (cell s b (segStart s b X + i)).2
      (inDir s b (segStart s b X + i)) ≠ none :=
  @Tile.Construction.Orientation.Prefixe.segment_input_nonblank_proof
end
