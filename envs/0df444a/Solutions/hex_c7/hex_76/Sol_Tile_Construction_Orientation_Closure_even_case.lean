-- Prove2me | solution 1 for Tile.Construction.Orientation.Closure.even_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T07:24:46.221703+00:00
-- url     : https://prove2.me/submissions/7709cbcb-1c88-4e9b-b990-fab558f82a6b

import Definitions.hex_e3.hex_0b.Def_Tile_Construction_Orientation_Launch_grp
import Theorems.hex_43.hex_5b.Thm_Tile_Construction_Prefix_EvenSealContact_star_recv
import Theorems.hex_38.hex_4e.Thm_Tile_Construction_Prefix_EvenStitchContact_star_recv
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
import Mathlib.Tactic.DeriveFintype
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Data.List.Basic
import Init.Core
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Function
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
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
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Sort.Basic
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.Vector.Basic
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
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
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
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
import Mathlib.Data.Set.Operations
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Tauto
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic
import Mathlib.Tactic.SplitIfs
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic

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

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Odd.StationQueryHeads
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Family.DecimalNames
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem decodeDecimal_encode (n : Nat) :
    decodeDecimal (Nat.toDigits 10 n) = n := by
  simp only [decodeDecimal, Nat.ofDigitChars_ten_toDigits]

/-- The decimal text representation is injective at every natural number. -/
theorem decimal_repr_injective (a b : Nat)
    (h : toString a = toString b) : a = b := by
  have hd : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    simpa only [Nat.toList_repr, Nat.toString_eq_repr] using
      congrArg String.toList h
  calc
    a = decodeDecimal (Nat.toDigits 10 a) :=
      (decodeDecimal_encode a).symm
    _ = decodeDecimal (Nat.toDigits 10 b) := congrArg decodeDecimal hd
    _ = b := decodeDecimal_encode b

end Tile.Construction.Family.DecimalNames



end

-- source: Tile.Construction.Prefix.ProbeTailRoutePt
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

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

/-- **Back along a unit step is the opposite face.** -/
theorem toward_swap (a b : Pt) (h : UnitStep a b) : toward b a = (toward a b).opposite := by
  obtain ⟨x, y, z⟩ := a
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [toward_px]
    have := toward_mx (x + 1) y z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mx]
    have := toward_px (x - 1) y z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_py]
    have := toward_my x (y + 1) z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_my]
    have := toward_py x (y - 1) z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_pz]
    have := toward_mz x y (z + 1)
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mz]
    have := toward_pz x y (z - 1)
    simp only [sub_add_cancel] at this
    rw [this]; rfl

end Tile.Construction.Prefix.ProbeTailRoutePt



end

-- source: Tile.Construction.Prefix.Stitch
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Stitch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

/-- Family-local receiver boundary, retaining the semantic source witness
through physical deduplication. Full-U4 still requires cross-family containment. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : StitchRole, faces r = t ∧ t d = some l := by
  rw [Tile.Construction.Family.Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

end Tile.Construction.Prefix.Stitch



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

end Tile.Construction.Prefix.PathGeometry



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

/-- The half-open expansion is exactly the original source path with its two neighbours. -/
theorem source_segments (p : Phase) :
    producer p :: (points p ++ [exitPoint p]) =
      ((corners p).zip (corners p).tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  cases p <;>
    simp only [corners, points, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc] <;> rfl

/-- Only the fourteen, eleven, or seven waypoint boxes are compared here. -/
theorem segments_apart (p : Phase) :
    ((corners p).zip (corners p).tail).Pairwise SegmentApart := by
  cases p <;> decide

/-- The existing segment endpoint API checks joins at source corners. -/
theorem segments_good (p : Phase) :
    GoodSegments ((corners p).zip (corners p).tail) := by
  cases p <;> decide

/-- The augmented source path has no repeated cell, by affine segment injectivity. -/
theorem extended_nodup (p : Phase) : (producer p :: (points p ++ [exitPoint p])).Nodup := by
  rw [source_segments]
  exact pairSegments_nodup _ (segments_apart p)

/-- The augmented source path is a unit grid chain, by symbolic segment adjacency. -/
theorem extended_chain (p : Phase) : Chain (producer p :: (points p ++ [exitPoint p])) := by
  rw [source_segments]
  exact flatMap_axisSegment_chain _ (segments_good p)

end Tile.Construction.Prefix.ProbeTailSealGeometry



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainWire
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.Stitch (ResetPhase)

/-- **Every spelling is its tag prefix followed by its rest.** -/
theorem spellW_eq (w : W) : spellW w = preT (tag w) ++ restW w := by
  cases w with
  | rEdge p k =>
      show Tile.Construction.Prefix.WorkingReset.edge p k =
          ("c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[" ++
        Tile.Construction.Prefix.WorkingReset.edgeStem p ++ ",") ++ (toString k ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.WorkingReset.edge
          Tile.Construction.Prefix.WorkingReset.namespaceReset
      simp only [String.append_assoc]
  | retE i =>
      show Tile.Construction.Prefix.Return.lab "entrance" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retM i =>
      show Tile.Construction.Prefix.Return.lab "middle" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retT i =>
      show Tile.Construction.Prefix.Return.lab "terminal" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | sEdge p i =>
      show Tile.Construction.Prefix.SealLN.oddNamespace _ =
          ("c43-r1-Q6SEAL-odd[" ++ "c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName p ++ ",") ++ (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.SealLN.oddNamespace
      simp only [String.append_assoc]
  | rLower b => cases b <;> exact (String.append_empty).symm
  | _ => exact (String.append_empty).symm

/-- **The closed prefixes of distinct tags are incomparable** (closed check over tag pairs). -/
theorem pre_incomparable : ∀ t t' : Tag, t ≠ t' → Incomparable (preT t).toList
    (preT t').toList := by
  decide +kernel

/-- Comparable prefixes of one list. -/
theorem prefix_cases {a b : List Char} (r r' : List Char) (h : a ++ r = b ++ r') :
    a <+: b ∨ b <+: a :=
  List.prefix_or_prefix_of_prefix (List.prefix_append a r) (h ▸ List.prefix_append b r')

/-- Equal spellings have equal tags. -/
theorem tag_eq_of_spell {w w' : W} (h : spellW w = spellW w') : tag w = tag w' := by
  by_contra hne
  rw [spellW_eq, spellW_eq] at h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  obtain ⟨h1, h2⟩ := pre_incomparable _ _ hne
  rcases prefix_cases _ _ hl with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-- Decimal numerals followed by one suffix. -/
theorem num_inj {k k' : ℕ} (s : String) (h : toString k ++ s = toString k' ++ s) : k = k' :=
  Tile.Construction.Family.DecimalNames.decimal_repr_injective _ _ ((String.append_left_inj s).mp h)

theorem ofTag_tag (w : W) : ofTag (tag w) (num w) = w := by
  cases w <;> rfl

theorem restW_eq (w : W) : restW w = restT (tag w) (num w) := by
  cases w <;> simp only [restW, restT, tag, num, String.append_assoc]

theorem num_eq_of_rest (t : Tag) (k k' : ℕ) (h : restT t k = restT t k') :
    num (ofTag t k) = num (ofTag t k') := by
  cases t <;> simp only [restT] at h <;> simp only [ofTag, num] <;>
    try exact num_inj _ h

theorem num_ofTag (w : W) : num (ofTag (tag w) (num w)) = num w := by
  rw [ofTag_tag]

/-- **The spelling of wires is injective.** -/
theorem spellW_injective : Function.Injective spellW := by
  intro w w' h
  have ht := tag_eq_of_spell h
  rw [spellW_eq, spellW_eq, ht, String.append_right_inj, restW_eq, restW_eq, ht] at h
  have hn := num_eq_of_rest _ _ _ h
  rw [← ht, num_ofTag] at hn
  rw [ht, num_ofTag] at hn
  rw [← ofTag_tag w, ← ofTag_tag w', ht, hn]

/-- No tag prefix is a prefix of the LN spelling (closed check over the tags). -/
theorem pre_not_ln : ∀ t : Tag, ¬ (preT t).toList <+: lnS.toList := by
  decide +kernel

/-- **The LN label of the launch LU is no wire.** -/
theorem spellW_ne_ln (w : W) : spellW w ≠ lnS := by
  intro h
  rw [spellW_eq] at h
  apply pre_not_ln (tag w)
  rw [← h, String.toList_append]
  exact List.prefix_append _ _

end Tile.Construction.Prefix.ProbeTailRouteChainWire



end

-- source: Tile.Construction.Reset.SealDirectReturnSources
section

set_option autoImplicit false

namespace Tile.Construction.Reset.SealDirectReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.SealLN

open Tile.Checker.TreeStock (xp zp)

/-- The serial constructor cannot manufacture the replay-only direct port. -/
theorem serial_ne_directReturn (p : Phase) (i : Fin (points p).length)
    (d : Direction 3) : serialTile p i d ≠ some .directReturn := by
  intro h
  unfold serialTile at h
  split_ifs at h
  all_goals first
    | cases h
    | cases p <;> simp_all [firstPort, finalPort]

end Tile.Construction.Reset.SealDirectReturn



end

-- source: Tile.Construction.Prefix.ProbeTailWorkingResetGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailWorkingResetGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline axisSegment)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.PolylineAdjacency

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset (producer finalDirection)

theorem west_points_segment :
    points .west = axisSegment (-1,8,5) (-31,8,5) := by
  simp [points, axisSegment]
  intro k hk
  omega

/-- The augmented waypoint expansion is the actual source path. -/
theorem source_segments (p : ResetPhase) :
    producer p :: (points p ++ [exitPoint p]) =
      ((corners p).zip (corners p).tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  cases p with
  | west =>
    rw [west_points_segment]
    simp only [corners, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.cons_append,
      List.append_nil, List.append_assoc]
    rfl
  | _ =>
    simp only [corners, points, Tile.Construction.Prefix.Stitch.tailCorners,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners,
          Tile.Construction.Prefix.Stitch.lowerMiddleCorners,
      Tile.Construction.Prefix.Stitch.headCorners, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc] <;> rfl

/-- Endpoint joins are checked only at the source waypoints. -/
theorem segments_good (p : ResetPhase) :
    GoodSegments ((corners p).zip (corners p).tail) := by
  cases p <;> decide

theorem extended_chain (p : ResetPhase) :
    Chain (producer p :: (points p ++ [exitPoint p])) := by
  rw [source_segments]
  exact flatMap_axisSegment_chain _ (segments_good p)

end Tile.Construction.Prefix.ProbeTailWorkingResetGeometry



end

-- source: Tile.Construction.Prefix.ProbeTailSealGeometryDirections
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSealGeometryDirections

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.SealLN (Phase points producer)

open Tile.Construction.Prefix.ProbeTailSealGeometry

theorem middle_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val+1]'(by simp <;> omega) = xs[i.val] := by
  simp only [List.getElem_cons_succ, List.getElem_append_left i.isLt]

theorem previous_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val]'(by simp <;> omega) =
      if h : i.val = 0 then a else xs[i.val-1]'(by omega) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Fin.val_mk, dif_neg (Nat.succ_ne_zero j), Nat.add_one_sub_one,
      List.getElem_cons_succ, List.getElem_append_left (show j < xs.length by omega)]

theorem next_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = xs[i.val+1]'hi := by
  simp only [List.getElem_cons_succ, List.getElem_append_left hi]

theorem final_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : ¬ i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = z := by
  simp only [List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have he : i.val + 1 - xs.length = 0 := by omega
  simp only [he, List.getElem_cons_zero]

theorem points_length_pos (p : Phase) : 0 < (points p).length := by
  cases p <;> exact Nat.succ_pos _

/-- Three final source corners each lead one step upward to the appended neighbour. -/
theorem final_toward (p : Phase) :
    toward ((points p)[(points p).length-1]'(by have := points_length_pos p; omega))
      (exitPoint p) = zp := by
  cases p <;> rfl

/-- Every original seal serial tile has distinct input and output directions.
The statement includes all cap indices, hence in particular the retained suffix;
its endpoint convention is exactly the source serialTile's final `zp` face. -/
theorem input_ne_output (p : Phase) (i : Fin (points p).length) :
    toward ((points p)[i.val])
        (if h : i.val = 0 then producer p else (points p)[i.val-1]'(by omega)) ≠
      (if h : i.val+1 < (points p).length then
        toward ((points p)[i.val]) ((points p)[i.val+1]'h) else zp) := by
  have hc := chain_no_backtrack (producer p :: (points p ++ [exitPoint p]))
    (extended_nodup p) (extended_chain p) i.val (by simp <;> omega)
  rw [middle_get, previous_get] at hc
  by_cases hi : i.val+1 < (points p).length
  · rw [dif_pos hi]
    rwa [next_get _ _ _ i hi] at hc
  · rw [dif_neg hi]
    rw [final_get _ _ _ i hi] at hc
    have hj : i.val = (points p).length-1 := by omega
    have hout : toward ((points p)[i.val]) (exitPoint p) = zp := by
      simpa only [hj] using final_toward p
    rwa [hout] at hc

end Tile.Construction.Prefix.ProbeTailSealGeometryDirections



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainTyped
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

theorem ioOut_mem : ∀ (outs : List (Direction 3 × W)) (e : Direction 3) (w : W),
    ioOut outs e = some w → (e, w) ∈ outs
  | [], _, _, h => by simp [ioOut] at h
  | (o, v) :: rest, e, w, h => by
      unfold ioOut at h
      split_ifs at h with he
      · cases h; subst he; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ioOut_mem rest e w h)

/-- A labelled face of a one-input tile is its input or one of its outputs. -/
theorem ioT_cases (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) (e : Direction 3)
    (w : W) (h : ioT a wa outs e = some w) : (e = a ∧ w = wa) ∨ (e, w) ∈ outs := by
  unfold ioT at h
  split_ifs at h with he
  · cases h; exact Or.inl ⟨he, rfl⟩
  · exact Or.inr (ioOut_mem outs e w h)

theorem spellW_retW (p : Tile.Construction.Prefix.Return.Port) : spellW (retW p) =
    Tile.Construction.Prefix.Return.spell p := by
  cases p <;> rfl

theorem spellW_sealW (p : Tile.Construction.Prefix.SealLN.Port) :
    spellW (sealW p) = Tile.Construction.Prefix.SealLN.spell p := by
  cases p <;> rfl

theorem spell_firstW (p : ResetPhase) :
    spellW (firstW p) = Tile.Construction.Prefix.WorkingReset.firstLabel p := by cases p <;> rfl

theorem spell_finalW (p : ResetPhase) :
    spellW (finalW p) = Tile.Construction.Prefix.WorkingReset.finalLabel p := by cases p <;> rfl

theorem spell_rEdge (p : ResetPhase) (k : ℕ) :
    spellW (.rEdge p k) = Tile.Construction.Prefix.WorkingReset.edge p k := rfl

/-- The reset serial tile. -/
theorem reset_faces_eq (p : ResetPhase) (i : Fin (points p).length) :
    Tile.Construction.Prefix.WorkingReset.resetTile p i = spellTile (TW (.inl (.inl ⟨p, i⟩))) := by
  funext d
  simp only [Tile.Construction.Prefix.WorkingReset.resetTile, spellTile, TW, inF, inW, outs, ioT,
      ioOut,
    rInF, rInW, rOutF, rOutW, rPrev]
  by_cases h : i.val + 1 < (points p).length
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spell_firstW, spell_rEdge]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spell_firstW, spell_finalW, spell_rEdge]

/-- The reset forks. -/
theorem fork_faces_eq (b : Bool) :
    Tile.Construction.Prefix.WorkingReset.resetFork b = spellTile (TW (.inl (.inr b))) := by
  funext d
  cases b <;>
    simp only [Tile.Construction.Prefix.WorkingReset.resetFork, spellTile, TW, inF, inW, outs, ioT,
        ioOut,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> rfl

/-- The typed return tiles agree with their symbolic input/output normal forms. -/
theorem ret_tile2_eq (a b : Direction 3) (wa wb : Tile.Construction.Prefix.Return.Port)
    (hab : a ≠ b) (e : Direction 3) :
    (Tile.Construction.Prefix.Return.tile2 a wa b wb e).map retW =
      ioT a (retW wa) [(b, retW wb)] e := by
  simp only [Tile.Construction.Prefix.Return.tile2, ioT, ioOut]
  split_ifs <;> simp_all

theorem ret_terminal_low (i : Fin 36) (e : Direction 3) (hi : i.val < 22) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ 5 ≤ i.val := by omega
  rcases hcases with h | h | h | h | h | h
  · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi2 : i = ⟨2, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi3 : i = ⟨3, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi4 : i = ⟨4, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h35 : i.val ≠ 35 := by omega
    have h23 : ¬ 23 ≤ i.val := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : i.val ≤ 21 := by omega
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h35,
      h23, hle4, hle3, hle21, hi, h] using
      (ret_tile2_eq yp ym (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)

theorem ret_terminal_high (i : Fin 36) (e : Direction 3) (hi : 22 ≤ i.val) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 22 ∨ (23 ≤ i.val ∧ i.val < 34) ∨
      i.val = 34 ∨ i.val = 35 := by
    have := i.isLt
    omega
  rcases hcases with h | h | h | h
  · have hi22 : i = ⟨22, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h34 : i.val ≠ 34 := by omega
    have h35 : i.val ≠ 35 := by omega
    have hlt22 : ¬ i.val < 22 := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : ¬ i.val ≤ 21 := by omega
    have hle33 : i.val ≤ 33 := by omega
    have h23 : 23 ≤ i.val := h.1
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h34, h35,
      hlt22, hle4, hle3, hle21, hle33, h23] using
      (ret_tile2_eq zp zm (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)
  · have hi34 : i = ⟨34, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi35 : i = ⟨35, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel

theorem ret_typed_eq : ∀ (r : Tile.Construction.Prefix.Return.Role) (e : Direction 3),
    (Tile.Construction.Prefix.Return.typedFaces r e).map retW =
        ioT (retInF r) (retInW r) (retOuts r) e := by
  intro r e
  cases r with
  | entrance i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.entranceTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | middle i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.middleTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | terminal i =>
      by_cases hi : i.val < 22
      · exact ret_terminal_low i e hi
      · exact ret_terminal_high i e (by omega)
  | fork =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.forkTile,
        retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [retW]

theorem seal_io_swap (a b : Direction 3) (wa wb : W)
    (hab : a ≠ b) (e : Direction 3) :
    (if e = b then some wb else if e = a then some wa else none) =
      ioT a wa [(b, wb)] e := by
  by_cases ha : e = a
  · subst e
    simp [ioT, ioOut, hab]
  · by_cases hb : e = b
    · subst e
      simp [ioT, ioOut, Ne.symm hab]
    · simp [ioT, ioOut, ha, hb]

theorem seal_serial_typed_eq (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length) (e : Direction 3) :
    (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
      ioT (sInF p i) (sInW p i) [(sOutF p i, sOutW p i)] e := by
  have hne : sInF p i ≠ sOutF p i := by
    simpa only [sInF, sOutF, sPrev] using
      Tile.Construction.Prefix.ProbeTailSealGeometryDirections.input_ne_output p i
  have hnormal :
      (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
        (if e = sOutF p i then some (sOutW p i)
         else if e = sInF p i then some (sInW p i) else none) := by
    by_cases hnext : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_pos,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_neg,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
  rw [hnormal]
  exact seal_io_swap _ _ _ _ hne e

/-- The retained seal tiles agree with their symbolic input/output normal forms. -/
theorem seal_typed_eq : ∀ (r : Tile.Construction.Prefix.SealLN.Role) (e : Direction 3),
    (Tile.Construction.Prefix.SealLN.typedFaces r e).map sealW =
        ioT (sealInF r) (sealInW r) (sealOuts r) e := by
  intro r e
  cases r with
  | cap i =>
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
        subst i
        revert e
        decide +kernel
      · simpa only [Tile.Construction.Prefix.SealLN.typedFaces,
          Tile.Construction.Prefix.SealLN.capTile,
          sealInF, sealInW, sealOuts, hi, false_and, ↓reduceIte] using
          seal_serial_typed_eq .cap (Tile.Construction.Prefix.SealLN.capIndex i) e
  | west i =>
      exact seal_serial_typed_eq .west i e
  | head i =>
      exact seal_serial_typed_eq .head i e
  | fork =>
      revert e
      decide +kernel

/-- **Every CHAIN source tile is the spelling of its typed tile.** -/
theorem faces_eq (r : Role) : Tile.Construction.Passes.Lift.ChainStock.faces r =
    spellTile (TW r) := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · exact reset_faces_eq p i
  · exact fork_faces_eq b
  · funext e
    show (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = _
    simp only [spellTile, TW, inF, inW, outs, ← ret_typed_eq, Option.map_map]
    congr 1
    funext p
    exact (spellW_retW p).symm
  · funext e
    show (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = _
    simp only [spellTile, TW, inF, inW, outs, ← seal_typed_eq, Option.map_map]
    congr 1
    funext p
    exact (spellW_sealW p).symm

end Tile.Construction.Prefix.ProbeTailRouteChainTyped



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRoutePt (UnitStep toward_swap)

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

@[simp] theorem xm_opposite : (xm : Direction 3).opposite = xp := rfl

@[simp] theorem xp_opposite : (xp : Direction 3).opposite = xm := rfl

@[simp] theorem ym_opposite : (ym : Direction 3).opposite = yp := rfl

@[simp] theorem yp_opposite : (yp : Direction 3).opposite = ym := rfl

@[simp] theorem zm_opposite : (zm : Direction 3).opposite = zp := rfl

@[simp] theorem zp_opposite : (zp : Direction 3).opposite = zm := rfl

theorem direction_ne_opposite (d : Direction 3) : d ≠ d.opposite := by
  intro h
  have hs := congrArg Direction.sign h
  cases hd : d.sign <;> simp [Direction.opposite, hd, AxisSign.opposite] at hs

/-- A geometric neighbour equation is one of the six coordinate unit steps.
Only the six direction constructors are split, independently of any path. -/
theorem unitStep_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (Tile.Construction.Prefix.ProbeTailRoutePt.cp a) e =
        Tile.Construction.Prefix.ProbeTailRoutePt.cp b) : UnitStep a b := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byy, bz⟩
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [Tile.Construction.Prefix.ProbeTailRoutePt.cp, Tile.Checker.TreeStock.pos, nbr,
      Position.translate, Direction.step, AxisSign.coefficient] at hx hy hz
  all_goals simp_all [UnitStep] <;> omega

/-- Internal adjacency is inherited from the symbolic chain of the source
path with its producer and final outward neighbour. -/
theorem unit_next_of_extended_chain (xs : List Pt) (a z : Pt)
    (hc : Tile.Construction.Prefix.PolylineAdjacency.Chain (a :: (xs ++ [z])))
    (i : Nat) (hi : i + 1 < xs.length) :
    UnitStep (xs[i]'(by omega)) xs[i+1] := by
  have h := Tile.Construction.Prefix.PolylineAdjacency.chain_indexed _ hc (i+1)
    (by simp only [List.length_cons, List.length_append, List.length_singleton]; omega)
  have hg : nbr (Tile.Construction.Prefix.ProbeTailRoutePt.cp
      ((a :: (xs ++ [z]))[i+1]'(by simp; omega)))
      (toward ((a :: (xs ++ [z]))[i+1]'(by simp; omega))
        ((a :: (xs ++ [z]))[i+1+1]'(by simp; omega))) =
      Tile.Construction.Prefix.ProbeTailRoutePt.cp ((a :: (xs ++ [z]))[i+1+1]'(by simp; omega)) :=
          h.geometry
  have hu := unitStep_of_nbr _ _ _ hg
  simpa only [List.getElem_cons_succ,
    List.getElem_append_left (show i < xs.length by omega),
    List.getElem_append_left hi] using hu

theorem reset_unit_next (p : ResetPhase) (i : ℕ)
    (h : i + 1 < (points p).length) :
    UnitStep ((points p)[i]'(by omega)) (points p)[i + 1] :=
  unit_next_of_extended_chain _ _ _
    (Tile.Construction.Prefix.ProbeTailWorkingResetGeometry.extended_chain p) i h

theorem seal_unit_next (p : Tile.Construction.Prefix.SealLN.Phase) (i : ℕ)
    (h : i + 1 < (Tile.Construction.Prefix.SealLN.points p).length) :
    UnitStep ((Tile.Construction.Prefix.SealLN.points p)[i]'(by omega))
      (Tile.Construction.Prefix.SealLN.points p)[i + 1] :=
  unit_next_of_extended_chain _ _ _ (Tile.Construction.Prefix.ProbeTailSealGeometry.extended_chain
      p) i h

/-- Consecutive reset roles have opposite output/input faces. -/
theorem rInF_succ (p : ResetPhase) (i : Fin (points p).length)
    (h : i.val + 1 < (points p).length) :
    rInF p ⟨i.val + 1, h⟩ = (rOutF p i).opposite := by
  have hu := reset_unit_next p i.val h
  simp only [rInF, rPrev, rOutF, h, ↓reduceDIte, ↓reduceIte,
    show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
  exact toward_swap _ _ hu

/-- Consecutive seal roles have opposite output/input faces. -/
theorem sInF_succ (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length)
    (h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length) :
    sInF p ⟨i.val + 1, h⟩ = (sOutF p i).opposite := by
  have hu := seal_unit_next p i.val h
  simp only [sInF, sPrev, sOutF, h, ↓reduceDIte, ↓reduceIte,
    show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
  exact toward_swap _ _ hu

/-- `recv` is a left inverse of every role input. -/
theorem recv_inW (r : Role) : recv (inW r) = some (.role r) := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · by_cases h0 : i.val = 0
    · have hi : i = ⟨0, reset_length_pos p⟩ := Fin.ext h0
      subst i
      cases p <;> rfl
    · simp only [inW, rInW, h0, if_false, recv]
      rw [dif_pos (by omega)]
      congr
      omega
  · cases b <;> rfl
  · cases r with
    | entrance i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | middle i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | terminal i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | fork => rfl
  · cases r with
    | cap i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · have h14 : 14 ≤ i.val + 13 := by omega
          have hlen : i.val + 13 + 1 <
              (Tile.Construction.Prefix.SealLN.points .cap).length := by
            have hi := i.isLt
            omega
          simp only [inW, sealInW, h0, if_false, sInW,
            Tile.Construction.Prefix.SealLN.capIndex, recv]
          simp only [show i.val + 14 ≠ 0 by omega, if_false]
          rw [dif_pos ⟨h14, hlen⟩]
          congr
    | west i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, seal_length_pos .west⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, sealInW, sInW, h0, if_false, recv]
          rw [dif_pos (by omega)]
          congr
          omega
    | head i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, seal_length_pos .head⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, sealInW, sInW, h0, if_false, recv]
          rw [dif_pos (by omega)]
          congr
          omega
    | fork => rfl

/-- Package a role once its input wire and face have been identified. -/
theorem target_role (r : Role) {o : Direction 3} {w : W}
    (hw : inW r = w) (hf : inF r = o.opposite) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  refine ⟨.role r, ?_, ?_, ?_⟩
  · rw [← hw]
    exact recv_inW r
  · exact hw
  · exact hf

theorem target_exit {o : Direction 3} {w : W}
    (hw : w = .launch) (ho : o = zp) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  subst w
  subst o
  exact ⟨.exit, rfl, rfl, rfl⟩

/-- Output of a reset serial role. -/
theorem reset_output_target (p : ResetPhase) (i : Fin (points p).length) :
    ∃ q, recv (rOutW p i) = some q ∧
      nodeInW q = rOutW p i ∧ nodeInF q = (rOutF p i).opposite := by
  by_cases h : i.val + 1 < (points p).length
  · let j : Fin (points p).length := ⟨i.val + 1, h⟩
    apply target_role (.inl (.inl ⟨p, j⟩))
    · simp [inW, rInW, rOutW, h, j]
    · simpa [inF, j] using rInF_succ p i h
  · cases p with
    | tail =>
        exact target_role (.inl (.inr true)) (by simp [inW, rOutW, h, finalW])
          (by simp [inF, rOutF, h, Tile.Construction.Prefix.WorkingReset.finalDirection])
    | lowerFirst =>
        exact target_role
          (.inl (.inl ⟨.west, ⟨0, reset_length_pos .west⟩⟩))
          (by simp [inW, rInW, rOutW, h, finalW, firstW])
          (by change rInF .west ⟨0, reset_length_pos .west⟩ =
                (rOutF .lowerFirst i).opposite
              rw [rOutF, dif_neg h]
              decide)
    | lowerMiddle =>
        exact target_role
          (.inl (.inl ⟨.west, ⟨0, reset_length_pos .west⟩⟩))
          (by simp [inW, rInW, rOutW, h, finalW, firstW])
          (by change rInF .west ⟨0, reset_length_pos .west⟩ =
                (rOutF .lowerMiddle i).opposite
              rw [rOutF, dif_neg h]
              decide)
    | west =>
        exact target_role (.inl (.inr false)) (by simp [inW, rOutW, h, finalW])
          (by simp [inF, rOutF, h, Tile.Construction.Prefix.WorkingReset.finalDirection])
    | head =>
        exact target_role (.inr (.inl (.entrance ⟨0, by decide⟩)))
          (by simp [inW, retInW, rOutW, h, finalW])
          (by simp [inF, retInF, rOutF, h,
            Tile.Construction.Prefix.WorkingReset.finalDirection])

/-- Output of a periodic-return role. -/
theorem return_output_target (r : Tile.Construction.Prefix.Return.Role)
    {o : Direction 3} {w : W} (h : (o, w) ∈ retOuts r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  cases r with
  | entrance i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst i
        exact target_role (.inr (.inl .fork)) (by rfl) (by rfl)
      · have hn : i.val + 1 < 35 := by omega
        let j : Fin 35 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.entrance j)))
        · simp [inW, retInW, j, h34]
        · by_cases h32 : i.val = 32
          · simp [inF, retInF, j, h34, h32]
          · have hj33 : j.val ≠ 33 := by dsimp [j]; omega
            simp [inF, retInF, j, h34, h32, hj33]
  | middle i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst i
        exact target_role (.inr (.inl .fork)) (by rfl) (by rfl)
      · have hn : i.val + 1 < 35 := by omega
        let j : Fin 35 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.middle j)))
        · simp [inW, retInW, j, h34]
        · by_cases h0 : i.val = 0
          · have hj1 : j.val = 1 := by dsimp [j]; omega
            simp [inF, retInF, j, h34, h0, hj1]
          · by_cases h32 : i.val = 32
            · simp [inF, retInF, j, h34, h0, h32]
            · have hj1 : j.val ≠ 1 := by dsimp [j]; omega
              have hj33 : j.val ≠ 33 := by dsimp [j]; omega
              simp [inF, retInF, j, h34, h0, h32, hj1, hj33]
  | terminal i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h35 : i.val = 35
      · have hi : i = ⟨35, by decide⟩ := Fin.ext h35
        subst i
        exact target_role (.inr (.inr (.cap ⟨0, by decide⟩))) (by rfl) (by rfl)
      · have hn : i.val + 1 < 36 := by omega
        let j : Fin 36 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.terminal j)))
        · simp [inW, retInW, j, h35]
        · by_cases h0 : i.val = 0
          · simp [inF, retInF, j, h35, h0]
          · by_cases h1 : i.val = 1
            · simp [inF, retInF, j, h35, h0, h1]
            · by_cases h3 : i.val ≤ 3
              · have hj : j.val ≤ 4 := by dsimp [j]; omega
                have hj0 : j.val ≠ 0 := by dsimp [j]; omega
                have hj1 : j.val ≠ 1 := by dsimp [j]; omega
                have hj2or : j.val = 2 ∨ 23 ≤ j.val ↔ j.val = 2 := by omega
                have hi34 : i.val ≠ 34 := by omega
                have hi22 : ¬ 22 ≤ i.val := by omega
                simp [inF, retInF, j, h35, h0, h1, h3, hj, hj0, hj1,
                  hj2or, hi34, hi22]
              · by_cases h21 : i.val ≤ 21
                · have hj5 : 5 ≤ j.val := by dsimp [j]; omega
                  have hj22 : j.val ≤ 22 := by dsimp [j]; omega
                  have hi34 : i.val ≠ 34 := by omega
                  have hi22 : ¬ 22 ≤ i.val := by omega
                  have hi4 : ¬ i.val < 4 := by omega
                  simp [inF, retInF, j, h35, h0, h1, h3, h21,
                    hj5, hj22, hi34, hi22, hi4]
                · by_cases h33 : i.val ≤ 33
                  · have hj23 : 23 ≤ j.val := by dsimp [j]; omega
                    have hi34 : i.val ≠ 34 := by omega
                    simp [inF, retInF, j, h35, h0, h1, h3, h21, h33, hj23, hi34]
                  · have hi34 : i.val = 34 := by omega
                    simp [inF, retInF, j, h35, h0, h1, h3, h21, h33, hi34]
  | fork =>
      simp only [retOuts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inl (.middle ⟨0, by decide⟩))) (by rfl) (by rfl)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inl (.terminal ⟨0, by decide⟩))) (by rfl) (by rfl)

/-- Output of one retained cap role. -/
theorem cap_output_target
    (i : Fin ((Tile.Construction.Prefix.SealLN.points .cap).length - 14)) :
    ∃ q, recv (sOutW .cap (Tile.Construction.Prefix.SealLN.capIndex i)) = some q ∧
      nodeInW q = sOutW .cap (Tile.Construction.Prefix.SealLN.capIndex i) ∧
      nodeInF q = (sOutF .cap (Tile.Construction.Prefix.SealLN.capIndex i)).opposite := by
  let ii := Tile.Construction.Prefix.SealLN.capIndex i
  by_cases h : ii.val + 1 < (Tile.Construction.Prefix.SealLN.points .cap).length
  · have hj : i.val + 1 < (Tile.Construction.Prefix.SealLN.points .cap).length - 14 := by
      dsimp [ii, Tile.Construction.Prefix.SealLN.capIndex] at h ⊢
      omega
    let j : Fin ((Tile.Construction.Prefix.SealLN.points .cap).length - 14) := ⟨i.val + 1, hj⟩
    apply target_role (.inr (.inr (.cap j)))
    · change sealInW (.cap j) = sOutW .cap ii
      simp only [sOutW, if_pos h]
      have hii : ii.val = i.val + 14 := rfl
      simp [sealInW, sInW, j, Tile.Construction.Prefix.SealLN.capIndex, hii] <;> omega
    · have hs := sInF_succ .cap ii h
      simpa [inF, sealInF, j, ii, Tile.Construction.Prefix.SealLN.capIndex] using hs
  · apply target_role (.inr (.inr .fork))
    · change sealInW .fork = sOutW .cap ii
      simp only [sOutW, if_neg h] <;> rfl
    · change sealInF .fork = (sOutF .cap ii).opposite
      rw [sOutF, dif_neg h]
      rfl

/-- Output of an unpatched seal serial role. -/
theorem seal_serial_output_target
    (p : Tile.Construction.Prefix.SealLN.Phase) (i : Fin
        (Tile.Construction.Prefix.SealLN.points p).length)
    (hp : p = .west ∨ p = .head) :
    ∃ q, recv (sOutW p i) = some q ∧ nodeInW q = sOutW p i ∧
      nodeInF q = (sOutF p i).opposite := by
  by_cases h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
  · let j : Fin (Tile.Construction.Prefix.SealLN.points p).length := ⟨i.val + 1, h⟩
    rcases hp with rfl | rfl
    · apply target_role (.inr (.inr (.west j)))
      · simp [inW, sealInW, sInW, sOutW, h, j]
      · simpa [inF, sealInF, j] using sInF_succ .west i h
    · apply target_role (.inr (.inr (.head j)))
      · simp [inW, sealInW, sInW, sOutW, h, j]
      · simpa [inF, sealInF, j] using sInF_succ .head i h
  · rcases hp with rfl | rfl
    · apply target_role (.inr (.inr .fork))
      · change sealInW .fork = sOutW .west i
        simp only [sOutW, if_neg h] <;> rfl
      · change sealInF .fork = (sOutF .west i).opposite
        rw [sOutF, dif_neg h]
        rfl
    · exact target_exit
        (by simp only [sOutW, if_neg h] <;> rfl)
        (by rw [sOutF, dif_neg h]; rfl)

/-- Output of a retained-seal role. -/
theorem seal_output_target (r : Tile.Construction.Prefix.SealLN.Role)
    {o : Direction 3} {w : W} (h : (o, w) ∈ sealOuts r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  cases r with
  | cap i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact cap_output_target i
  | west i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact seal_serial_output_target .west i (Or.inl rfl)
  | head i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact seal_serial_output_target .head i (Or.inr rfl)
  | fork =>
      simp only [sealOuts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inr (.west ⟨0, seal_length_pos .west⟩)))
          (by rfl) (by decide)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inr (.head ⟨0, seal_length_pos .head⟩)))
          (by rfl) (by decide)

/-- Every output wire names its receiver and the receiver lies across that
output face. -/
theorem output_target {r : Role} {o : Direction 3} {w : W}
    (h : (o, w) ∈ outs r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · simp only [outs, List.mem_singleton] at h
    cases h
    exact reset_output_target p i
  · simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b
      · exact target_role
          (.inl (.inl ⟨.lowerMiddle, ⟨0, reset_length_pos .lowerMiddle⟩⟩))
          (by rfl) (by decide)
      · exact target_role
          (.inl (.inl ⟨.lowerFirst, ⟨0, reset_length_pos .lowerFirst⟩⟩))
          (by rfl) (by decide)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact target_role
        (.inl (.inl ⟨.head, ⟨0, reset_length_pos .head⟩⟩))
        (by rfl) (by decide)
  · exact return_output_target r h
  · exact seal_output_target r h

@[simp] theorem exit_xm : exitTileT xm = none := rfl

@[simp] theorem exit_xp : exitTileT xp = some lnS := rfl

@[simp] theorem exit_ym : exitTileT ym = none := rfl

@[simp] theorem exit_yp : exitTileT yp = none := rfl

@[simp] theorem exit_zm : exitTileT zm = some launchS := rfl

@[simp] theorem exit_zp : exitTileT zp = none := rfl

/-- The exit tile can carry a CHAIN-wire spelling only on its launch input. -/
theorem exit_wire_face {f : Direction 3} {w : W}
    (h : exitTileT f = some (spellW w)) : f = zm ∧ w = .launch := by
  rcases f with ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · change exitTileT xm = _ at h
    simp at h
  · change exitTileT xp = _ at h
    have hh : lnS = spellW w := by simpa only [exit_xp, Option.some.injEq] using h
    exact False.elim (spellW_ne_ln w hh.symm)
  · change exitTileT ym = _ at h
    simp at h
  · change exitTileT yp = _ at h
    simp at h
  · change exitTileT zm = _ at h
    have hh : launchS = spellW w := by simpa only [exit_zm, Option.some.injEq] using h
    refine ⟨rfl, spellW_injective ?_⟩
    simpa only [spellW] using hh.symm
  · change exitTileT zp = _ at h
    simp at h

/-- A tile in `chainExitStock` carrying `spellW w` on the intended input face
is exactly the node selected by `recv`.  This is the substantive uniqueness
fact that the choice-decoder approach left open. -/
theorem node_eq_of_receiver_face {w : W} {q q' : Node}
    (hrecv : recv w = some q)
    (hface : nodeTile q' (nodeInF q) = some (spellW w)) : q' = q := by
  cases q' with
  | role r' =>
      rw [nodeTile, faces_eq] at hface
      change (TW r' (nodeInF q)).map spellW = some (spellW w) at hface
      obtain ⟨w', hw', hspell⟩ := Option.map_eq_some_iff.mp hface
      have hww : w' = w := spellW_injective hspell
      subst w'
      rcases ioT_cases (inF r') (inW r') (outs r') (nodeInF q) w hw' with hin | hout
      · have hr := recv_inW r'
        rw [← hin.2, hrecv] at hr
        exact (Option.some.inj hr).symm
      · obtain ⟨qr, hr, -, hdir⟩ := output_target hout
        rw [hrecv] at hr
        have heq : q = qr := Option.some.inj hr
        have hs : nodeInF q = (nodeInF q).opposite := by simpa [← heq] using hdir
        exact False.elim (direction_ne_opposite _ hs)
  | exit =>
      obtain ⟨hf, hw⟩ := exit_wire_face hface
      subst w
      have hr : recv (.launch : W) = some (.exit : Node) := rfl
      rw [hrecv] at hr
      exact (Option.some.inj hr).symm

end Tile.Construction.Prefix.ProbeTailRouteChainReceiver



end

-- source: Tile.Construction.Prefix.EvenWire
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenWire

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW Tag tag num ofTag ofTag_tag num_inj Incomparable prefix_cases preT)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (ioT ioOut ioT_cases TW inF inW outs firstW finalW rInF rInW rOutF rOutW rPrev retW retInF retInW retOuts)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node recv nodeInF output_target recv_inW direction_ne_opposite)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

theorem spellE_eq (w : W) : spellE w = preE (tag w) ++ restE w := by
  cases w with
  | rEdge p k =>
      show Tile.Construction.Prefix.Stitch.edge p k = ("c43-r1-Q6SER-working-reset-even[" ++
          "c43-r1-edge[" ++
        Tile.Construction.Prefix.Stitch.edgeStem p ++ ",") ++ (toString k ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Stitch.edge Tile.Construction.Prefix.Stitch.namespaceReset
      simp only [String.append_assoc]
  | retE i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "entrance" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retM i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "middle" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retT i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "terminal" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | sEdge p i =>
      show Tile.Construction.Prefix.SealLN.oddNamespace _ =
          ("c43-r1-Q6SEAL-odd[" ++ "c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName p ++ ",") ++ (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.SealLN.oddNamespace
      simp only [String.append_assoc]
  | rLower b => cases b <;> exact (String.append_empty).symm
  | _ => exact (String.append_empty).symm

/-- **The even closed prefixes of distinct tags are incomparable.** -/
theorem preE_incomparable : ∀ t t' : Tag, t ≠ t' →
    Incomparable (preE t).toList (preE t').toList := by
  decide +kernel

theorem tag_eq_of_spellE {w w' : W} (h : spellE w = spellE w') : tag w = tag w' := by
  by_contra hne
  rw [spellE_eq, spellE_eq] at h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  obtain ⟨h1, h2⟩ := preE_incomparable _ _ hne
  rcases prefix_cases _ _ hl with h3 | h3
  · exact h1 h3
  · exact h2 h3

theorem restE_eq (w : W) : restE w = restTE (tag w) (num w) := by
  cases w <;> simp only [restE, restTE, tag, num, String.append_assoc]

theorem num_eq_of_restE (t : Tag) (k k' : ℕ) (h : restTE t k = restTE t k') :
    num (ofTag t k) = num (ofTag t k') := by
  cases t <;> simp only [restTE] at h <;> simp only [ofTag, num] <;>
    try exact num_inj _ h

/-- **The even spelling of wires is injective.** -/
theorem spellE_injective : Function.Injective spellE := by
  intro w w' h
  have ht := tag_eq_of_spellE h
  rw [spellE_eq, spellE_eq, ht, String.append_right_inj, restE_eq, restE_eq, ht] at h
  have hn := num_eq_of_restE _ _ _ h
  rw [← ht, Tile.Construction.Prefix.ProbeTailRouteChainWire.num_ofTag] at hn
  rw [ht, Tile.Construction.Prefix.ProbeTailRouteChainWire.num_ofTag] at hn
  rw [← ofTag_tag w, ← ofTag_tag w', ht, hn]

theorem spellE_firstW (p : ResetPhase) :
    spellE (firstW p) = Tile.Construction.Prefix.Stitch.firstLabel p := by cases p <;> rfl

theorem spellE_finalW (p : ResetPhase) :
    spellE (finalW p) = Tile.Construction.Prefix.Stitch.finalLabel p := by cases p <;> rfl

theorem spellE_rEdge (p : ResetPhase) (k : ℕ) :
    spellE (.rEdge p k) = Tile.Construction.Prefix.Stitch.edge p k := rfl

theorem spellE_retW (p : Tile.Construction.Prefix.Return.Port) :
    spellE (retW p) = Tile.Construction.Prefix.Return.spellEven p := by cases p <;> rfl

theorem producer_eq (p : ResetPhase) :
    Tile.Construction.Prefix.Stitch.producer p = Tile.Construction.Prefix.WorkingReset.producer
        p := by cases p <;> rfl

theorem finalDirection_eq (p : ResetPhase) :
    Tile.Construction.Prefix.Stitch.finalDirection p =
        Tile.Construction.Prefix.WorkingReset.finalDirection p := by
  cases p <;> rfl

theorem reset_eq (p : ResetPhase) (i : Fin (points p).length) :
    Tile.Construction.Prefix.Stitch.resetTile p i = spellTileE (TW (.inl (.inl ⟨p, i⟩))) := by
  funext d
  simp only [Tile.Construction.Prefix.Stitch.resetTile, spellTileE, TW, inF, inW, outs, ioT, ioOut,
    rInF, rInW, rOutF, rOutW, rPrev, producer_eq, finalDirection_eq]
  by_cases h : i.val + 1 < (points p).length
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spellE_firstW, spellE_rEdge]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spellE_firstW, spellE_finalW, spellE_rEdge]

theorem fork_eq (b : Bool) :
    Tile.Construction.Prefix.Stitch.resetFork b = spellTileE (TW (.inl (.inr b))) := by
  funext d
  cases b <;>
    simp only [Tile.Construction.Prefix.Stitch.resetFork, spellTileE, TW, inF, inW, outs, ioT,
        ioOut,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> rfl

theorem ret_eq (r : Tile.Construction.Prefix.Return.Role) :
    Tile.Construction.Prefix.Return.evenFaces r = spellTileE (TW (.inr (.inl r))) := by
  funext e
  show (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spellEven = _
  simp only
      [spellTileE, TW, inF, inW,
      outs, ← Tile.Construction.Prefix.ProbeTailRouteChainTyped.ret_typed_eq,
    Option.map_map]
  congr 1
  funext p
  exact (spellE_retW p).symm

theorem faces_eq (r : Tile.Construction.Prefix.Stitch.StitchRole)
    (c : Tile.Construction.Passes.Lift.ChainStock.Role)
    (h : toChain r = some c) : Tile.Construction.Prefix.Stitch.faces r = spellTileE (TW c) := by
  cases r with
  | workingReset p i => cases h; exact reset_eq p i
  | resetFork b => cases h; exact fork_eq b
  | periodicReturn r => cases h; exact ret_eq r
  | capReentry => cases h

/-- **A respelled role carrying an output wire on the opposite face is its odd receiver.** -/
theorem typed_recv {c c' : Tile.Construction.Passes.Lift.ChainStock.Role} {o : Direction 3} {w : W}
    {q : Node}
    (hout : (o, w) ∈ outs c) (hrecv : recv w = some q)
    (hface : spellTileE (TW c') o.opposite = some (spellE w)) : q = .role c' := by
  obtain ⟨w', hw', hspell⟩ := Option.map_eq_some_iff.mp hface
  have hww : w' = w := spellE_injective hspell
  subst w'
  obtain ⟨q₀, hq₀, _, hdir₀⟩ := output_target hout
  rw [hrecv] at hq₀
  cases hq₀
  rcases ioT_cases (inF c') (inW c') (outs c') o.opposite w hw' with hin | hout'
  · have hr := recv_inW c'
    rw [← hin.2, hrecv] at hr
    exact Option.some.inj hr
  · obtain ⟨qr, hr, -, hdir⟩ := output_target hout'
    rw [hrecv] at hr
    cases hr
    rw [hdir₀, Direction.opposite_opposite] at hdir
    exact False.elim (direction_ne_opposite _ hdir.symm)

theorem spellE_ne_cap14 (w : W) : spellE w ≠ cap14 := by
  intro h
  have hpre : ∀ t : Tag, ¬ (preE t).toList <+: cap14.toList := by decide +kernel
  apply hpre (tag w)
  rw [← h, spellE_eq, String.toList_append]
  exact List.prefix_append _ _

/-- The cap re-entry's faces. -/
theorem capReentry_some {d : Direction 3} {l : String}
    (h : Tile.Construction.Prefix.Stitch.capReentry d = some l) :
    (d = Tile.Construction.Prefix.Return.xp ∧ l = spellE .toQ0) ∨
        (d = Tile.Construction.Prefix.Return.zm ∧ l = cap14) := by
  unfold Tile.Construction.Prefix.Stitch.capReentry at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

end Tile.Construction.Prefix.EvenWire



end

-- source: Tile.Construction.Prefix.EvenStitchRoles
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenStitchRoles

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W Tag tag)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (TW inF inW outs)

open Tile.Construction.Prefix.EvenWire (spellE spellTileE toChain faces_eq cap14 capReentry_some preE spellE_eq restE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Every face of a stitch role is the respelled typed tile or a cap re-entry face. -/
theorem role_face (r : Role) (d : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.Stitch.faces r d = some l) :
    (∃ c w, toChain r = some c ∧ TW c d = some w ∧ l = spellE w) ∨
      (r = .capReentry ∧ ((d = Tile.Construction.Prefix.Return.xp ∧ l = spellE .toQ0) ∨
        (d = Tile.Construction.Prefix.Return.zm ∧ l = cap14))) := by
  cases hc : toChain r with
  | some c =>
    rw [faces_eq r c hc] at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inl ⟨c, w, rfl, hw, rfl⟩
  | none =>
    cases r with
    | capReentry => exact Or.inr ⟨rfl, capReentry_some h⟩
    | _ => cases hc

theorem q_of_spellE (w : W) (h1 : w ≠ .resetEntry) (h2 : w ≠ .launch) :
    ∃ tail, spellE w = "c43-r1-Q" ++ tail := by
  have hpre : ∀ t : Tag, t ≠ .resetEntry → t ≠ .launch →
      "c43-r1-Q".toList <+: (preE t).toList := by decide +kernel
  have ht1 : tag w ≠ .resetEntry := by cases w <;> simp_all [tag]
  have ht2 : tag w ≠ .launch := by cases w <;> simp_all [tag]
  obtain ⟨t, ht⟩ := hpre (tag w) ht1 ht2
  refine ⟨String.ofList (t ++ (restE w).toList), ?_⟩
  apply String.toList_injective
  rw [spellE_eq, String.toList_append, ← ht]
  simp only [String.toList_append, String.toList_ofList, List.append_assoc]

open Tile.Construction.Prefix.SealLN (Phase serialTile firstPort finalPort)

/-- No retained even-seal role carries the direct-return exit. -/
theorem seal_no_direct (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole) (d : Direction 3) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d ≠ some .directReturn := by
  cases r with
  | cap i => exact Tile.Construction.Reset.SealDirectReturn.serial_ne_directReturn _ _ d
  | west i => exact Tile.Construction.Reset.SealDirectReturn.serial_ne_directReturn _ _ d
  | head i => exact Tile.Construction.Reset.SealDirectReturn.serial_ne_directReturn _ _ d
  | fork =>
    intro h
    change Tile.Construction.Prefix.SealLN.forkTile d = _ at h
    unfold Tile.Construction.Prefix.SealLN.forkTile at h
    split_ifs at h <;> cases h

/-- A serial seal tile carries an edge port only of its own phase, as output or input. -/
theorem serial_edge {p : Phase} {k : Fin (Tile.Construction.Prefix.SealLN.points p).length}
    {d : Direction 3}
    {p' : Phase} {n : Nat} (h : serialTile p k d = some (.edge p' n)) :
    p' = p ∧ (n = k.val ∨ n + 1 = k.val) := by
  unfold serialTile at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  all_goals first
    | (cases h; exact ⟨rfl, Or.inl rfl⟩)
    | (cases h; exact ⟨rfl, Or.inr (by omega)⟩)
    | (cases p <;> cases h <;> done)
    | (simp only [Option.some.injEq] at h
       split_ifs at h with h0
       · cases p <;> cases h <;> done
       · cases h; exact ⟨rfl, Or.inr (by omega)⟩)

theorem sealSpell_cap14 (p : Tile.Construction.Prefix.SealLN.Port)
    (h : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p = cap14) : p = .edge .cap 14 := by
  have hc : cap14 = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++ ("cap" ++ ("," ++ ("14" ++ "]]")))
    := rfl
  cases p with
  | edge ph i =>
    change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++
      toString i ++ "]]" = cap14 at h
    rw [hc] at h
    simp only [String.append_assoc, String.append_right_inj] at h
    cases ph with
    | cap =>
      change "cap" ++ ("," ++ (toString i ++ "]]")) = "cap" ++ ("," ++ ("14" ++ "]]")) at h
      simp only [String.append_right_inj, String.append_left_inj] at h
      have h14 : toString (14 : Nat) = "14" := rfl
      rw [← h14] at h
      rw [Tile.Construction.Family.DecimalNames.decimal_repr_injective _ _ h]
    | west =>
      exfalso
      have hc0 := congrArg (fun s : String => s.toList[0]?) h
      change ("west" ++ _).toList[0]? = ("cap" ++ _).toList[0]? at hc0
      rw [Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide),
        Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide)] at hc0
      exact absurd hc0 (by decide)
    | head =>
      exfalso
      have hc0 := congrArg (fun s : String => s.toList[0]?) h
      change ("head" ++ _).toList[0]? = ("cap" ++ _).toList[0]? at hc0
      rw [Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide),
        Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide)] at hc0
      exact absurd hc0 (by decide)
  | launch =>
    exfalso
    have hc7 := congrArg (fun s : String => s.toList[7]?) h
    revert hc7
    decide +kernel
  | _ => exfalso; revert h; decide +kernel

/-- **The cap re-entry edge on `zp` is received only by the first retained cap role.** -/
theorem cap14_recv (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre
        Tile.Construction.Prefix.Return.zp (some cap14)) :
    u = evenCapTile := by
  obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r _).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some cap14 at hd
  obtain ⟨p, hp, hsp⟩ := Option.map_eq_some_iff.mp hd
  have := sealSpell_cap14 p hsp
  subst this
  cases r with
  | cap i =>
    obtain ⟨_, hn⟩ := serial_edge hp
    have hi : i.val = 0 := by simp at hn; omega
    have : i = ⟨0, of_decide_eq_true capRetained15_true⟩ := Fin.ext hi
    subst this
    rfl
  | west i => exact absurd (serial_edge hp).1 (by decide)
  | head i => exact absurd (serial_edge hp).1 (by decide)
  | fork =>
    exfalso
    change Tile.Construction.Prefix.SealLN.forkTile _ = _ at hp
    unfold Tile.Construction.Prefix.SealLN.forkTile at hp
    split_ifs at hp <;> cases hp

end Tile.Construction.Prefix.EvenStitchRoles



end

-- source: Tile.Construction.Prefix.EvenStitchContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenStitchContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W Tag tag Incomparable prefix_cases)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (TW inF inW outs ioT_cases)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (output_target nodeInF)

open Tile.Construction.Prefix.EvenWire (spellE spellTileE toChain faces_eq cap14 preE spellE_eq restE spellE_injective typed_recv spellE_ne_cap14)

open Tile.Construction.Prefix.EvenPlatform (EvenCls evenHeads)

open Tile.Construction.Prefix.EvenStitchRoles (frameRole role_face evenCapTile cap14_recv seal_no_direct q_of_spellE)

open Tile.Construction.Prefix.Return (xp zp zm)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem out_rr (r : Role) (c : Tile.Construction.Passes.Lift.ChainStock.Role)
    (hc : toChain r = some c)
    {o : Direction 3} {w : W} (h : (o, w) ∈ outs c) :
    isRR (tag w) = true ∧ w ≠ .resetEntry := by
  cases r with
  | workingReset p i =>
    cases hc
    simp only [outs, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.2]
    unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.rOutW
    split_ifs
    · exact ⟨rfl, by intro h; cases h⟩
    · cases p <;> exact ⟨rfl, by intro h; cases h⟩
  | resetFork b =>
    cases hc
    simp only [outs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, by intro h; cases h⟩
  | periodicReturn r =>
    cases hc
    cases r <;>
      simp only [outs, Tile.Construction.Prefix.ProbeTailRouteChainTyped.retOuts, List.mem_cons,
          List.not_mem_nil,
        or_false, Prod.mk.injEq] at h
    all_goals first
      | (rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, by intro h; cases h⟩)
      | (rw [h.2]; split_ifs <;> exact ⟨rfl, by intro h; cases h⟩)
  | capReentry => cases hc

theorem rr_even : ∀ t : Tag, isRR t = true → t ≠ .resetEntry →
    ∃ h ∈ evenHeads, h.toList <+: (preE t).toList := by
  decide +kernel

theorem rr_seal : ∀ t : Tag, isRR t = true →
    Incomparable (preE t).toList "c43-r1-Q6SEAL-even[".toList := by
  decide +kernel

theorem even_of_rr (w : W) (h : isRR (tag w) = true) (h' : w ≠ .resetEntry) :
    EvenCls (spellE w) := by
  have ht : tag w ≠ .resetEntry := by cases w <;> simp_all [tag]
  obtain ⟨hd, hh, hp⟩ := rr_even (tag w) h ht
  refine ⟨hd, hh, hp.trans ?_⟩
  rw [spellE_eq, String.toList_append]
  exact List.prefix_append _ _

/-- A reset/return wire is never spelled in the even-seal namespace. -/
theorem rr_ne_seal (w : W) (h : isRR (tag w) = true) (rest : String) :
    spellE w ≠ "c43-r1-Q6SEAL-even[" ++ rest := by
  intro he
  rw [spellE_eq] at he
  have hl := congrArg String.toList he
  rw [String.toList_append, String.toList_append] at hl
  obtain ⟨h1, h2⟩ := rr_seal (tag w) h
  rcases prefix_cases _ _ hl with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-- A retained even-seal label is never the even spelling of a stitch output wire. -/
theorem seal_ne_out (p : Tile.Construction.Prefix.SealLN.Port) (hp : p ≠ .directReturn) (w : W)
    (h : isRR (tag w) = true) (h' : w ≠ .resetEntry) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p ≠ spellE w := by
  intro he
  cases p with
  | edge ph i =>
    refine rr_ne_seal w h ("c43-r1-edge[Q6SEAL," ++ Tile.Construction.Prefix.SealLN.phaseName ph ++
        "," ++
      toString i ++ "]]") ?_
    rw [← he]
    change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++
      toString i ++ "]]" = _
    rw [show ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," : String) =
      "c43-r1-Q6SEAL-even[" ++ "c43-r1-edge[Q6SEAL," from rfl]
    simp only [String.append_assoc]
  | forkIn => exact rr_ne_seal w h "c43-r1-Q6SEAL[fork-in]]" (by rw [← he]; rfl)
  | continuePort => exact rr_ne_seal w h "c43-r1-Q6SEAL[continue]]" (by rw [← he]; rfl)
  | stopPort => exact rr_ne_seal w h "c43-r1-Q6SEAL[stop]]" (by rw [← he]; rfl)
  | originalReset =>
    exact h' (spellE_injective (show spellE w = spellE .resetEntry from he.symm))
  | directReturn => exact hp rfl
  | launch =>
    have hw2 : w ≠ .launch := by intro hw; subst hw; exact absurd h (by decide)
    obtain ⟨tail, ht⟩ := q_of_spellE w h' hw2
    rw [ht] at he
    have hc : (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .launch).toList[7]? =
        ("c43-r1-Q" ++ tail).toList[7]? := congrArg (fun s : String => s.toList[7]?) he
    rw [Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 7 (by decide)] at hc
    revert hc
    decide +kernel

/-- **Whole-U* outgoing law of every framed Q6ESTITCH role.** -/
theorem positive_contact
    (turn : Fin 4) (r : Role) (x : PhysicalTile 3 String) (e : Direction 3)
    (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (frameRole turn r) x e) :
    e = turnJ turn (roleIn r) ∨ StitchChild turn x e.opposite ∨
      (x = Tile.Construction.Frames.Frozen.tile turn evenCapTile ∧ e.opposite = turnJ turn zp) := by
  obtain ⟨g, hu, hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  rw [frameRole, tile_face] at hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hu
  have hf : x (turnJ turn d).opposite = some (Tile.Construction.Frames.Frozen.label turn l) := hv
  rcases role_face r d l hl with ⟨c, w, hc, hw, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases ioT_cases _ _ _ d w hw with ⟨hin, _⟩ | hout
    · left
      rw [hin]
      simp only [roleIn, hc]
    · right; left
      obtain ⟨hrr, hne⟩ := out_rr r c hc hout
      obtain ⟨q, hrecv, _, hdir⟩ := output_target hout
      rcases star_recv turn r d _ hl (even_of_rr w hrr hne) x hx hf with
        ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · obtain ⟨r', rfl, hr'⟩ := (Tile.Construction.Prefix.Stitch.mem_fibre_iff _ _ _).mp hu
        rcases role_face r' d.opposite _ hr' with ⟨c', w', hc', hw', hsp⟩ |
          ⟨rfl, ⟨hd, hsp⟩ | ⟨hd, hsp⟩⟩
        · have hww : w' = w := spellE_injective hsp.symm
          subst hww
          have hq := typed_recv hout hrecv (by
            change (TW c' d.opposite).map spellE = _
            rw [hw']; rfl)
          subst hq
          refine ⟨r', rfl, ?_⟩
          change inF c' = d.opposite at hdir
          simp only [roleIn, hc', hdir, turnJ_opp]
        · refine ⟨.capReentry, rfl, ?_⟩
          simp only [roleIn, toChain]
          rw [← hd, turnJ_opp]
        · exact absurd hsp (spellE_ne_cap14 w)
      · exfalso
        obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
        obtain ⟨sr, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
        change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces sr _).map
            Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
          some (spellE w) at hd
        obtain ⟨p, hp, hsp⟩ := Option.map_eq_some_iff.mp hd
        have hpd : p ≠ .directReturn := by
          rintro rfl; exact seal_no_direct sr _ hp
        exact seal_ne_out p hpd w hrr hne hsp
  · left; rfl
  · right
    have hE : EvenCls cap14 :=
      ⟨"c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,cap,", by simp [evenHeads], by decide +kernel⟩
    rcases star_recv turn .capReentry zm _ hl hE x hx hf with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exfalso
      obtain ⟨r', rfl, hr'⟩ := (Tile.Construction.Prefix.Stitch.mem_fibre_iff _ _ _).mp hu
      rcases role_face r' _ _ hr' with ⟨_, w', _, _, hsp⟩ | ⟨_, ⟨hd, _⟩ | ⟨hd, _⟩⟩
      · exact spellE_ne_cap14 w' hsp.symm
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
    · right
      refine ⟨by rw [cap14_recv u hu], ?_⟩
      rw [← turnJ_opp]
      rfl

end Tile.Construction.Prefix.EvenStitchContact



end

-- source: Tile.Construction.Prefix.EvenSealContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenSealContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem typed_eq (r : SRole) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r =
        Tile.Construction.Prefix.SealLN.typedFaces (emb r) := by
  cases r with
  | cap i =>
    funext e
    have hidx : (⟨i.val + 15, by have := i.isLt; omega⟩ :
        Fin (Tile.Construction.Prefix.SealLN.points .cap).length) =
        Tile.Construction.Prefix.SealLN.capIndex ⟨i.val + 1, by have := i.isLt; omega⟩ :=
      Fin.ext (by simp only [Tile.Construction.Prefix.SealLN.capIndex] <;> omega)
    change Tile.Construction.Prefix.SealLN.serialTile .cap _ e =
        Tile.Construction.Prefix.SealLN.capTile _ e
    unfold Tile.Construction.Prefix.SealLN.capTile
    rw [if_neg (by simp), if_neg (by simp), hidx]
  | west i => rfl
  | head i => rfl
  | fork => rfl

theorem sealTile_apply (r : SRole) (d : Direction 3) :
    sealTile r d = (Tile.Construction.Prefix.SealLN.typedFaces (emb r) d).map
        Tile.Construction.Prefix.Lo3PrefixEven.sealSpell := by
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d).map _ = _
  rw [typed_eq]

theorem tw_eq (r : SRole) (d : Direction 3) :
    (Tile.Construction.Prefix.SealLN.typedFaces (emb r) d).map
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealW =
      Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r) d :=
  Tile.Construction.Prefix.ProbeTailRouteChainTyped.seal_typed_eq (emb r) d

theorem head_len : (Tile.Construction.Prefix.SealLN.points .head).length = 7 := by decide

theorem out_sealW (r : SRole) {o : Direction 3}
    {w : Tile.Construction.Prefix.ProbeTailRouteChainWire.W}
    (h : (o, w) ∈ Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealOuts (emb r)) :
    IsSealW w ∧ w ≠ .sEdge .cap 14 := by
  cases r with
  | cap i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealOuts, List.mem_singleton,
        Prod.mk.injEq] at h
    rw [h.2]
    unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.sOutW
    split_ifs
    · refine ⟨trivial, ?_⟩
      simp only [Tile.Construction.Prefix.SealLN.capIndex, ne_eq,
          Tile.Construction.Prefix.ProbeTailRouteChainWire.W.sEdge.injEq,
        true_and]
      omega
    · exact ⟨trivial, by intro h; cases h⟩
  | west i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealOuts, List.mem_singleton,
        Prod.mk.injEq] at h
    rw [h.2]
    unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.sOutW
    split_ifs
    · exact ⟨trivial, by intro h; cases h⟩
    · exact ⟨trivial, by intro h; cases h⟩
  | head i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealOuts, List.mem_singleton,
        Prod.mk.injEq] at h
    rw [h.2]
    unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.sOutW
    split_ifs with hlt
    · exact ⟨trivial, by intro h; cases h⟩
    · exfalso
      have h1 := i.isLt
      simp only [head_len] at hlt h1
      omega
  | fork =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealOuts, List.mem_cons,
        List.not_mem_nil,
      or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨trivial, by intro h; cases h⟩

/-- **Whole-U* outgoing law of every framed retained even-seal role.** -/
theorem positive_contact (turn : Fin 4) (r : SRole) (x : PhysicalTile 3 String)
    (e : Direction 3)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (frameSeal turn r) x e) :
    e = turnJ turn (sealIn r) ∨ SealChild turn x e.opposite ∨
      (x = Tile.Construction.Family.OriginE.rotate turn Tile.Construction.Family.OriginE.seal0 ∧
        e.opposite = turnJ turn Tile.Checker.TreeStock.ym) := by
  obtain ⟨g, hu, hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  rw [frameSeal, tile_face, sealTile_apply] at hu
  obtain ⟨l, hl0, rfl⟩ := Option.map_eq_some_iff.mp hu
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hl0
  have hf : x (turnJ turn d).opposite =
      some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p)) := hv
  have hw : Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r) d =
      some (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealW p) := by
    rw [← tw_eq, hp]; rfl
  rcases Tile.Construction.Prefix.ProbeTailRouteChainTyped.ioT_cases _ _ _ d _ hw with
      ⟨hin, _⟩ | hout
  · exact Or.inl (by rw [hin]; rfl)
  · obtain ⟨hsw, hne⟩ := out_sealW r hout
    have hps : SealPort p := hsw
    rcases star_recv turn r d p hps hp x hx hf with ⟨r', rfl, hr'⟩ | ⟨rfl, _, hD⟩ | hcap
    · right; left
      obtain ⟨q, hrecv, _, hdir⟩ :=
          Tile.Construction.Prefix.ProbeTailRouteChainReceiver.output_target hout
      have hq := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_eq_of_receiver_face
          (q' := .role (cr r'))
        hrecv (by
          rw [hdir]
          change Tile.Construction.Passes.Lift.ChainStock.faces (cr r') d.opposite = _
          rw [Tile.Construction.Prefix.ProbeTailRouteChainTyped.faces_eq]
          change (Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r') d.opposite).map
            Tile.Construction.Prefix.ProbeTailRouteChainWire.spellW = _
          rw [← tw_eq, hr']
          rfl)
      subst hq
      refine ⟨r', rfl, ?_⟩
      change Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF (cr r') = d.opposite at hdir
      change turnJ turn (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF (cr r')) = _
      rw [hdir, turnJ_opp]
    · right; right
      refine ⟨rfl, ?_⟩
      rw [← hD, Equiv.apply_symm_apply]
    · exfalso
      subst hcap
      exact hne rfl

end Tile.Construction.Prefix.EvenSealContact



end

-- source: Tile.Construction.Orientation.EvenSplice
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.EvenSplice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tileRaw_stitch (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole) :
    tileRaw (.stitch turn r) = Tile.Construction.Prefix.EvenStitchRoles.frameRole turn r := rfl

theorem tileRaw_eseal (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole) :
    tileRaw (.eseal turn r) = Tile.Construction.Prefix.EvenSealContact.frameSeal turn r := rfl

theorem input_stitch (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole) :
    input (.stitch turn r) = turnJ turn (Tile.Construction.Prefix.EvenStitchContact.roleIn r) := rfl

theorem input_eseal (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole) :
    input (.eseal turn r) = turnJ turn (Tile.Construction.Prefix.EvenSealContact.sealIn r) := rfl

/-- The first retained even-seal cap takes the cap re-entry on `zp`. -/
theorem evenCap0_in : Tile.Construction.Prefix.EvenSealContact.sealIn
    Tile.Construction.Prefix.EvenStitchRoles.evenCap0 =
    Tile.Construction.Prefix.Return.zp := by
  decide +kernel

/-- Q6ESTITCH: children are stitch roles and the first retained even-seal cap (input `zp`). -/
theorem stitch_case (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole) :
    Case (.stitch turn r) := by
  intro u e hu hpos
  rcases Tile.Construction.Prefix.EvenStitchContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨.stitch turn r', ?_, ?_⟩
    · rw [tileRaw_stitch]; exact hx.symm
    · rw [input_stitch]; exact hd.symm
  · refine Or.inr ⟨.eseal turn Tile.Construction.Prefix.EvenStitchRoles.evenCap0, ?_, ?_⟩
    · rw [tileRaw_eseal]; exact hx.symm
    · rw [input_eseal, hd, evenCap0_in]

/-- Retained even seal: children are retained even-seal roles, or (head cell 5) the ORIGIN
seal tile on its `ym` face. -/
theorem seal_case (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.eseal turn r)) u e) :
    (e = input (.eseal turn r) ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (u = Tile.Construction.Family.OriginE.rotate turn Tile.Construction.Family.OriginE.seal0 ∧
        e.opposite = turnJ turn Tile.Checker.TreeStock.ym) := by
  rw [tileRaw_eseal] at hpos
  rcases Tile.Construction.Prefix.EvenSealContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | h
  · exact Or.inl (Or.inl h)
  · refine Or.inl (Or.inr ⟨.eseal turn r', ?_, ?_⟩)
    · rw [tileRaw_eseal]; exact hx.symm
    · rw [input_eseal]; exact hd.symm
  · exact Or.inr h

end Tile.Construction.Orientation.EvenSplice



end

-- source: Tile.Construction.Orientation.OrientationCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem stitch_case (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole) :
    SumCase (.even (.stitch turn r)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.EvenSplice.stitch_case turn r u e hu hpos with
      h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.even s', hx, hd⟩

/-- The retained even seal's original ORIGIN child now belongs to the sum.
The ORIGIN block's own gate child remains an external obligation. -/
theorem evenSeal_case (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole) :
    SumCase (.even (.eseal turn r)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.EvenSplice.seal_case turn r u e hu hpos with
      (h | ⟨child,hchild,hinput⟩) | ⟨hchild,hinput⟩
  · exact Or.inl h
  · exact Or.inr ⟨.even child,hchild,hinput⟩
  · have member : Tile.Construction.Family.OriginE.rotate turn
      Tile.Construction.Family.OriginE.seal0 ∈ starInventory.stock :=
      hchild ▸ hu
    refine Or.inr ⟨.origin (.seal turn member),hchild.symm,?_⟩
    change e.opposite = Tile.Construction.Orientation.Origin.σ turn ym
    have frame : Tile.Construction.Orientation.Origin.σ turn ym =
        Tile.Construction.Family.OwnedFrame.turnJ turn ym := by
      fin_cases turn <;> rfl
    rw [frame]
    exact hinput

end Tile.Construction.Orientation.OrientationCertificate



end

-- source: Tile.Construction.Orientation.Closure
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Closure

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem lift {s : Tile.Construction.Orientation.OrientationCertificate.Src}
    (h : Tile.Construction.Orientation.OrientationCertificate.SumCase s) : SumCase (.base s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩

theorem even_case_proof : ∀ s : Tile.Construction.Orientation.EvenSplice.Src, SumCase (.base (.even s))
  | .stitch turn r => lift (Tile.Construction.Orientation.OrientationCertificate.stitch_case turn r)
  | .eseal turn r => lift (Tile.Construction.Orientation.OrientationCertificate.evenSeal_case turn
      r)

end Tile.Construction.Orientation.Closure



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Closure in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ s : Tile.Construction.Orientation.EvenSplice.Src, SumCase (.base (.even s)) :=
  @Tile.Construction.Orientation.Closure.even_case_proof
end
