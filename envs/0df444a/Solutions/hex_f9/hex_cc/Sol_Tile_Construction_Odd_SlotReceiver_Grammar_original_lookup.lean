-- Prove2me | solution 1 for Tile.Construction.Odd.SlotReceiver.Grammar.original_lookup
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:09:18.318637+00:00
-- url     : https://prove2.me/submissions/6e7f1cfb-1646-4808-993a-a8139e84147e

import Definitions.hex_14.hex_32.Def_Tile_Construction_Odd_SlotReceiver
import Mathlib.Data.List.Basic
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Core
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
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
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
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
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
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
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
import Mathlib.Logic.Relation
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
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

end LocatedTree

end Tile.Checker



end

-- source: Tile.Construction.Odd.SlotReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Odd.SlotReceiver

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

namespace Grammar

open Tile.Checker.CBPDescriptor

/-- Preserve the exact absolute source index through original tree lookup. -/
theorem lookup_good {lo n : Nat} (tree : LocatedTree (Template true) lo n)
    (good : AllGood tree) {j : Nat} {value : Nat × Bool × String}
    (lookup : (tree.render Template.render).get? j = some value) :
    ∃ form : Form, form.Pos (lo+j) ∧ value = form.render := by
  induction tree generalizing j with
  | leaf => simp [LocatedTree.render,IndexTree.T.get?] at lookup
  | @node lo nl nr left value0 right ihl ihr =>
      obtain ⟨gl,⟨form,pos,render⟩,gr⟩ := good
      simp only [LocatedTree.render,IndexTree.T.get?,LocatedTree.render_size] at lookup
      split_ifs at lookup with less equal
      · exact ihl gl lookup
      · exact ⟨form,by simpa only [equal] using pos,(Option.some.inj lookup).symm.trans render⟩
      · obtain ⟨form,pos,render⟩ := ihr gr lookup
        refine ⟨form,?_,render⟩
        have same : lo+nl+1+(j-nl-1) = lo+j := by omega
        simpa only [same] using pos

theorem good_of {i : Nat} (d : Template true i) (form : Form)
    (pos : form.Pos i) (render : Template.render i d = form.render) : Good d :=
  ⟨form,pos,render⟩

/-- The grammar is proved of the installed positioned tree itself.  The
only computation is the kernel's small literal body/position equality at
its original constructors, not a generated or evaluated template table. -/
theorem original_good : AllGood oddTemplatesDescTree := by
  simp only [oddTemplatesDescTree,oddTemplatesDescBlock0,oddTemplatesDescBlock1,
    oddTemplatesDescBlock2,oddTemplatesDescBlock3,oddTemplatesDescBlock4,
    oddTemplatesDescBlock5,oddTemplatesDescBlock6,oddTemplatesDescBlock7,AllGood,
    true_and,and_true]
  repeat' apply And.intro
  · refine good_of _ (Form.tail ⟨0, by decide⟩) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.tail ⟨1, by decide⟩) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.tail ⟨2, by decide⟩) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.tail ⟨3, by decide⟩) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ln ⟨0, by decide⟩) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.lo false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ln ⟨1, by decide⟩) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r0_w0_sb_sc) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 32) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 33) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 34) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 35) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 36) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 37) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 38) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 39) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 40) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 41) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 42) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 43) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 44) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 45) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 46) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 47) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 48) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 49) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 50) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 51) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 52) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 53) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 54) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 55) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 56) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 57) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 58) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 59) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 60) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 61) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.guide true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.reset) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 5) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 6) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 7) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 8) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bi) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 9) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 10) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 11) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 12) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 13) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 14) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 15) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 16) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false false 17) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge false false 0 false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.cp) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge false false 0 true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair false false 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair false false 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair false false 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair false false 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair false false 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.branch false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.branch true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 5) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 6) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 7) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge false false 1 false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge false false 1 true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 9) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 10) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 11) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 12) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.q false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 13) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 14) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 15) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 16) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 17) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 18) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 19) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 20) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 21) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 22) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.d false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 23) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 24) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 25) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 26) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 27) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false false 28) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.lo true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.guide false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.sa false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 5) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 6) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 7) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 8) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 9) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 10) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 11) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r0_w0_sa_sa2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 12) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 13) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 14) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 15) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 16) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 17) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 18) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 19) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 20) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 21) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r0_w0_sa_sb) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 22) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 23) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 24) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 25) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 26) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 27) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 28) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 29) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 30) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.edge 31) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r0_w1_sb_sc) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 5) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 6) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 7) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 8) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 9) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 10) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 11) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 12) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 13) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 14) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np false true 15) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge false true 0 false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge false true 0 true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair false true 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair false true 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair false true 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair false true 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair false true 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 5) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 6) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 7) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 8) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 9) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 10) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 11) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge false true 1 false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge false true 1 true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 13) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 14) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 15) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 16) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 17) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 18) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 19) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 20) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 21) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 22) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 23) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 24) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 25) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 26) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 27) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 28) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 29) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret false true 30) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r0_w1_sa_sa2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r0_w1_sa_sb) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r1_w0_sb_sc) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 5) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 6) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 7) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 8) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 9) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 10) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 11) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 12) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true false 13) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge true false 0 false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge true false 0 true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair true false 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair true false 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair true false 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair true false 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair true false 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 5) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 6) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 7) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge true false 1 false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge true false 1 true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 9) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 10) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 11) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 12) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 13) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 14) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 15) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 16) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.q true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 17) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 18) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 19) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 20) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 21) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 22) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 23) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 24) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 25) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 26) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.d true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 27) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true false 28) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.sa true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r1_w0_sa_sa2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r1_w0_sa_sb) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r1_w1_sb_sc) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 5) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 6) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 7) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 8) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 9) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 10) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.np true true 11) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge true true 0 false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge true true 0 true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair true true 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair true true 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair true true 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair true true 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.repair true true 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 0) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 1) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 3) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 4) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 5) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 6) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 7) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 8) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 9) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 10) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 11) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge true true 1 false) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.bridge true true 1 true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 13) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 14) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 15) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 16) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 17) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 18) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.q true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 19) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 20) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 21) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 22) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 23) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 24) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 25) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 26) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 27) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 28) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.d true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 29) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.ret true true 30) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.sa true) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r1_w1_sa_sa2) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl
  · refine good_of _ (Form.store .o_r1_w1_sa_sb) ?_ ?_ <;> first | (dsimp only [Form.Pos]; decide) | rfl

/-- Every successful lookup is a source semantic form at its exact class. -/
theorem original_lookup_proof (c : Nat) (value : Nat × Bool × String)
    (h : oddTemplates[c]? = some value) :
    ∃ form : Form, form.Pos c ∧ value = form.render := by
  change (oddTemplatesDescTree.render Template.render).toList.toArray[c]? = some value at h
  rw [LocatedTree.array_lookup_eq] at h
  simpa only [Nat.zero_add] using lookup_good oddTemplatesDescTree original_good h

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

open Tile.Construction.Select.StoreSpelling

end Grammar

section NativeForm

open Tile.Construction.Select.SpellInj

end NativeForm

namespace Grammar

open Tile.Checker.CBPDescriptor Tile.Construction.Select.StoreSpelling

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

end Grammar

end Tile.Construction.Odd.SlotReceiver



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Odd in
open Tile.Construction.Odd.SlotReceiver in
open Tile.Construction.Odd.SlotReceiver.Grammar in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.Select in
open Tile.Checker.CBPDescriptor in
theorem solution :
    ∀ (c : Nat) (value : Nat × Bool × String)
    (h : oddTemplates[c]? = some value),
    ∃ form : Form, form.Pos c ∧ value = form.render :=
  @Tile.Construction.Odd.SlotReceiver.Grammar.original_lookup_proof
end
