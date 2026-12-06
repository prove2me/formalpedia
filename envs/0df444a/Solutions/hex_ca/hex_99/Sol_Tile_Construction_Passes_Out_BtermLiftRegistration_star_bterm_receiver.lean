-- Prove2me | solution 1 for Tile.Construction.Passes.Out.BtermLiftRegistration.star_bterm_receiver
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:59:16.350656+00:00
-- url     : https://prove2.me/submissions/0da835fb-7570-4abd-ba1a-08d75d62d2d3

import Theorems.hex_8f.hex_9a.Thm_Tile_Construction_Passes_Out_BtermLiftOwnership_foreign_free
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_a3.hex_26.Thm_Tile_Construction_Passes_Cbp_FupFace_station_class_lt
import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
import Theorems.hex_e6.hex_e1.Thm_Tile_Construction_Passes_Out_BtermLiftContact_framed_lft_initial_receiver
import Theorems.hex_c8.hex_5c.Thm_Tile_Construction_Family_FLaunchFree_FLaunchStructuralProof_trv_inert
import Theorems.hex_67.hex_ce.Thm_Tile_Construction_Family_FLaunchFree_FLaunchStructuralProof_tdn_inert
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Char.Basic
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
import Init.Data.String.Lemmas.Splits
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
import Init.Prelude
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Tactic
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Std.Data.String.ToNat
import Mathlib
import Aesop.Search.Queue
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.SizeOf
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Control.Id
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Multiset.Filter
import Init.Classical
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Internal.Linear
import Init.Data.Vector.Basic
import Init.WFExtrinsicFix
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.SDiff
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Ext
import Init.Tactics
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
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
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Data.Nat.Nth
import Batteries.Tactic.OpenPrivate
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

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

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree

end Tile.Checker



end

-- source: Tile.Checker.CBPDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor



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

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Source faces obey the grammar by endpoint provenance, without a stock scan. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | tailRest i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | lower ph i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | west i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace, Direction.opposite, AxisSign.opposite]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | head i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | tailFork | middleFork =>
    simp only [sourceFaces] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]

/-- All source-family faces satisfy the direct grammar. -/
theorem stringFamily_faceLabelsIn (side : Fin 4) :
    (stringFamily side).FaceLabelsIn (baseAllows side) := by
  intro i d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i.parity, i.key, p, sourceFaces_portFace i.role d p hp, hs⟩

end Tile.Construction.Family.SelectKeyedRoute



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts



end

-- source: Tile.Construction.Passes.Tdm.PassFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.PassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

namespace Guide

open Tile.Construction.Passes.Tdm.GuideFamily

open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint)

end Guide

open Tile.Construction.Passes.Tdm.StationShear

open Tile.Construction.Passes.Tdm.ForkFamily

open Tile.Construction.Passes.Tdm.RouteShear

theorem component_stock :
    componentFamily.stock =
      ((shearedStationFamily.stock ∪ Guide.family.stock) ∪ forkFamily.stock) ∪
        shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Passes.Tdm.PassFamily



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Labels.LabelOwnershipCBP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipCBP

open Tile.ATAM Tile.Geometry

theorem station_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stationStringFamily side).FaceLabelsIn
        (stationAllows side) := by
  intro i e s h
  change ((Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e).map
    (Tile.Construction.Family.SelectSpelling.spell side) = some s at h
  obtain ⟨l, hl, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, l, hl, hs⟩

theorem native_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stringFamily side).FaceLabelsIn (nativeAllows side) := by
  intro i e s h
  cases i with
  | inl i => exact Or.inl (station_sound side i e s h)
  | inr i =>
    exact Or.inr
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily_faceLabelsIn side i e s h)

theorem frame_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side) := by
  intro i e l h
  change ((Tile.Construction.Family.Select.stringFamily side).gen i
    ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side).val)).symm e)).map
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, native_sound side i _ s hs, hl⟩

end Tile.Construction.Labels.LabelOwnershipCBP



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Filling a `{0}`/`{1}` placeholder keeps the `c43-r1-BF0:` stem. -/
theorem cbp_fill_pre (x arg needle : String) (hn : needle = "{0}" ∨ needle = "{1}")
    (hx : Pre "c43-r1-BF0:" x) : Pre "c43-r1-BF0:" (x.replace needle arg) := by
  obtain ⟨tail, rfl⟩ := hx
  rcases hn with rfl | rfl
  · exact replace_keep _ tail _ arg (by decide) (by decide)
  · exact replace_keep _ tail _ arg (by decide) (by decide)

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

theorem StemIn.lit {P : List String} {ℓ : String} (h : ℓ ∈ P) : StemIn P ℓ :=
  ⟨ℓ, h, "", by simp⟩

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Labels.WorldAtActCensusFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.WorldAtActCensusFrameZero

/-- `toString` of a string is the string (the simp lemma of the source environment). -/
theorem toString_string_eq (s : String) : toString s = s := rfl

/-- The launch character lists are the four framed constructor families.  The rule side is
normalised by rewriting: the four sides, the frame suffix `@F<-side>`, the side digit and the
parity letter are unfolded and each spelling is read back as characters
(`String.reduceToList`); the literal side is only unfolded.  Nothing is decided. -/
theorem launchChars_eq_flatMap :
    Tile.Construction.FrameZero.Z10BInert.launchChars =
      (List.finRange 4).flatMap (fun side : Fin 4 =>
        (Tile.Construction.Select.StoreSpelling.launchSet side).map String.toList) := by
  simp [toString_string_eq, Tile.Construction.FrameZero.Z10BInert.launchChars,
      Tile.Construction.Select.StoreSpelling.launchSet, List.finRange_succ,
    Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex, Fin.neg_def,
    Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.launchSpell,
    Tile.Construction.Family.SelectKeyedRoute.parityName, Nat.toString_eq_repr, Nat.repr_of_lt,
    Nat.digitChar, Nat.toDigits_of_lt_base]

/-- The launch labels are the literal character lists of the kernel check. -/
theorem launch_chars : ∀ i : Fin 4, ∀ L ∈ Tile.Construction.Select.StoreSpelling.launchSet i,
    L.toList ∈ Tile.Construction.FrameZero.Z10BInert.launchChars := by
  intro i L hL
  rw [launchChars_eq_flatMap]
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem hL⟩

theorem bfLit_eq : Tile.Construction.Select.StoreSpelling.bfChars =
    Tile.Construction.FrameZero.Z10BInert.bfLit := by
  simp only [Tile.Construction.Select.StoreSpelling.bfChars,
      Tile.Construction.FrameZero.Z10BInert.bfLit]

end Tile.Construction.Labels.WorldAtActCensusFrameZero



end

-- source: Tile.Construction.Family.FLaunchFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FLaunchFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep)

namespace FLaunchStructuralProof

theorem CentreStem.lit {ℓ : String} (h : CentreSep ℓ) : CentreStem ℓ :=
  ⟨ℓ, "", h, by simp⟩

theorem CentreStem.append {ℓ : String} (h : CentreStem ℓ) (x : String) :
    CentreStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- The two literal heads are the rendering of the original source rule. -/
theorem lftLaunchHead_eq_rule (par : Bool) :
    lftLaunchHead par = lftLaunchRule par := by
  cases par <;> rfl

theorem fup_launch_prefix (side : Fin 4) (par : Bool) :
    fupLaunchPrefix.toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .fup).toList := by
  let q := Tile.Construction.Family.SelectKeyedRoute.parityName (!par)
  let rest := toString side.val ++ ":north[north17[base,lo[" ++ q ++ "," ++ q ++
    ":kFUP.1,3]]]"
  refine ⟨rest.toList, ?_⟩
  rw [← String.toList_append]
  apply congrArg String.toList
  change ("c43-r1-" ++ "FUP") ++ rest = _
  simp [Tile.Construction.Labels.WorldAtActCensusFrameZero.toString_string_eq, fupLaunchPrefix, rest, q, Tile.Construction.Family.SelectKeyedRoute.launchSpell,
    String.append_assoc]
  simp only [← String.append_assoc, String.reduceAppend]

theorem bterm_launch_eq (side : Fin 4) (par : Bool) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .bterm = lftLaunchHead par := by
  rw [lftLaunchHead_eq_rule]
  rfl

/-- Every launch extends the FUP prefix or one parity-specific LFT head.
The proof eliminates source constructors and preserves an arbitrary frame suffix. -/
theorem launchChars_prefix_cover (L : List Char)
    (hL : L ∈ Tile.Construction.FrameZero.Z10BInert.launchChars) :
    fupLaunchPrefix.toList <+: L ∨ ∃ par : Bool, (lftLaunchHead par).toList <+: L := by
  rw [Tile.Construction.Labels.WorldAtActCensusFrameZero.launchChars_eq_flatMap] at hL
  obtain ⟨side, _, hside⟩ := List.mem_flatMap.mp hL
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hside
  unfold Tile.Construction.Select.StoreSpelling.launchSet at hs
  obtain ⟨par, _, hmem⟩ := List.mem_flatMap.mp hs
  obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hmem
  have hk : key = Tile.Construction.Family.SelectKeyedRoute.Key.fup ∨
      key = Tile.Construction.Family.SelectKeyedRoute.Key.bterm := by
    simpa only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using hkey
  rcases hk with rfl | rfl
  · left
    change fupLaunchPrefix.toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .fup ++ _).toList
    rw [String.toList_append]
    exact (fup_launch_prefix side par).trans (List.prefix_append _ _)
  · right
    refine ⟨par, ?_⟩
    change (lftLaunchHead par).toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .bterm ++ _).toList
    rw [bterm_launch_eq, String.toList_append]
    exact List.prefix_append _ _

/-- Incomparable prefixes cannot both extend to the same word. -/
theorem launch_prefix_excluded {p q L : List Char}
    (h : Tile.Construction.Prefix.Q6ECodebook.incomparable p q = true) (hq : q <+: L) : ¬ p <+:
        L := by
  intro hp
  simp only [Tile.Construction.Prefix.Q6ECodebook.incomparable, Bool.and_eq_true, Bool.not_eq_true']
      at h
  rcases List.prefix_or_prefix_of_prefix hp hq with h' | h'
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h
    cases h.1
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h
    cases h.2

/-- Fixed source heads exclude every side and every appended frame label. -/
theorem CentreSep.of_clashes {p : String}
    (hbf : Tile.Construction.Prefix.Q6ECodebook.incomparable
        Tile.Construction.FrameZero.Z10BInert.bfLit p.toList = true)
    (hfup : Tile.Construction.Prefix.Q6ECodebook.incomparable p.toList fupLaunchPrefix.toList =
        true)
    (hlft : ∀ par : Bool,
      Tile.Construction.Prefix.Q6ECodebook.incomparable p.toList (lftLaunchRule par).toList =
          true) :
    CentreSep p := by
  refine ⟨hbf, ?_⟩
  intro L hL
  rcases launchChars_prefix_cover L hL with hp | ⟨par, hp⟩
  · exact launch_prefix_excluded hfup hp
  · rw [lftLaunchHead_eq_rule] at hp
    exact launch_prefix_excluded (hlft par) hp

/-- A list-level prefix gives a string-level head. -/
theorem eq_append_of_prefix {P ℓ : String} (h : P.toList <+: ℓ.toList) :
    ∃ r, ℓ = P ++ r := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem prefix_lit_append {A B : String} (x : String) (h : A.toList <+: B.toList) :
    A.toList <+: (B ++ x).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem intercalate_head (s b : String) (l : List String) :
    ∃ r, String.intercalate s (b :: l) = b ++ r := by
  cases l with
  | nil => exact ⟨"", by simp [String.intercalate_singleton]⟩
  | cons c l =>
    exact ⟨s ++ String.intercalate s (c :: l), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

/-- Every DELAY label is spelled (after frame tagging) with a separating
literal head: north17 station ports, guide ports, reset starts, west-chain
and route ports, the unused excursion fallback, and the TRV gate base. -/
theorem dly_name (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  apply eq_append_of_prefix
  unfold Tile.Construction.Passes.Delay.Control.stateName
  split
  · exact prefix_lit_append _ (by decide : ("DLY.":String).toList <+: ("DLY.I":String).toList)
  · simp only [String.toList_append, List.append_assoc]
    exact (by decide : ("DLY.":String).toList <+: ("DLY.O":String).toList).trans
      (List.prefix_append _ _)

theorem delay_taggedSpell_stem (a : Tile.Construction.Passes.Delay.Core.Label) :
    CentreStem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    cases port
    case lo p s n =>
      obtain ⟨r, hr⟩ := dly_name s
      ((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.portSpell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.northBase | (first | unfold Tile.Construction.Passes.Delay.Control.sourceStateName | (fail "r5fl_unfold: nothing to unfold")))))))))
      (try dsimp only)
      rw [hr]
      cases p <;> (simp only [← String.append_assoc]; (repeat (first
          | exact CentreStem.lit (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
          | apply CentreStem.append)))
    all_goals
      (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.portSpell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.northBase | (fail "r5fl_unfold: nothing to unfold")))))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> (repeat (first
            | exact CentreStem.lit (by
                exact CentreSep.of_clashes (by decide) (by decide)
                  (by intro par; cases par <;> decide))
            | apply CentreStem.append))
  | guide μ p next port =>
    cases port <;>
      (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell | (fail "r5fl_unfold: nothing to unfold")))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> (repeat (first
            | exact CentreStem.lit (by
                exact CentreSep.of_clashes (by decide) (by decide)
                  (by intro par; cases par <;> decide))
            | apply CentreStem.append))
  | excursion μ p k port =>
    ((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (fail "r5fl_unfold: nothing to unfold")))))
    (try dsimp only)
    exact CentreStem.lit (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))
  | resetStart μ p token =>
    (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell | (fail "r5fl_unfold: nothing to unfold")))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc]))
    (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append))
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.WestSpelling.spell | (first | unfold Tile.Construction.Passes.Delay.WestSpelling.portSpell | (fail "r5fl_unfold: nothing to unfold"))))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> (repeat (first
            | exact CentreStem.lit (by
                exact CentreSep.of_clashes (by decide) (by decide)
                  (by intro par; cases par <;> decide))
            | apply CentreStem.append))
  | route μ p k port =>
    cases port <;>
      (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.Spelling.routeSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.routePortSpell | (fail "r5fl_unfold: nothing to unfold"))))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> (repeat (first
            | exact CentreStem.lit (by
                exact CentreSep.of_clashes (by decide) (by decide)
                  (by intro par; cases par <;> decide))
            | apply CentreStem.append))
  | gate μ p =>
    cases μ <;> cases p <;> exact CentreStem.lit (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => CentreStem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a

end FLCTrv

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

theorem modeSpell_stem {a : String} (h : CentreStem a) (μ : Mode) :
    CentreStem (modeSpell μ a) :=
  h.append _

/-- A north17 label of a family other than `lo` separates by its family head. -/
theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (hf : CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  unfold Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.North.rawLab
  apply modeSpell_stem
  simp only [← String.append_assoc]
  repeat (first | exact CentreStem.lit hf | apply CentreStem.append)

/-- The `lo` family: the head runs through the TDM state name `…:kTDM.`. -/
theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String)
    (hf : family = "lo" ∨ CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) := by
  rcases hf with rfl | hf
  · obtain ⟨r, hr⟩ := intercalate_head "," (Tile.Construction.Passes.Tdm.North.stateName j p) fields
    unfold Tile.Construction.Passes.Tdm.North.localLab Tile.Construction.Passes.Tdm.North.baseLab
        Tile.Construction.Passes.Tdm.North.rawLab
    apply modeSpell_stem
    rw [String.intercalate_cons_cons, hr]
    unfold Tile.Construction.Passes.Tdm.North.stateName passName
    cases p <;> (simp only [← String.append_assoc]; (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append)))
  · exact baseLab_stem _ _ _ hf

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (hf : CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ hf

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    CentreStem (Tile.Construction.Passes.Tdm.North.lo j μ p k) :=
        localLab_stem _ _ _ _ _ (Or.inl rfl)

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    CentreStem (Tile.Construction.Passes.Tdm.North.sa j μ p b) :=
        localLab_stem _ _ _ _ _ (Or.inr (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide)))

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : CentreStem (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n
        o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    CentreStem (guidePortSpell j p g) := by
  cases g <;> (((repeat (first | unfold guidePortSpell | (fail "r5fl_unfold: nothing to unfold")))) <;> (try dsimp only)) <;> (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem shearSpelling_stem (c : String) (k : Nat) :
    CentreStem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · cases μ <;> cases p <;> exact CentreStem.lit (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : CentreStem g₁)
    (h₂ : CentreStem g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : CentreStem g₁) (h₂ : CentreStem g₂) (h₃ : CentreStem g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : CentreStem g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, CentreStem (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n)) (hg : CentreStem g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α)
    (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α)
    (f : α → List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
   
        | exact localLab_stem _ _ _ _ _ (by first
        | exact Or.inl rfl
        | exact Or.inr (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide)))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))
    · dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    )
  · split <;> (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    )

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
    apply modeSpell_stem
    (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append))

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> (first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
            String.intercalate_cons_cons,
            String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       (repeat (first
           | exact CentreStem.lit (by
               exact CentreSep.of_clashes (by decide) (by decide)
                 (by intro par; cases par <;> decide))
           | apply CentreStem.append))))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> (first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
            String.intercalate_cons_cons,
            String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       (repeat (first
           | exact CentreStem.lit (by
               exact CentreSep.of_clashes (by decide) (by decide)
                 (by intro par; cases par <;> decide))
           | apply CentreStem.append))))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> (first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
            String.intercalate_cons_cons,
            String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       (repeat (first
           | exact CentreStem.lit (by
               exact CentreSep.of_clashes (by decide) (by decide)
                 (by intro par; cases par <;> decide))
           | apply CentreStem.append))))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
/-- **TDM component stems.** Every nonblank face label of every generator of
the TDM component family (sheared stations and their bridges, guide, fork,
sheared keyed return route) begins with a separating literal stem.  Proof:
case on the four subfamilies of `component_stock` and on each tile
constructor; every label constructor begins with a `c43-r1-north[…`,
`c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…`
literal. -/
theorem tdm_stem :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => CentreStem ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

open Tile.Construction.Family.F0TaggedCore

theorem render_stem {g : FGlue} (h : CentreStem g.1) :
    CentreStem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

/-- A label with a separating head is inert. -/
theorem CentreStem.inert {ℓ : String} (h : CentreStem ℓ) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  have hp : p.toList <+: (p ++ rest).toList := ⟨rest.toList, String.toList_append.symm⟩
  simp only [Tile.Construction.Prefix.Q6ECodebook.incomparable, Bool.and_eq_true, Bool.not_eq_true']
      at h1
  refine ⟨fun hb => ?_, fun i hl => ?_⟩
  · rw [Tile.Construction.Labels.WorldAtActCensusFrameZero.bfLit_eq] at hb
    rcases List.prefix_or_prefix_of_prefix hb hp with h' | h'
    · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
      cases h1.1
    · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
      cases h1.2
  · have hc := Tile.Construction.Labels.WorldAtActCensusFrameZero.launch_chars i _ hl
    exact h2 _ hc hp

/-- **DELAY is inert** (every frame). -/
theorem delay_inert (j : Fin 4) (k : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index)
    (d : Direction 3)
    (a : Tile.Construction.Passes.Delay.Core.Label) (ha :
        Tile.Construction.Passes.Delay.Inventory.delayFamily.gen k d = some a) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert
        (render ((FrameAction.standard String).rotLabel j
      (Tile.Construction.Family.F0DelayTagged.taggedSpell a))) :=
  (render_stem (g := (FrameAction.standard String).rotLabel j
      (Tile.Construction.Family.F0DelayTagged.taggedSpell a)) (FLCTrv.delay_stem k _ a ha)).inert

/-- **TDM is inert** (every frame). -/
theorem tdm_inert (j : Fin 4) (k : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.Index)
    (d : Direction 3)
    (s : String) (hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen k d = some s) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert
        (render ((FrameAction.standard String).rotLabel j
      (FrameAction.tag0 String s))) :=
  (render_stem (FLCTdm.tdm_stem k _ s hs)).inert

end FLaunchStructuralProof

end Tile.Construction.Family.FLaunchFree



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = Tile.Construction.Frames.Frozen.tile j t :=
  Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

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

-- source: Tile.Construction.Orientation.SelectHeader
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeader

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

/-- No face of an actual CBP source is a DELAY boundary query. -/
theorem cbp_query_ne (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) (e : Direction 3)
    (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (frame : Fin 4) :
    tile e ≠ some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q
        frame) := by
  intro hface
  have hm : tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q frame)) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, hface⟩
  rw [(Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign (.cbp k) trivial).1 q frame e]
      at hm
  exact Finset.notMem_empty _ hm

theorem cbp_gate_ne (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) (e : Direction 3)
    (mode : Tile.Construction.Passes.Delay.Control.Mode) (parity : Parity) (frame : Fin 4) :
    tile e ≠ some (Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Family.F0DelayTagged.gateBase mode parity, frame)) := by
  intro hface
  have hm : tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).fibre e
      (some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase mode parity, frame))) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, hface⟩
  rw [(Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign (.cbp k) trivial).2
    mode parity frame e] at hm
  exact Finset.notMem_empty _ hm

end Tile.Construction.Orientation.SelectHeader



end

-- source: Tile.Construction.Passes.Cbp.FupFace
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FupFace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.FNs (HU)

open Tile.Construction.Seed.RootedNative (Pre cbp_fill_pre replace_hit replace_keep)

/-- The template branch of `Tile.Construction.Seed.RootedNative.cbp_native_class`: a code with an
existing template spells in the `c43-r1-BF0:` namespace. -/
theorem template_pre (odd : Bool) (l : Label)
    (hlt : l.1 < (if odd then oddTemplates else evenTemplates).size) (x : String)
    (h : nativeSpell? odd l = some x) : Pre "c43-r1-BF0:" x := by
  have htpl : (if odd then oddTemplates else evenTemplates)[l.1]? =
      some ((if odd then oddTemplates else evenTemplates)[l.1]'hlt) :=
    Array.getElem?_eq_getElem hlt
  generalize (if odd then oddTemplates else evenTemplates)[l.1]'hlt = t at htpl
  obtain ⟨arity, keyMode, template⟩ := t
  have ht := Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced.1 odd l.1
      (arity, keyMode, template) htpl
  simp only [nativeSpell?, htpl] at h
  generalize (if keyMode then keyNames else stationNames) = names at h
  split at h
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst x
    exact ht
  · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at hx
    subst x
    exact cbp_fill_pre template arg "{0}" (Or.inl rfl) ht
  · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
    simp only [Option.pure_def, Option.some.injEq] at hy
    subst x
    exact cbp_fill_pre _ arg' "{1}" (Or.inr rfl) (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
  · contradiction

theorem sideSpell_bf (d : Fin 4) (t : String) :
    ∃ r, sideSpell d ("c43-r1-BF0:" ++ t) = "c43-r1-B" ++ r := by
  unfold sideSpell
  have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
    simp only [← String.append_assoc]; rfl
  rw [h0]
  obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
      "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
    simp only [← String.append_assoc]; rfl
  rw [h1']
  exact replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
    ("FUP" ++ toString d.val) (by decide) (by decide)

theorem sideSpell_invalid (d : Fin 4) (n : Nat) :
    ∃ r, sideSpell d ("~CBP-invalid:" ++ toString n) = "~CBP-invalid:" ++ r := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  exact replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val) (by decide) (by decide)

/-- A quarter turn about the `z` axis fixes `+z`. -/
theorem symm_zp : ∀ (j : Fin 4) (e : Direction 3),
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e = zp → e = zp := by
  decide

end Tile.Construction.Passes.Cbp.FupFace



end

-- source: Tile.Construction.Orientation.SelectFibre
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectFibre

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.SelectHeader

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- All faces of actual CBP members exclude new DELAY aliases. Membership in
U0 already suffices for the old-string length bound; no U5 premise is added. -/
theorem new_fibre_empty_of_cbp_owned (k : Fin 4) (witness : PhysicalTile 3 String)
    (hown : witness ∈ (Tile.Construction.Family.Select.physicalFamily k).stock)
    (face : Direction 3) (label : String) (hface : witness face = some label)
    (e : Direction 3) : newFibre e (some label) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro tile htile
  obtain ⟨hN, hnew⟩ := (mem_newFibre _ _ tile).mp htile
  obtain ⟨a, frame, i, rfl⟩ := (mem_N_iff tile).mp hN
  rcases newTile_boundary_or_fresh a frame i e label hnew with
    ⟨_, _, hreset⟩ | ⟨n, hfresh⟩ | ⟨d, boundary, hfinal, _, hboundary⟩
  · rw [hreset, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hface
    exact cbp_query_ne k witness hown face
      (.reset a.1 a.2.1 (.live (key a))) frame hface
  · have hold : witness ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      apply Finset.mem_union_left
      exact Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.cbp k, hown⟩
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face
      (fields a n) frame witness hold face label hface hfresh.symm
  · obtain ⟨phase, bit, first, final, hkey⟩ := key_deposit a
    rw [hkey] at hfinal
    cases final with
    | false =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
      have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
      dsimp only [Prod.snd] at hlabel
      rw [hboundary, ← hlabel, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
          at hface
      exact cbp_query_ne k witness hown face
        (.tail a.1 a.2.1 (.deposit phase bit first false)) frame hface
    | true =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
      have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
      dsimp only [Prod.snd] at hlabel
      rw [hboundary, ← hlabel, Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
          at hface
      exact cbp_gate_ne k witness hown face a.1
        (uniformLaunch a.2.1 phase) ((1 : Fin 4) + frame) hface

end Tile.Construction.Orientation.SelectFibre



end

-- source: Tile.Construction.Passes.Out.BtermLiftRegistration
section

set_option autoImplicit false

open Tile.Checker.FiniteSingletonTrace in
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

attribute [local irreducible] Tile.Construction.Passes.Lift.Lift1J.stockG

namespace Tile.Construction.Passes.Out.BtermLiftOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Delay.DepositRepairStock

theorem launch_head (side : Fin 4) (odd : Bool) :
    HeadIn BtermHeads (launchLabel side odd) := by
  change HeadIn BtermHeads
    (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm ++
      Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side))
  apply HeadIn.append
  apply HeadIn.of_stemIn
  apply StemIn.lit
  fin_cases side <;> cases odd <;> decide

namespace BtermZ10B

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end BtermZ10B

theorem head50_launch (side : Fin 4) (odd : Bool) :
    Tile.Construction.Orientation.SelectKeyedFibre.renderKeyed
        side ⟨odd, .bterm, .head 50⟩ zp =
      some (launchLabel side odd) := by
  fin_cases side <;> rfl

theorem seamFork_zm (j : Fin 4) (p : Bool) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p zm = none := by
  fin_cases j <;> rfl

theorem star_mem_U0 (side : Fin 4) (odd : Bool)
    (t : PhysicalTile 3 String)
    (ht : t ∈ starInventory.stock)
    (hface : t zm = some (launchLabel side odd)) :
    t ∈ r5Inventory.stock := by
  let witness := Tile.Construction.Orientation.SelectKeyedFibre.renderKeyed
    side ⟨odd, .bterm, .head 50⟩
  have hown : witness ∈ (Tile.Construction.Family.Select.physicalFamily side).stock :=
    Tile.Construction.Orientation.SelectKeyedFibre.keyed_owning side _
  have hn := Tile.Construction.Orientation.SelectFibre.new_fibre_empty_of_cbp_owned
    side witness hown zp (launchLabel side odd)
      (head50_launch side odd) zm
  have hf : t ∈ starInventory.fibre zm (some (launchLabel side odd)) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨ht, hface⟩
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre, hn, Finset.union_empty] at hf
  have hu5 : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
    (Tile.Construction.Family.Inventory.mem_fibre.mp (Finset.mem_sdiff.mp hf).1).1
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff t).mp hu5 with
    ⟨hu0, _⟩ | ⟨j, p, _, rfl⟩
  · exact hu0
  · rw [seamFork_zm] at hface
    contradiction

theorem star_launch_owner (side : Fin 4) (odd : Bool)
    (t : PhysicalTile 3 String)
    (ht : t ∈ starInventory.stock)
    (hface : t zm = some (launchLabel side odd)) :
    ∃ fam : Fam,
      ((∃ j, fam = .f j) ∨ (∃ s, fam = .cbp s)) ∧
      t ∈ (r5Inventory.family fam).stock := by
  obtain ⟨fam, hfam⟩ := Tile.Construction.Family.Inventory.mem_stock.mp
    (star_mem_U0 side odd t ht hface)
  have ho : Owner fam := by
    by_contra hn
    exact foreign_free fam hn t hfam zm _ hface (launch_head side odd)
  refine ⟨fam, ?_, hfam⟩
  cases fam <;> simp only [Owner] at ho
  all_goals first
    | contradiction
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr ⟨_, rfl⟩

end Tile.Construction.Passes.Out.BtermLiftOwnership

namespace Tile.Construction.Passes.Out.BtermLiftContact

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (GLab LL Ent ents tag tag' relabel spellG spellC recvTile readerTileL)

open Tile.Construction.Passes.Lift.Lft1Control (initial)

open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile)

open Tile.Construction.Passes.Lift.LftCopyGrammar (unpaint StationFace RecvCopy RouteFace)

theorem initialLabel_launch (side : Fin 4) (odd : Bool) :
    initialLabel (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm := by
  cases odd <;> rfl

end Tile.Construction.Passes.Out.BtermLiftContact

namespace Tile.Construction.Passes.Out.BtermLiftCbp

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

theorem station_not_bare_north
    (side : Fin 4) (i : (Tile.Construction.Passes.Cbp.Elbow.cbp side).Index)
    (e : Direction 3) (l : Bool × Label)
    (h : (Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e = some l)
    (frame : Fin 4) :
    ¬ HeadIn HNorth
      (Tile.Construction.Frames.Frozen.label frame (Tile.Construction.Family.SelectSpelling.spell
          side l)) := by
  have hlt := Tile.Construction.Passes.Cbp.FupFace.station_class_lt side i e l h
  unfold Tile.Construction.Family.SelectSpelling.spell Tile.Construction.Frames.Frozen.label
  cases hs : nativeSpell? l.1 l.2 with
  | none =>
    obtain ⟨rest, hr⟩ := Tile.Construction.Passes.Cbp.FupFace.sideSpell_invalid side l.2.1
    simp only [Option.getD_none]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)
  | some x =>
    obtain ⟨tail, rfl⟩ := Tile.Construction.Passes.Cbp.FupFace.template_pre l.1 l.2 hlt x hs
    obtain ⟨rest, hr⟩ := Tile.Construction.Passes.Cbp.FupFace.sideSpell_bf side tail
    simp only [Option.getD_some]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)

theorem route_bare_north_face
    (side : Fin 4) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SelectKeyedRoute.baseAllows side e s)
    (frame : Fin 4)
    (hn : HeadIn HNorth (Tile.Construction.Frames.Frozen.label frame s)) :
    e = zp := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨parity, key, port, hport, hspell⟩ := h
  by_cases hp : port = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst port
    exact hport
  · have hs : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++
          Tile.Construction.Family.SelectKeyedRoute.stem parity port ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key) := by
      rw [← hspell]
      cases port with
      | launch => exact absurd rfl hp
      | _ =>
        unfold Tile.Construction.Family.SelectKeyedRoute.spell
        simp [String.append_assoc, htoString]
    rw [hs, Tile.Construction.Frames.Frozen.label, String.append_assoc] at hn
    exact False.elim (not_headIn_of_sep (by decide) hn)

theorem cbp_bare_north_face
    (side : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.Select.physicalFamily side).stock)
    (e : Direction 3) (label : String)
    (hface : t e = some label)
    (hn : HeadIn HNorth label) :
    e = zp := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨native, hnative, rfl⟩ :=
    Tile.Construction.Labels.LabelOwnershipCBP.frame_sound side i e label hface
  rcases hnative with ⟨i', l, hl, rfl⟩ | hroute
  · exact False.elim (station_not_bare_north side i' _ l hl _ hn)
  · have he := route_bare_north_face side _ native hroute _ hn
    exact Tile.Construction.Passes.Cbp.FupFace.symm_zp _ e he

theorem bterm_launch_bare_north (side : Fin 4) (odd : Bool) :
    HeadIn HNorth
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm)) := by
  have hn : HeadIn HNorth
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm) := by
    fin_cases side <;> cases odd <;> decide
  exact hn.append (Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side))

theorem cbp_no_bterm_receiver
    (cbpSide side : Fin 4) (odd : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.Select.physicalFamily cbpSide).stock) :
    t zm ≠ some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm)) := by
  intro hface
  have he := cbp_bare_north_face cbpSide t ht zm _
    hface (bterm_launch_bare_north side odd)
  exact (by decide : (zm : Direction 3) ≠ zp) he

theorem installed_cbp_no_bterm_receiver
    (cbpSide side : Fin 4) (odd : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp cbpSide)).stock) :
    t zm ≠ some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm)) := by
  change t ∈ (Tile.Construction.Family.Select.physicalFamily cbpSide).stock at ht
  exact cbp_no_bterm_receiver cbpSide side odd t ht

end Tile.Construction.Passes.Out.BtermLiftCbp

namespace Tile.Construction.Passes.Out.BtermLiftF

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.F0TaggedCore (FGlue render)

open Tile.Construction.Passes.Out.BtermLiftContact (initialLabel initialLU initialLabel_launch)

open Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof

theorem bterm_launch_not_inert (side : Fin 4) (odd : Bool) :
    ¬ Tile.Construction.Labels.WorldAtActCensus.LabelInert
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm)) := by
  intro h
  apply h.2 side
  unfold Tile.Construction.Select.StoreSpelling.launchSet
  apply List.mem_flatMap.mpr
  refine ⟨odd, by cases odd <;> simp, ?_⟩
  exact List.mem_map.mpr ⟨Tile.Construction.Family.SelectKeyedRoute.Key.bterm, by simp, rfl⟩

theorem encoded_face {α : Type}
    (u : PhysicalTile 3 α) (encode : α → FGlue)
    (frame : Fin 4) (e : Direction 3) (label : String)
    (face : GlueLift.liftTile render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile encode u)) e = some label) :
    ∃ a, u (((Tile.Construction.Family.FrameAction.standard String).rotDir frame).symm e) = some a ∧
      render ((Tile.Construction.Family.FrameAction.standard String).rotLabel frame (encode a)) =
          label := by
  change (((u (((Tile.Construction.Family.FrameAction.standard String).rotDir frame).symm e)).map
    encode).map ((Tile.Construction.Family.FrameAction.standard String).rotLabel frame)).map
        render =
      some label at face
  obtain ⟨v, hv, hlabel⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hv0
  exact ⟨a, ha, hlabel⟩

theorem f_bterm_receiver
    (side : Fin 4) (odd : Bool) (frame : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.f frame)).stock)
    (hf : t zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm))) :
    t = Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (initialLU (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))) := by
  change t ∈ (Tile.Construction.Family.F0.baseFamily frame).stock at ht
  obtain ⟨u, hu, rfl⟩ :=
    (Tile.Construction.Family.F0.mem_stock_baseFamily_iff frame t).mp ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  rcases i with (((i | i) | i) | i) | i
  · exfalso
    obtain ⟨a, ha, hlabel⟩ := encoded_face
      (Tile.Construction.Travel.TrvFamily.trvFamily.gen i)
          (Tile.Construction.Family.FrameAction.tag0 String)
      frame zm _ hf
    have h := trv_inert frame i _ a ha
    rw [hlabel] at h
    exact bterm_launch_not_inert side odd h
  · exfalso
    obtain ⟨a, ha, hlabel⟩ := encoded_face
      (Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i)
          Tile.Construction.Family.F0DelayTagged.taggedSpell
      frame zm _ hf
    have h := delay_inert frame i _ a ha
    rw [hlabel] at h
    exact bterm_launch_not_inert side odd h
  · change GlueLift.liftTile render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
          (Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i))) = _
    change (GlueLift.liftTile render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
          (Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i)))) zm = _ at hf
    rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile] at hf ⊢
    rw [← initialLabel_launch side odd] at hf
    exact (Tile.Construction.Passes.Out.BtermLiftContact.framed_lft_initial_receiver
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) frame
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))
      (Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i)
      (Tile.Construction.Family.Family.gen_mem_stock
          Tile.Construction.Passes.Lift.CopyFamily.lftFamily i) hf).2
  · exfalso
    obtain ⟨a, ha, hlabel⟩ := encoded_face
      (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i)
          (Tile.Construction.Family.FrameAction.tag0 String)
      frame zm _ hf
    have h := tdm_inert frame i _ a ha
    rw [hlabel] at h
    exact bterm_launch_not_inert side odd h
  · exfalso
    obtain ⟨a, ha, hlabel⟩ := encoded_face
      (Tile.Construction.Family.F0Tdn.componentFamily.gen i)
          (Tile.Construction.Family.FrameAction.tag0 String)
      frame zm _ hf
    have h := tdn_inert frame i _ a ha
    rw [hlabel] at h
    exact bterm_launch_not_inert side odd h

end Tile.Construction.Passes.Out.BtermLiftF

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece WordVersion OutExit NativeFrame EntryRef plainTile Engine)

open Tile.Construction.Family.SelectKeyedRoute (sourceFaces spell)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Out.BtermLiftRegistration

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece WordVersion OutExit plainTile)

theorem star_bterm_receiver_proof (side : Fin 4) (odd : Bool)
    (tile : PhysicalTile 3 String)
    (stock : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : tile zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm))) :
    tile = plainTile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Passes.Lift.Lft1Reader.readerTile
        (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))
        Tile.Construction.Passes.Lift.Lft1Control.initial false .lu) := by
  obtain ⟨fam, owner, member⟩ :=
    Tile.Construction.Passes.Out.BtermLiftOwnership.star_launch_owner side odd tile stock face
  rcases owner with ⟨frame, rfl⟩ | ⟨cbpSide, rfl⟩
  · rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    exact Tile.Construction.Passes.Out.BtermLiftF.f_bterm_receiver side odd frame tile member face
  · exact False.elim
      (Tile.Construction.Passes.Out.BtermLiftCbp.installed_cbp_no_bterm_receiver
        cbpSide side odd tile member face)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Out.BtermLiftRegistration



end

section
set_option linter.constructorNameAsVariable false in
open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Out
  Tile.Construction.Passes.Out.BtermLiftRegistration Tile.ATAM Tile.Geometry
  Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory
  Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads
  Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB
  Tile.Construction.Family.OwnedFamRet Tile.Construction.Passes.Delay.DepositRepairStock
  Tile.Construction.Prefix.DropSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
  Tile.Checker.TreeStock Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
  Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore
  Tile.Construction.Family.SelectSpelling Tile.ATAM Tile.Geometry
  Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.ATAM Tile.Geometry
  Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Tower.History Tile.ATAM
  Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
  Tile.Construction.Tower.History in
open Tile.Checker.TreeStock (xm xp ym yp zm zp) in
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems) in
open Tile.Construction.Passes.Lift.Lift1J (GLab LL Ent ents tag tag' relabel spellG spellC recvTile readerTileL) in
open Tile.Construction.Passes.Lift.Lft1Control (initial) in
open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (unpaint StationFace RecvCopy RouteFace) in
open Tile.Construction.Select.Select (Label) in
open Tile.Construction.Family.F0TaggedCore (FGlue render) in
open Tile.Construction.Passes.Out.BtermLiftContact (initialLabel initialLU) in
open Tile.Checker.TreeStock (pos zm zp) in
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece WordVersion OutExit NativeFrame EntryRef plainTile Engine) in
open Tile.Construction.Family.SelectKeyedRoute (sourceFaces spell) in
open Tile.Checker.TreeStock (zm) in
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece WordVersion OutExit plainTile) in
theorem solution :
    ∀ (side : Fin 4) (odd : Bool)
    (tile : PhysicalTile 3 String)
    (stock : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : tile zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm))),
    tile = plainTile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Passes.Lift.Lft1Reader.readerTile
        (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))
        Tile.Construction.Passes.Lift.Lft1Control.initial false .lu) :=
  @Tile.Construction.Passes.Out.BtermLiftRegistration.star_bterm_receiver_proof
end
