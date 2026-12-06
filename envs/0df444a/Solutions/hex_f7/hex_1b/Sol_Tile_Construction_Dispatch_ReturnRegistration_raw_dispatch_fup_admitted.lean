-- Prove2me | solution 1 for Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_fup_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T23:40:54.009001+00:00
-- url     : https://prove2.me/submissions/527edf48-5886-4a46-91fa-86eef8c2875e

import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Definitions.hex_90.hex_7e.Def_Tile_Construction_Transport_TrunkTraces_part2
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
import Theorems.hex_5a.hex_a4.Thm_Tile_Construction_Passes_Fup_G4Codec_enc0_spec
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Definitions.hex_84.hex_fe.Def_Tile_Construction_Passes_Fup_Contact
import Definitions.hex_aa.hex_e6.Def_Tile_Construction_Passes_Fup_TypedRows
import Theorems.hex_02.hex_e0.Thm_Tile_Construction_Passes_Fup_G4SpellInj_spellFam_injective
import Theorems.hex_30.hex_87.Thm_Tile_Construction_Passes_Fup_Tables_stationTable_head
import Theorems.hex_ef.hex_1a.Thm_Tile_Construction_Passes_Fup_CheckRun_fupCheck_true
import Theorems.hex_c5.hex_82.Thm_Tile_Construction_Family_FNs_fupNs_owner
import Theorems.hex_a3.hex_26.Thm_Tile_Construction_Passes_Cbp_FupFace_station_class_lt
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Zero
import Init.GetElem
import Init.Data.Nat.Lemmas
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Init.Control.Id
import Init.Data.Int.DivMod.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Init.Classical
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Ext
import Init.SizeOf
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Fin.Basic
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
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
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
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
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
import Mathlib.Tactic.NormNum.Result
import Init.Data.BitVec.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Range
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Vector.Basic
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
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
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Tactic.IntervalCases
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
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Data.Nat.Nth
import Batteries.Tactic.OpenPrivate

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

-- source: Tile.Checker.RowBuckets
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

theorem codeBucketFrom_nil (c k : Nat) : codeBucketFrom c k [] = [] := rfl

theorem codeBucketFrom_cons (c k a : Nat) (as : List Nat) :
    codeBucketFrom c k (a :: as) =
      if a = c then k :: codeBucketFrom c (k + 1) as else codeBucketFrom c (k + 1) as := rfl

/-- Membership in a bucket: position `i` holds `c`. -/
theorem mem_codeBucketFrom (c : Nat) : ∀ (l : List Nat) (k i : Nat),
    i ∈ codeBucketFrom c k l ↔ k ≤ i ∧ l[i - k]? = some c
  | [], k, i => by
    rw [codeBucketFrom_nil]
    constructor
    · intro h
      simp at h
    · rintro ⟨_, h⟩
      simp at h
  | a :: as, k, i => by
    have ih := mem_codeBucketFrom c as (k + 1) i
    have key : (k ≤ i ∧ (a :: as)[i - k]? = some c) ↔
        ((i = k ∧ a = c) ∨ (k + 1 ≤ i ∧ as[i - (k + 1)]? = some c)) := by
      constructor
      · rintro ⟨hki, h⟩
        rcases Nat.lt_or_ge k i with hlt | hge
        · right
          refine ⟨hlt, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ] at h
          exact h
        · left
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero] at h
          exact ⟨by omega, Option.some.inj h⟩
      · rintro (⟨hik, hac⟩ | ⟨hlt, h⟩)
        · refine ⟨by omega, ?_⟩
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero, hac]
        · refine ⟨by omega, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact h
    rw [key, codeBucketFrom_cons]
    by_cases hac : a = c
    · rw [if_pos hac, List.mem_cons, ih]
      constructor
      · rintro (hik | h)
        · exact Or.inl ⟨hik, hac⟩
        · exact Or.inr h
      · rintro (⟨hik, _⟩ | h)
        · exact Or.inl hik
        · exact Or.inr h
    · rw [if_neg hac, ih]
      constructor
      · intro h
        exact Or.inr h
      · rintro (⟨_, h⟩ | h)
        · exact absurd h hac
        · exact h

theorem indexBucket_bucketsOf (codes : Array Nat) {n c : Nat} (hc : c < n) :
    indexBucket (bucketsOf codes n) c = (codeBucketFrom c 0 codes.toList).toArray := by
  unfold indexBucket bucketsOf
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hc]
  rfl

theorem indexBucket_bucketsOf_of_le (codes : Array Nat) {n c : Nat} (hc : n ≤ c) :
    indexBucket (bucketsOf codes n) c = #[] := by
  unfold indexBucket bucketsOf
  have hlen : ((List.range n).map fun c => (codeBucketFrom c 0 codes.toList).toArray).length ≤
      c := by
    rw [List.length_map, List.length_range]
    exact hc
  rw [List.getElem?_toArray, List.getElem?_eq_none hlen]
  rfl

/-- **Membership in a computed bucket.** -/
theorem mem_bucketsOf (codes : Array Nat) (n c i : Nat) :
    i ∈ indexBucket (bucketsOf codes n) c ↔ c < n ∧ codes[i]? = some c := by
  rcases Nat.lt_or_ge c n with hc | hc
  · have hm : i ∈ (codeBucketFrom c 0 codes.toList).toArray ↔
        i ∈ codeBucketFrom c 0 codes.toList := by simp
    rw [indexBucket_bucketsOf codes hc, hm, mem_codeBucketFrom, Nat.sub_zero,
      Array.getElem?_toList]
    constructor
    · intro h
      exact ⟨hc, h.2⟩
    · intro h
      exact ⟨Nat.zero_le i, h.2⟩
  · rw [indexBucket_bucketsOf_of_le codes hc]
    constructor
    · intro h
      simp at h
    · rintro ⟨h, _⟩
      omega

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A bucket lists its positions in increasing order. -/
theorem codeBucketFrom_sorted (c : Nat) : ∀ (l : List Nat) (k : Nat),
    (codeBucketFrom c k l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: as, k => by
      rw [codeBucketFrom_cons]
      have ih := codeBucketFrom_sorted c as (k + 1)
      split
      · exact List.Pairwise.cons
          (fun j hj => by have := ((mem_codeBucketFrom c as (k + 1) j).mp hj).1; omega) ih
      · exact ih

/-- **Every bucket is strictly increasing.** -/
theorem indexBucket_bucketsOf_sorted (codes : Array Nat) (n c : Nat) :
    (indexBucket (bucketsOf codes n) c).toList.Pairwise (· < ·) := by
  by_cases hc : c < n
  · rw [indexBucket_bucketsOf codes hc]
    exact codeBucketFrom_sorted c codes.toList 0
  · rw [indexBucket_bucketsOf_of_le codes (by omega)]
    exact List.Pairwise.nil

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

variable (s)

variable {s}

variable (s)

variable {s}

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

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

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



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

-- source: Tile.Construction.Select.ReachTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReachTable

open Tile.Construction.Select.Select

theorem getD_drop_two (os : List (List (Bool × ℕ))) (m : ℕ) :
    (os.drop 2).getD m [] = os.getD (m + 2) [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  omega

end Tile.Construction.Select.ReachTable



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Fup.IdentityTiles
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityTiles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lft1Control (step written)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag' relabel stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles)

theorem rtL_eq (p : Parity) : rtL p = routeLab p := by
  funext l
  change (if l = .resetStart then Sum.inl (tag' p idS false (step idS false) .reset)
      else Sum.inr (tagR p .D l)) =
    (if l = .resetStart then Sum.inl (tag' p idS false idS .reset) else Sum.inr (tagR p .D l))
  rw [step_idS]

theorem routeTiles_eq (p : Parity) : routeTiles p = idRouteTiles p := by
  unfold routeTiles idRouteTiles
  rw [rtL_eq]

end Tile.Construction.Passes.Fup.IdentityTiles



end

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP)

theorem rank1_unrank1 (r h : ℕ) : rank1 (unrank1 r h) h = r := by
  unfold rank1 unrank1
  split_ifs <;> omega

theorem rank2_unrank2 (r h1 h2 : ℕ) : rank2 (unrank2 r h1 h2) h1 h2 = r := by
  unfold rank2 unrank2 rank1 unrank1
  split_ifs <;> omega

theorem bit_decide (m : ℕ) (hm : m < 2) : bit (decide (m = 1)) = m := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> decide

theorem preBridge_eq (p : Parity) (b : Bool) :
    preBridge p b = nStore p + northTop b + nTerm p + (returnCount p b - 2) := rfl

theorem sizeP_eq (p : Parity) : sizeP p = routeOff p + 224 := by
  cases p <;> decide

/-- The sixteen blocks of `routeOf`. -/
theorem route_cases (r : ℕ) :
    r < 12 ∨ (12 ≤ r ∧ r < 41) ∨ (41 ≤ r ∧ r < 85) ∨ (85 ≤ r ∧ r < 129) ∨ (129 ≤ r ∧ r < 178) ∨
      (178 ≤ r ∧ r < 186) ∨ (186 ≤ r ∧ r < 194) ∨ (194 ≤ r ∧ r < 202) ∨ (202 ≤ r ∧ r < 210) ∨
      (210 ≤ r ∧ r < 218) ∨ r = 218 ∨ r = 219 ∨ r = 220 ∨ r = 221 ∨ r = 222 ∨ 223 ≤ r := by
  by_cases h0 : r < 12
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h1 : r < 41
  · exact Or.inl ⟨by omega, h1⟩
  refine Or.inr ?_
  by_cases h2 : r < 85
  · exact Or.inl ⟨by omega, h2⟩
  refine Or.inr ?_
  by_cases h3 : r < 129
  · exact Or.inl ⟨by omega, h3⟩
  refine Or.inr ?_
  by_cases h4 : r < 178
  · exact Or.inl ⟨by omega, h4⟩
  refine Or.inr ?_
  by_cases h5 : r < 186
  · exact Or.inl ⟨by omega, h5⟩
  refine Or.inr ?_
  by_cases h6 : r < 194
  · exact Or.inl ⟨by omega, h6⟩
  refine Or.inr ?_
  by_cases h7 : r < 202
  · exact Or.inl ⟨by omega, h7⟩
  refine Or.inr ?_
  by_cases h8 : r < 210
  · exact Or.inl ⟨by omega, h8⟩
  refine Or.inr ?_
  by_cases h9 : r < 218
  · exact Or.inl ⟨by omega, h9⟩
  refine Or.inr ?_
  by_cases h10 : r = 218
  · exact Or.inl h10
  refine Or.inr ?_
  by_cases h11 : r = 219
  · exact Or.inl h11
  refine Or.inr ?_
  by_cases h12 : r = 220
  · exact Or.inl h12
  refine Or.inr ?_
  by_cases h13 : r = 221
  · exact Or.inl h13
  refine Or.inr ?_
  by_cases h14 : r = 222
  · exact Or.inl h14
  refine Or.inr ?_
  omega

theorem routeOf_tail (r : ℕ) (h : r < 12) : routeOf r = .tailEdge r := by
  rw [routeOf, if_pos h]

theorem routeOf_west (r : ℕ) (h1 : 12 ≤ r) (h2 : r < 41) : routeOf r = .westEdge (r - 12) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_pos h2]

theorem routeOf_lowerT (r : ℕ) (h1 : 41 ≤ r) (h2 : r < 85) : routeOf r = .lowerEdge true
  (unrank2 (r - 41) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_pos h2]

theorem routeOf_lowerF (r : ℕ) (h1 : 85 ≤ r) (h2 : r < 129) : routeOf r = .lowerEdge false
  (unrank2 (r - 85) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_pos h2]

theorem routeOf_head (r : ℕ) (h1 : 129 ≤ r) (h2 : r < 178) : routeOf r = .headEdge (unrank1 (r -
  129) 11) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_pos h2]

theorem routeOf_shLT10 (r : ℕ) (h1 : 178 ≤ r) (h2 : r < 186) : routeOf r = .shear (.lowerEdge
  true 10) (r - 178) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_pos h2]

theorem routeOf_shLT35 (r : ℕ) (h1 : 186 ≤ r) (h2 : r < 194) : routeOf r = .shear (.lowerEdge
  true 35) (r - 186) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega), if_pos h2]

theorem routeOf_shLF10 (r : ℕ) (h1 : 194 ≤ r) (h2 : r < 202) : routeOf r = .shear (.lowerEdge
  false 10) (r - 194) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_pos h2]

theorem routeOf_shLF35 (r : ℕ) (h1 : 202 ≤ r) (h2 : r < 210) : routeOf r = .shear (.lowerEdge
  false 35) (r - 202) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_pos h2]

theorem routeOf_shH (r : ℕ) (h1 : 210 ≤ r) (h2 : r < 218) : routeOf r = .shear (.headEdge 11) (r
  - 210) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega), if_pos h2]

theorem routeOf_218 (r : ℕ) (h : r = 218) : routeOf r = .lowerStart true := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_pos h]

theorem routeOf_219 (r : ℕ) (h : r = 219) : routeOf r = .lowerStart false := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_pos h]

theorem routeOf_220 (r : ℕ) (h : r = 220) : routeOf r = .tailFork := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega), if_pos h]

theorem routeOf_221 (r : ℕ) (h : r = 221) : routeOf r = .upperStart := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_pos h]

theorem routeOf_222 (r : ℕ) (h : r = 222) : routeOf r = .westArrive := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_pos h]

theorem routeOf_westIn (r : ℕ) (h : 223 ≤ r) : routeOf r = .westIn := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_neg (show ¬ r = 222
      by omega)]

theorem fix_idx (p : Parity) : ∀ k, k < 15 → rdrIdx p (fixOf k) = lo0 p + k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | _ + 15, h => absurd h (by omega)

theorem rdr_idx_of (p : Parity) (r : ℕ) (hr : r < rdrSize p) : rdrIdx p (rdrOf p r) = r := by
  have hs : rdrSize p = lo0 p + 15 + 62 := rfl
  unfold rdrOf
  split_ifs with h1 h2
  · cases p
    · rfl
    · change 3 * r / 3 = r
      omega
  · rw [fix_idx p _ h2]
    omega
  · change lo0 p + 15 + (r - lo0 p - 15) % 62 = r
    omega

theorem store_idx_of (p : Parity) (r : ℕ) (hr : r < nStore p) : storeIdx p (storeOf p r) = r := by
  cases p
  · have h : r < 2 := hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide
  · have h : r < 3 := hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide

theorem term_idx_of (p : Parity) (b : Bool) (k : ℕ) (hk : k < nTerm p) :
    prvIdx p b (termOf p k) = nStore p + northTop b + k := by
  cases p
  · have hk' : k < 4 := hk
    change prvIdx .even b (if k < 2 then LL.evenJog (fin2 k) else LL.evenDrop (fin2 (k - 2))) = _
    split_ifs with h
    · change nStore .even + northTop b + k % 2 = _
      omega
    · change nStore .even + northTop b + 2 + (k - 2) % 2 = _
      omega
  · rfl

theorem prv_idx_of (p : Parity) (b : Bool) (r : ℕ) (hr : r < prvSize p b) :
    prvIdx p b (prvOf p b r) = r := by
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  unfold prvOf
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact store_idx_of p r h1
  · change nStore p + rank1 (unrank1 (r - nStore p) (northShear b)) (northShear b) = r
    rw [rank1_unrank1]
    omega
  · rw [term_idx_of p b _ h3]
    omega
  · change nStore p + northTop b + nTerm p + rank2 (unrank2 (r - nStore p - northTop b - nTerm p)
      (returnBridgeHole p b) (returnShearHole p b)) (returnBridgeHole p b) (returnShearHole p b) = r
    rw [rank2_unrank2]
    omega
  · change preBridge p b + 2 * ((r - preBridge p b) / 2 % 2) + bit (decide ((r - preBridge p b)
    % 2 = 1)) = r
    rw [bit_decide ((r - preBridge p b) % 2) (Nat.mod_lt _ (by decide))]
    omega
  · change preBridge p b + 4 + (r - preBridge p b - 4) = r
    omega
  · change preBridge p b + 12 + (r - preBridge p b - 12) = r
    omega

theorem route_idx_of (r : ℕ) (hr : r < 224) : routeIdx (routeOf r) = r := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    rfl
  · rw [routeOf_west r h1 h2]
    change 12 + (r - 12) = r
    omega
  · rw [routeOf_lowerT r h1 h2]
    change 41 + rank2 (unrank2 (r - 41) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_lowerF r h1 h2]
    change 85 + rank2 (unrank2 (r - 85) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_head r h1 h2]
    change 129 + rank1 (unrank1 (r - 129) 11) 11 = r
    rw [rank1_unrank1]
    omega
  · rw [routeOf_shLT10 r h1 h2]
    change 178 + (r - 178) = r
    omega
  · rw [routeOf_shLT35 r h1 h2]
    change 186 + (r - 186) = r
    omega
  · rw [routeOf_shLF10 r h1 h2]
    change 194 + (r - 194) = r
    omega
  · rw [routeOf_shLF35 r h1 h2]
    change 202 + (r - 202) = r
    omega
  · rw [routeOf_shH r h1 h2]
    change 210 + (r - 210) = r
    omega
  · rw [routeOf_218 r h]
    change 218 = r
    omega
  · rw [routeOf_219 r h]
    change 219 = r
    omega
  · rw [routeOf_220 r h]
    change 220 = r
    omega
  · rw [routeOf_221 r h]
    change 221 = r
    omega
  · rw [routeOf_222 r h]
    change 222 = r
    omega
  · rw [routeOf_westIn r h]
    change 223 = r
    omega

theorem enc0_decP (p : Parity) (r : ℕ) (hr : r < sizeP p) : enc0 (decP p r) = baseP p + r := by
  have e1 : prvOff p false = rdrSize p := rfl
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  have hs := sizeP_eq p
  unfold decP
  split_ifs with h1 h2 h3
  · change baseP p + rdrIdx p (rdrOf p r) = baseP p + r
    rw [rdr_idx_of p r h1]
  · change baseP p + (prvOff p false + prvIdx p false (prvOf p false (r - prvOff p false))) =
    baseP p + r
    rw [prv_idx_of p false (r - prvOff p false) (by omega)]
    omega
  · change baseP p + (prvOff p true + prvIdx p true (prvOf p true (r - prvOff p true))) = baseP
      p + r
    rw [prv_idx_of p true (r - prvOff p true) (by omega)]
    omega
  · change baseP p + (routeOff p + routeIdx (routeOf (r - routeOff p))) = baseP p + r
    rw [route_idx_of (r - routeOff p) (by omega)]
    omega

/-- **Every code below `876` encodes back to itself.** -/
theorem enc0_dec0 (n : ℕ) (hn : n < 876) : enc0 (dec0 n) = n := by
  unfold dec0
  split_ifs with h
  · rw [enc0_decP .even n h]
    change 0 + n = n
    omega
  · rw [enc0_decP .odd (n - 433) (by change n - 433 < 443; omega)]
    change 433 + (n - 433) = n
    omega

/-- A non-launch label in pass `j` is `pass j` of it. -/
theorem passLab_of (j : Fin 9) (x : FLab) (hl : isLaunch x = false) : passLab j x = .pass j x := by
  rcases x with g | ⟨p, k, l⟩
  · rfl
  · cases l <;> first | rfl | (cases hl)

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Rows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch passLab_of parityBit enc0_spec)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_map_opt {α β : Type} (f : α → β) (L : List (Option α)) (i : ℕ) :
    (L.map (Option.map f)).getD i none = (L.getD i none).map f := by
  rw [getD_eq', getD_eq', List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some a => rfl

theorem mem_of_getD_some {α : Type} (L : List (Option α)) (i : ℕ) (x : α)
    (h : L.getD i none = some x) :
    some x ∈ L := by
  rw [getD_eq'] at h
  cases hL : L[i]? with
  | none =>
    rw [hL] at h
    simp at h
  | some y =>
    rw [hL, Option.getD_some] at h
    rw [← h]
    exact List.mem_of_getElem? hL

/-- Entry `n i + r` of a `flatMap` of lists of length `n` is entry `r` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ (L : List α) (i r : ℕ), r < n → (L.flatMap f)[n * i + r]? = L[i]?.bind fun a => (f a)[r]?
  | [], _, _, _ => by simp
  | a :: L, 0, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_left (by
          rw [hf, Nat.mul_zero, Nat.zero_add]; exact hr)]
      simp
  | a :: L, i + 1, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.left_distrib]; omega), hf,
        show n * (i + 1) + r - n = n * i + r by rw [Nat.left_distrib]; omega,
        getElem?_flatMap_const n f hf L i r hr]
      simp

theorem finRange9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel

theorem finRange9_get : ∀ (j : ℕ) (hj : j < 9), (List.finRange 9)[j]? = some ⟨j, hj⟩
  | 0, _ => by rw [finRange9]; rfl
  | 1, _ => by rw [finRange9]; rfl
  | 2, _ => by rw [finRange9]; rfl
  | 3, _ => by rw [finRange9]; rfl
  | 4, _ => by rw [finRange9]; rfl
  | 5, _ => by rw [finRange9]; rfl
  | 6, _ => by rw [finRange9]; rfl
  | 7, _ => by rw [finRange9]; rfl
  | 8, _ => by rw [finRange9]; rfl
  | _ + 9, h => absurd h (by omega)

/-- **The fields of an encoded row are its face codes.** -/
theorem tileRowsG_get? (s : ℕ) (h : s < 7886) :
    tileRowsG[s]? = some ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h' : s < stockRowsT.length := by rw [stockRowsT_length]; exact h
  unfold tileRowsG
  rw [List.getElem?_map, List.getElem?_eq_getElem h', ← getD_of_lt stockRowsT [] s h'] <;> rfl

/-- Row `876 j + r` of the FUP rows is template `r` in pass `j`. -/
theorem fupRows_get (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    fupRows[876 * j + r]? = (templates0[r]?).map fun t => t.map (Option.map (passLab ⟨j, hj⟩)) := by
  rw [fupRows_eq, getElem?_flatMap_const 876 passBlock passBlock_length (List.finRange 9) j r hr,
    finRange9_get j hj, Option.bind_some]
  unfold passBlock
  rw [List.getElem?_map]

theorem stockRowsT_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    stockRowsT.getD (876 * j + r) [] = (templates0.getD r []).map
        (Option.map (passLab ⟨j, hj⟩)) := by
  have hlt : 876 * j + r < fupRows.length := by rw [fupRows_length]; omega
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  rw [getD_eq' stockRowsT, getD_eq' templates0, stockRowsT_def, List.getElem?_append_left hlt,
    fupRows_get j hj r hr, List.getElem?_eq_getElem hr'] <;> rfl

theorem stockRowsT_fan (k : ℕ) :
    stockRowsT.getD (7884 + k) [] = [fanRowT .even, fanRowT .odd].getD k [] := by
  have hle : fupRows.length ≤ 7884 + k := by rw [fupRows_length]; omega
  rw [getD_eq' stockRowsT, getD_eq' [fanRowT .even, fanRowT .odd], stockRowsT_def,
    List.getElem?_append_right hle, fupRows_length, Nat.add_sub_cancel_left]

theorem stockRowsT_out (s : ℕ) (hs : 7886 ≤ s) : stockRowsT.getD s [] = [] :=
  List.getD_eq_default _ _ (by rw [stockRowsT_length]; exact hs)

/-- **The labels of a pass row**: pass `j` of the template's labels. -/
theorem labG_pass (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    labG (876 * j + r) i = (tlab r i).map (passLab ⟨j, hj⟩) := by
  unfold labG faceAt tlab
  rw [stockRowsT_pass j hj r hr, getD_map_opt]

theorem tlab_occ (r i : ℕ) (hr : r < 876) (x : FLab) (h : tlab r i = some x) :
    OccF x templates0 := by
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  show ∃ row ∈ templates0, some x ∈ row
  refine ⟨templates0.getD r [], ?_, mem_of_getD_some _ i x h⟩
  rw [getD_of_lt templates0 [] r hr']
  exact List.getElem_mem hr'

theorem nextLab_lt (j : ℕ) (hj : j < 8) (p : Parity) :
    nextLab ⟨j, by omega⟩ p = .pass ⟨j + 1, by omega⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (show j + 1 < 9 by omega) h

theorem nextLab_zero (p : Parity) : nextLab 0 p = .pass ⟨1, by decide⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (by decide) h

theorem nextLab_last (p : Parity) : nextLab ⟨8, by decide⟩ p = .fan p.flip := by
  unfold nextLab
  split
  · rename_i h
    exact absurd h (by decide)
  · rfl

theorem enc0_lu_lt (q : Parity) : enc0 (luLab q) < 876 := by
  cases q <;> decide +kernel

theorem dec0_lu (q : Parity) : dec0 (enc0 (luLab q)) = luLab q := by
  cases q <;> decide +kernel

theorem K_nonlaunch (x : FLab) (hl : isLaunch x = false) : enc (passLab 0 x) = enc0 x := by
  rw [passLab_of 0 x hl]
  show 876 * (0 : Fin 9).val + enc0 x = enc0 x
  have h0 : ((0 : Fin 9) : ℕ) = 0 := rfl
  omega

theorem K_launch (p : Parity) (k : RouteKey) :
    enc (passLab 0 (.inr (p, k, .launch))) = 876 + enc0 (luLab p.flip) := by
  show enc (nextLab 0 p) = 876 + enc0 (luLab p.flip)
  rw [nextLab_zero]
  show 876 * 1 + enc0 (luLab p.flip) = 876 + enc0 (luLab p.flip)
  omega

/-- **The pass-`0` code of a face**: blank, a non-launch label (`enc0 x + 1 ≤ 876`), or a launch,
which carries pass `1`'s LU code (`877 + enc0 (luLab p.flip)`). -/
theorem c0_cases (r i : ℕ) (hr : r < 876) :
    (tlab r i = none ∧ c0 r i = 0) ∨
    (∃ x, tlab r i = some x ∧ isLaunch x = false ∧ c0 r i = enc0 x + 1 ∧ enc0 x < 876) ∨
    (∃ (p : Parity) (k : RouteKey), tlab r i = some (.inr (p, k, .launch)) ∧
      c0 r i = 877 + enc0 (luLab p.flip)) := by
  cases ht : tlab r i with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    unfold c0
    rw [ht] <;> rfl
  | some x =>
    right
    cases hl : isLaunch x with
    | false =>
      left
      have hs := enc0_spec x (tlab_occ r i hr x ht) hl
      refine ⟨x, rfl, hl, ?_, hs.1⟩
      unfold c0
      rw [ht]
      show enc (passLab 0 x) + 1 = enc0 x + 1
      rw [K_nonlaunch x hl]
    | true =>
      right
      rcases x with g | ⟨p, k, l⟩
      · cases hl
      · cases l
        all_goals try (cases hl; done)
        refine ⟨p, k, rfl, ?_⟩
        unfold c0
        rw [ht]
        show enc (passLab 0 (.inr (p, k, .launch))) + 1 = 877 + enc0 (luLab p.flip)
        rw [K_launch p k]
        omega

theorem c0_le (r i : ℕ) (hr : r < 876) : c0 r i ≤ 1752 := by
  rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, -, h⟩
  · omega
  · omega
  · have := enc0_lu_lt p.flip
    omega

/-- **A pass row carries the pass-`0` code shifted by `876` per pass** (except a launch face in the
last pass). -/
theorem codeG_shift (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) (h : j < 8 ∨ c0 r i ≤ 876) :
    codeG (876 * j + r) i = if c0 r i = 0 then 0 else c0 r i + 876 * j := by
  have hL : codeG (876 * j + r) i = portCode ((tlab r i).map (passLab ⟨j, hj⟩)) := by
    unfold codeG
    rw [labG_pass j hj r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨ht, h0⟩ | ⟨x, ht, hl, h0, -⟩ | ⟨p, k, ht, h0⟩
  · rw [ht, if_pos h0] <;> rfl
  · have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (passLab ⟨j, hj⟩ x) + 1 = enc0 x + 1 + 876 * j
    rw [passLab_of ⟨j, hj⟩ x hl]
    show 876 * j + enc0 x + 1 = enc0 x + 1 + 876 * j
    omega
  · have hj8 : j < 8 := by omega
    have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (nextLab ⟨j, hj⟩ p) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    rw [nextLab_lt j hj8 p]
    show 876 * (j + 1) + enc0 (luLab p.flip) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    omega

/-- Pass `0` reads its own codes. -/
theorem codeG_base (r i : ℕ) (hr : r < 876) : codeG r i = c0 r i := by
  have h := codeG_shift 0 (by decide) r i hr (Or.inl (by decide))
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h]
  split_ifs with h0 <;> omega

/-- A launch face in the last pass carries FAN's launch code. -/
theorem codeG_last_launch (r i : ℕ) (hr : r < 876) (hl : 877 ≤ c0 r i) :
    7885 ≤ codeG (876 * 8 + r) i ∧ codeG (876 * 8 + r) i ≤ 7886 := by
  have hL : codeG (876 * 8 + r) i = portCode ((tlab r i).map (passLab ⟨8, by decide⟩)) := by
    unfold codeG
    rw [labG_pass 8 (by omega) r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨-, h0⟩ | ⟨x, -, -, h0, hlt⟩ | ⟨p, k, ht, -⟩
  · omega
  · omega
  · rw [ht]
    show 7885 ≤ enc (nextLab ⟨8, by decide⟩ p) + 1 ∧ enc (nextLab ⟨8, by decide⟩ p) + 1 ≤ 7886
    rw [nextLab_last p]
    cases p <;> decide

/-- FAN's launch rows carry blank faces and FAN codes only. -/
theorem fanRow_code (p : Parity) : ∀ i : ℕ,
    portCode ((fanRowT p).getD i none) = 0 ∨
      (7885 ≤ portCode ((fanRowT p).getD i none) ∧ portCode ((fanRowT p).getD i none) ≤ 7888)
  | 0 => by cases p <;> decide
  | 1 => by cases p <;> decide
  | 2 => by cases p <;> decide
  | 3 => by cases p <;> decide
  | 4 => by cases p <;> decide
  | 5 => by cases p <;> decide
  | i + 6 => by
      rw [List.getD_eq_default _ _ (show (fanRowT p).length ≤ i + 6 by show 6 ≤ i + 6; omega)]
      left
      rfl

theorem codeG_fan (k i : ℕ) (hk : k < 2) :
    codeG (7884 + k) i = 0 ∨ (7885 ≤ codeG (7884 + k) i ∧ codeG (7884 + k) i ≤ 7888) := by
  unfold codeG labG faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact fanRow_code .even i
  · exact fanRow_code .odd i

/-- **A stock row's code, from its pass and template.** -/
theorem codeG_decomp (s e : ℕ) (hs : s < 7884) :
    (c0 (s % 876) e = 0 ∧ codeG s e = 0) ∨
    (c0 (s % 876) e ≠ 0 ∧ (s / 876 < 8 ∨ c0 (s % 876) e ≤ 876) ∧
      codeG s e = c0 (s % 876) e + 876 * (s / 876)) ∨
    (s / 876 = 8 ∧ 877 ≤ c0 (s % 876) e ∧ 7885 ≤ codeG s e ∧ codeG s e ≤ 7886) := by
  have hr : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hj : s / 876 < 9 := by omega
  have hdm : 876 * (s / 876) + s % 876 = s := Nat.div_add_mod s 876
  by_cases hc : s / 876 < 8 ∨ c0 (s % 876) e ≤ 876
  · have h := codeG_shift (s / 876) hj (s % 876) e hr hc
    rw [hdm] at h
    by_cases h0 : c0 (s % 876) e = 0
    · left
      exact ⟨h0, by rw [h, if_pos h0]⟩
    · right
      left
      exact ⟨h0, hc, by rw [h, if_neg h0]⟩
  · right
    right
    have h8 : s / 876 = 8 := by omega
    have hl : 877 ≤ c0 (s % 876) e := by omega
    have h := codeG_last_launch (s % 876) e hr hl
    rw [show 876 * 8 + s % 876 = s by omega] at h
    exact ⟨h8, hl, h.1, h.2⟩

/-- Every face code is below `7889` (the codes `0 … 7888` of `Label = Fin 7888` plus blank). -/
theorem codeG_lt (s i : ℕ) : codeG s i < 7889 := by
  by_cases hs : s < 7884
  · rcases codeG_decomp s i hs with ⟨-, h⟩ | ⟨-, hc, h⟩ | ⟨-, -, -, h⟩
    · omega
    · have := c0_le (s % 876) i (Nat.mod_lt _ (by decide))
      omega
    · omega
  · by_cases hs' : s < 7886
    · have h := codeG_fan (s - 7884) i (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · have h0 : ([] : List (Option FupLab)).getD i none = none :=
        List.getD_eq_default _ _ (by simp)
      unfold codeG labG faceAt
      rw [stockRowsT_out s (by omega), h0]
      show 0 < 7889
      decide

theorem mem_bucketG (e u s : ℕ) : s ∈ bucketG e u ↔ s < 7886 ∧ codeG s e = u := by
  simp [bucketG]

theorem bucketG_sorted (e u : ℕ) : (bucketG e u).Pairwise (· < ·) := by
  unfold bucketG
  exact (List.pairwise_lt_range (n := _)).filter _

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: as, y :: bs, ha, hb, h => by
      rw [List.pairwise_cons] at ha hb
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).1 (List.mem_cons_self ..)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        exact absurd (Nat.lt_trans (hb.1 x hx) (ha.1 y hy)) (Nat.lt_irrefl y)
      subst hxy
      rw [eq_of_mem_iff ha.2 hb.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · rcases List.mem_cons.mp ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ ha.1 z hz) (Nat.lt_irrefl x)
        · exact e
      · rcases List.mem_cons.mp ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ hb.1 z hz) (Nat.lt_irrefl x)
        · exact e

end Tile.Construction.Passes.Fup.G4Rows



end

-- source: Tile.Construction.Passes.Fup.G4Spell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Spell

open Tile.Construction.Passes.Lift.Lift1J (Parity LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab)

open Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Fup.G4SpellInj (Fam toLab tailT spellFam spellFam_injective)

open Tile.Construction.Passes.Fan.SpellInj (Apart)

theorem enc_dec (c : ℕ) (hc : c < 7888) : enc (dec c) = c := by
  unfold dec
  split_ifs
  · show 876 * (c / 876) + enc0 (dec0 (c % 876)) = c
    rw [enc0_dec0 _ (Nat.mod_lt _ (by decide))]
    omega
  · show 7884 + parityBit .even = c
    simp only [parityBit]
    omega
  · show 7884 + parityBit .odd = c
    simp only [parityBit]
    omega
  · show 7886 + parityBit .even = c
    simp only [parityBit]
    omega
  · show 7886 + parityBit .odd = c
    simp only [parityBit]
    omega

theorem fixOf_fam (j : Fin 9) (p : Parity) (k : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.rdr p idS (fixOf k))) := by
  unfold fixOf
  split <;> ((
                first
                    | exact ⟨.lo _ _ _, rfl⟩
                    | exact ⟨.ln _ _ _, rfl⟩
                    | exact ⟨.bi _ _, rfl⟩
                    | exact ⟨.cp _ _, rfl⟩
                    | exact ⟨.branch _ _ _, rfl⟩
                    | exact ⟨.q _ _ _, rfl⟩
                    | exact ⟨.d _ _ _, rfl⟩
                    | exact ⟨.sa _ _ _, rfl⟩
                    | exact ⟨.gIn _ _, rfl⟩
                    | exact ⟨.gEdge _ _ _, rfl⟩
                    | exact ⟨.gFork _ _, rfl⟩
                    | exact ⟨.reset _ _, rfl⟩
                    | exact ⟨.store _ _ _ _, rfl⟩
                    | exact ⟨.np _ _ _ _, rfl⟩
                    | exact ⟨.jog _ _ _ _, rfl⟩
                    | exact ⟨.drop _ _ _ _, rfl⟩
                    | exact ⟨.rep _ _ _ _, rfl⟩
                    | exact ⟨.ret _ _ _ _, rfl⟩
                    | exact ⟨.bridge _ _ _ _ _, rfl⟩
                    | exact ⟨.shNp _ _ _ _ _, rfl⟩
                    | exact ⟨.shRet _ _ _ _ _, rfl⟩
                    | exact ⟨.tEdge _ _ _, rfl⟩
                    | exact ⟨.tFork _ _, rfl⟩
                    | exact ⟨.lStart _ _ _, rfl⟩
                    | exact ⟨.lEdge _ _ _ _, rfl⟩
                    | exact ⟨.wIn _ _, rfl⟩
                    | exact ⟨.wEdge _ _ _, rfl⟩
                    | exact ⟨.wArr _ _, rfl⟩
                    | exact ⟨.uStart _ _, rfl⟩
                    | exact ⟨.hEdge _ _ _, rfl⟩
                    | exact ⟨.shLow _ _ _ _ _, rfl⟩
                    | exact ⟨.shHead _ _ _ _, rfl⟩
                    | exact ⟨.fanLn _, rfl⟩))

theorem rdrOf_fam (j : Fin 9) (p : Parity) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.rdr p idS (rdrOf p r))) := by
  unfold rdrOf
  split_ifs
  all_goals first
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))
    | exact fixOf_fam j p _

theorem prvOf_fam (j : Fin 9) (p : Parity) (b : Bool) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.prv p idS b (prvOf p b r))) := by
  unfold prvOf
  split_ifs
  all_goals first
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))
    | (cases p <;> dsimp only [termOf] <;> (try split_ifs) <;> ((
                                                                   first
                                                                       | exact ⟨.lo _ _ _, rfl⟩
                                                                       | exact ⟨.ln _ _ _, rfl⟩
                                                                       | exact ⟨.bi _ _, rfl⟩
                                                                       | exact ⟨.cp _ _, rfl⟩
                                                                       | exact ⟨.branch _ _ _, rfl⟩
                                                                       | exact ⟨.q _ _ _, rfl⟩
                                                                       | exact ⟨.d _ _ _, rfl⟩
                                                                       | exact ⟨.sa _ _ _, rfl⟩
                                                                       | exact ⟨.gIn _ _, rfl⟩
                                                                       | exact ⟨.gEdge _ _ _, rfl⟩
                                                                       | exact ⟨.gFork _ _, rfl⟩
                                                                       | exact ⟨.reset _ _, rfl⟩
                                                                       | exact ⟨.store _ _ _ _, rfl⟩
                                                                       | exact ⟨.np _ _ _ _, rfl⟩
                                                                       | exact ⟨.jog _ _ _ _, rfl⟩
                                                                       | exact ⟨.drop _ _ _ _, rfl⟩
                                                                       | exact ⟨.rep _ _ _ _, rfl⟩
                                                                       | exact ⟨.ret _ _ _ _, rfl⟩
                                                                       | exact ⟨.bridge _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shNp _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shRet _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.tEdge _ _ _, rfl⟩
                                                                       | exact ⟨.tFork _ _, rfl⟩
                                                                       | exact ⟨.lStart _ _ _, rfl⟩
                                                                       | exact ⟨.lEdge _ _ _ _, rfl⟩
                                                                       | exact ⟨.wIn _ _, rfl⟩
                                                                       | exact ⟨.wEdge _ _ _, rfl⟩
                                                                       | exact ⟨.wArr _ _, rfl⟩
                                                                       | exact ⟨.uStart _ _, rfl⟩
                                                                       | exact ⟨.hEdge _ _ _, rfl⟩
                                                                       | exact ⟨.shLow _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shHead _ _ _ _, rfl⟩
                                                                       | exact ⟨.fanLn _, rfl⟩)))

theorem routeOf_fam (j : Fin 9) (p : Parity) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inr (p, .D, routeOf r)) := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_west r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_lowerT r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_lowerF r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_head r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLT10 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLT35 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLF10 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLF35 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shH r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_218 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_219 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_220 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_221 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_222 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_westIn r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))

theorem decP_fam (j : Fin 9) (p : Parity) (r : ℕ) : ∃ f, toLab f = .pass j (decP p r) := by
  unfold decP
  split_ifs
  all_goals first
    | exact rdrOf_fam j p _
    | exact prvOf_fam j p _ _
    | exact routeOf_fam j p _

theorem dec0_fam (j : Fin 9) (n : ℕ) : ∃ f, toLab f = .pass j (dec0 n) := by
  unfold dec0
  split_ifs
  all_goals exact decP_fam j _ _

/-- **Every code but FAN's two launch codes decodes to a family member.** -/
theorem dec_fam (c : ℕ) (hc : c < 7888) (h1 : c ≠ 7884) (h2 : c ≠ 7885) : ∃ f, toLab f = dec c := by
  unfold dec
  split_ifs
  all_goals first
    | exact dec0_fam _ _
    | (exfalso; omega)
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))

/-- **`tailG` is injective on the FUP codes** (G4-d through the decoder). -/
theorem tailG_inj (a b : Fin 7888) (ha1 : a.val ≠ 7884) (ha2 : a.val ≠ 7885) (hb1 : b.val ≠ 7884)
    (hb2 : b.val ≠ 7885) (h : tailG a = tailG b) : a = b := by
  obtain ⟨f, hf⟩ := dec_fam a.val a.isLt ha1 ha2
  obtain ⟨g, hg⟩ := dec_fam b.val b.isLt hb1 hb2
  unfold tailG at h
  rw [← hf, ← hg] at h
  have hfg : f = g := @spellFam_injective f g h
  subst hfg
  have hd : dec a.val = dec b.val := hf.symm.trans hg
  have he := congrArg enc hd
  rw [enc_dec _ a.isLt, enc_dec _ b.isLt] at he
  exact Fin.ext he

end Tile.Construction.Passes.Fup.G4Spell



end

-- source: Tile.Construction.Passes.Fup.G4Faces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_shift codeG_base bucketG getD_of_lt tlab_occ enc0_lu_lt dec0_lu)

theorem templates0_eq : templates0 = allT.map faces := by
  unfold allT
  rw [List.map_append] <;> rfl

theorem len_s0e : (stationTiles .even false).length = 142 := by
  rw [stationTiles_length, stationL_length_even]

theorem len_s0o : (stationTiles .odd false).length = 146 := by
  rw [stationTiles_length, stationL_length_odd]

theorem tilesP_length_even : (tilesP .even).length = 433 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0e, stationBitDep_length_even, routeTiles_length]
    <;> omega

theorem tilesP_length_odd : (tilesP .odd).length = 443 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0o, stationBitDep_length_odd, routeTiles_length]
    <;> omega

theorem allT_length : allT.length = 876 := by
  unfold allT
  rw [List.length_append, tilesP_length_even, tilesP_length_odd] <;> omega

theorem tlab_eq (r i : ℕ) (hr : r < allT.length) : tlab r i = (faces allT[r]).getD i none := by
  unfold tlab
  have h' : r < (allT.map faces).length := by rw [List.length_map]; exact hr
  rw [templates0_eq, getD_of_lt (allT.map faces) [] r h', List.getElem_map]

theorem checkIdx_append (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (A B : List (PhysicalTile 3 FLab)),
      checkIdx P k (A ++ B) = (checkIdx P k A && checkIdx P (k + A.length) B)
  | k, [], B => by simp [checkIdx]
  | k, a :: A, B => by
      have e : k + (A.length + 1) = k + 1 + A.length := by omega
      simp only [List.cons_append, checkIdx, List.length_cons, e, checkIdx_append P (k + 1) A B,
        Bool.and_assoc]

theorem checkIdx_get (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (L : List (PhysicalTile 3 FLab)), checkIdx P k L = true →
      ∀ (m : ℕ) (h : m < L.length), P (k + m) L[m] = true
  | _, [], _, m, h => absurd h (by simp)
  | k, t :: ts, hc, 0, _ => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      simpa using hc.1
  | k, t :: ts, hc, m + 1, h => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      have := checkIdx_get P (k + 1) ts hc.2 m (by simpa using h)
      rw [show k + (m + 1) = k + 1 + m by omega]
      simpa using this

theorem isLU_lu (q : Parity) : isLU (luLab q) = true := by
  cases q <;> decide +kernel

theorem okL_spec {k i : ℕ} {x : FLab} (h : okL k i x = true) (hl : isLaunch x = true) :
    i = 5 ∧ (k = 432 ∨ k = 875) := by
  unfold okL at h
  rw [hl] at h
  simpa using h

theorem okU_spec {k : ℕ} {x : FLab} (h : okU k 4 x = true) (hx : isLU x = true) : k = 0 ∨ k =
    433 := by
  unfold okU at h
  rw [hx] at h
  simpa using h

theorem idCk_e0 :
    checkIdx Q 0 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even false) =
        true := by
  decide +kernel

theorem idCk_e1 :
    checkIdx Q 142
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even true).filter tileBitDep) =
        true := by
  decide +kernel

theorem idCk_eR :
    checkIdx Q 208 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .even) = true := by
  decide +kernel

theorem idCk_o0 :
    checkIdx Q 433 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd false) =
        true := by
  decide +kernel

theorem idCk_o1 :
    checkIdx Q 579
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd true).filter tileBitDep) =
        true := by
  decide +kernel

theorem idCk_oR :
    checkIdx Q 651 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .odd) = true := by
  decide +kernel

theorem ck_e0 : checkIdx Q 0 (stationTiles .even false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e0

theorem ck_e1 : checkIdx Q 142 ((stationTiles .even true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e1

theorem ck_eR : checkIdx Q 208 (routeTiles .even) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_eR

theorem ck_o0 : checkIdx Q 433 (stationTiles .odd false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o0

theorem ck_o1 : checkIdx Q 579 ((stationTiles .odd true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o1

theorem ck_oR : checkIdx Q 651 (routeTiles .odd) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_oR

theorem ck_even : checkIdx Q 0 (tilesP .even) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_e0, ?_⟩, ?_⟩
  · rw [len_s0e]
    exact ck_e1
  · rw [List.length_append, len_s0e, stationBitDep_length_even]
    exact ck_eR

theorem ck_odd : checkIdx Q 433 (tilesP .odd) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_o0, ?_⟩, ?_⟩
  · rw [len_s0o]
    exact ck_o1
  · rw [List.length_append, len_s0o, stationBitDep_length_odd]
    exact ck_oR

theorem checkAll : checkIdx Q 0 allT = true := by
  unfold allT
  rw [checkIdx_append, Bool.and_eq_true]
  refine ⟨ck_even, ?_⟩
  rw [tilesP_length_even]
  exact ck_odd

theorem okFace_at (r i : ℕ) (hr : r < 876) (hi : i < 6) : okFace r i (tlab r i) = true := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hq := checkIdx_get Q 0 allT checkAll r hlen
  rw [Nat.zero_add] at hq
  rw [tlab_eq r i hlen]
  unfold Q at hq
  exact List.all_eq_true.mp hq i (List.mem_range.mpr hi)

/-- **A launch sits only on face `5` of the head's last tile** (templates `432`, `875`). -/
theorem launch_face (r i : ℕ) (hr : r < 876) (x : FLab) (ht : tlab r i = some x)
    (hl : isLaunch x = true) :
    i = 5 ∧ (r = 432 ∨ r = 875) := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hi : i < 6 := by
    by_cases hi6 : i < 6
    · exact hi6
    · rw [tlab_eq r i hlen, List.getD_eq_default _ _ (by show 6 ≤ i; omega)] at ht
      cases ht
  have h := okFace_at r i hr hi
  rw [ht] at h
  simp only [okFace, Bool.and_eq_true] at h
  exact okL_spec h.1 hl

/-- **An LU input sits on a `zm` face only at the LU tile** (templates `0`, `433`). -/
theorem lu_face (r : ℕ) (hr : r < 876) (q : Parity) (ht : tlab r 4 = some (luLab q)) : r = 0 ∨ r =
    433 := by
  have h := okFace_at r 4 hr (by decide)
  rw [ht] at h
  simp only [okFace, Bool.and_eq_true] at h
  exact okU_spec h.2 (isLU_lu q)

end Tile.Construction.Passes.Fup.G4Faces



end

-- source: Tile.Construction.Passes.Fup.StockBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem faceCode_injective : Function.Injective faceCode := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact False.elim (Nat.noConfusion hab)
  | some x =>
    cases b with
    | none => exact False.elim (Nat.noConfusion hab)
    | some y =>
      apply congrArg some
      exact Fin.ext (Nat.add_right_cancel hab)

theorem tileSet_inventory_iff (tile : PhysicalTile) :
    tile ∈ tileSet ↔ ∃ i, i < stockCount ∧ inventoryTileAt i = tile := by
  constructor
  · intro h
    have h' : tile ∈ (tileRows.map TileRow.toPhysical).toFinset := h
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hrow
    refine ⟨i, by rwa [tileRows_length] at hi, ?_⟩
    rw [inventoryTileAt_eq_get i hi, hieq]
  · rintro ⟨i, hi, rfl⟩
    exact inventoryTileAt_mem i hi

/-- Face codes are below `labelCount + 1`: the code range of the receiver buckets. -/
theorem faceCode_lt (port : GluePort Label) : faceCode port < labelCount + 1 := by
  cases port with
  | none => exact Nat.zero_lt_succ _
  | some label => exact Nat.succ_lt_succ label.isLt

theorem directionCodes_length (direction : Direction 3) :
    (directionCodes direction).length = stockCount := by
  unfold directionCodes
  rw [List.length_map, tileRows_length]

theorem directionCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    (directionCodes direction)[i]? = some (faceCode (inventoryTileAt i direction)) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold directionCodes
  rw [List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

/-- A receiver fibre from the bucket law alone: a row is in the bucket of a code exactly when its
face in the direction carries that code.  No Bool check of the buckets is involved. -/
theorem mem_rowBucketFiber_iff_of_spec (direction : Direction 3) (buckets : Array (Array Nat))
    (hspec : ∀ code i, i ∈ indexBucket buckets code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i direction) = code)
    (port : GluePort Label) (tile : PhysicalTile) :
    tile ∈ rowBucketFiber inventoryTileAt faceCode buckets port ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp only [rowBucketFiber, List.mem_toFinset, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hc, hb⟩ := (hspec _ i).1 hi
    exact ⟨inventoryTileAt_mem i hc, faceCode_injective hb⟩
  · rintro ⟨htile, hport⟩
    obtain ⟨i, hi, rfl⟩ := (tileSet_inventory_iff _).1 htile
    exact ⟨i, (hspec _ i).2 ⟨hi, by rw [hport]⟩, rfl⟩

/-- The port graph of one direction from the bucket law of a bucket array. -/
theorem directionEntries_of_spec (direction : Direction 3) (buckets : Array (Array Nat))
    (hspec : ∀ code i, i ∈ indexBucket buckets code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i direction) = code) :
    indexedDirectionEntries direction (rowBucketFiber inventoryTileAt faceCode buckets) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_iff_of_spec direction buckets hspec
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem directionRows_eq (d : Direction 3) :
    directionRows d = bucketsOf (directionCodes d).toArray (labelCount + 1) := by
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- **The bucket law of the receiver index.**  A row is in the bucket of a code in one direction
exactly when its face in that direction carries the code. -/
theorem mem_directionRows (d : Direction 3) (code i : Nat) :
    i ∈ indexBucket (directionRows d) code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i d) = code := by
  rw [directionRows_eq, mem_bucketsOf, List.getElem?_toArray]
  constructor
  · rintro ⟨-, hi⟩
    have hlt : i < stockCount := by
      have h := (List.getElem?_eq_some_iff.mp hi).1
      rwa [directionCodes_length] at h
    refine ⟨hlt, ?_⟩
    rw [directionCodes_get d i hlt] at hi
    exact Option.some.inj hi
  · rintro ⟨hlt, rfl⟩
    exact ⟨faceCode_lt _, directionCodes_get d i hlt⟩

/-- Every receiver bucket is strictly increasing. -/
theorem directionRows_sorted (d : Direction 3) (code : Nat) :
    (indexBucket (directionRows d) code).toList.Pairwise (· < ·) := by
  rw [directionRows_eq]
  exact indexBucket_bucketsOf_sorted _ _ _

theorem portDirectionEntries_eq (direction : Direction 3) :
    indexedDirectionEntries direction (fun port => portFiber (direction, port)) =
      expectedDirectionEntries direction := by
  have h := directionEntries_of_spec direction (directionRows direction)
    (mem_directionRows direction)
  have hf : (fun port => portFiber (direction, port)) =
      rowBucketFiber inventoryTileAt faceCode (directionRows direction) := by
    funext port
    rfl
  rw [hf]
  exact h

theorem mem_proposedEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ portIndex.proposedEntries ↔ tile ∈ portFiber (direction, port) := by
  unfold PortIndex.proposedEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨key, -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ht'
  · intro ht
    exact ⟨(direction, port), Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) (port : GluePort Label) (tile : PhysicalTile) :
    ((direction, port), tile) ∈ indexedDirectionEntries direction fiber ↔ tile ∈ fiber port := by
  unfold indexedDirectionEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨port', -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    rw [← (Prod.mk.inj h1).2]
    exact ht'
  · intro ht
    exact ⟨port, Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_expectedDirectionEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ expectedDirectionEntries direction ↔
      tile ∈ tileSet ∧ tile direction = port := by
  unfold expectedDirectionEntries
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t', ht', heq⟩
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    exact ⟨ht', (Prod.mk.inj h1).2⟩
  · rintro ⟨ht, hp⟩
    exact ⟨tile, ht, by rw [hp]⟩

/-- **The receiver index is exactly the port graph of the FUP stock.** -/
theorem portIndex_check : portIndex.checkB tileSet = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨⟨direction, port⟩, tile⟩
  have h := Finset.ext_iff.mp (portDirectionEntries_eq direction) ((direction, port), tile)
  rw [mem_indexedDirectionEntries, mem_expectedDirectionEntries] at h
  rw [mem_proposedEntries, PortIndex.mem_expectedPortEntries_iff]
  exact h

theorem portIndex_lookup (key : PortKey 3 Label) :
    portIndex.lookup key = portFiber key := by
  unfold PortIndex.lookup
  exact if_pos (show key ∈ portIndex.keys from Finset.mem_univ key)

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.G4Contact
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Contact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag dirG Ent ents annotate parentC relabel inLab stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR dirR EntR annotateR eT eLo eW eH allE luE inLabR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL dirFL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 stationTiles routeTiles tileBitDep faces passLab nextLab)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec dec0 isLaunch passLab_of)

open Tile.Construction.Passes.Fup.G4Rows (tileRowsG tileRowsG_length codeG labG_pass tlab tlab_occ luLab enc0_lu_lt dec0_lu portCode)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq)

theorem faces_idx (t : PhysicalTile 3 FLab) (d : Direction 3) :
    (faces t).getD (Tile.Construction.Passes.Fup.Check.idx d) none = t d :=
  Stock.dir_cases (fun d => (faces t).getD (Tile.Construction.Passes.Fup.Check.idx d) none = t d)
      rfl rfl rfl rfl rfl rfl d

end Tile.Construction.Passes.Fup.G4Contact



end

-- source: Tile.Construction.Passes.Fup.TypedRows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.G4Rows (portCode luLab)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.G4Length (stationBitDep_length_even stationBitDep_length_odd templates0_length)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT templates0_eq len_s0e len_s0o tilesP_length_even)

open Tile.Construction.Passes.Fup.G4Anchor (keyT rk afdC)

open Tile.Construction.Passes.Fup.TypedTables (rowOf entOf stationT firstT segT headT)

theorem s0e_lt (i : ℕ) (h : i < 142) :
    (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep)[i]? =
      (stationTiles .even false)[i]? :=
  List.getElem?_append_left (by rw [len_s0e]; exact h)

theorem s0o_lt (i : ℕ) (h : i < 146) :
    (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep)[i]? =
      (stationTiles .odd false)[i]? :=
  List.getElem?_append_left (by rw [len_s0o]; exact h)

theorem allT_even (i : ℕ) (h : i < 433) : allT[i]? = (tilesP .even)[i]? :=
  List.getElem?_append_left (by rw [tilesP_length_even]; exact h)

theorem allT_odd (i : ℕ) : allT[433 + i]? = (tilesP .odd)[i]? := by
  unfold allT
  rw [List.getElem?_append_right (by rw [tilesP_length_even]; exact Nat.le_add_right 433 i),
    tilesP_length_even, Nat.add_sub_cancel_left]

/-- `allT` at an odd offset, with the index given as an equation (no numeral is unfolded). -/
theorem allT_odd' (i k : ℕ) (h : k = 433 + i) : allT[k]? = (tilesP .odd)[i]? := by
  subst h
  exact allT_odd i

theorem tilesP_station0 (p : Parity) (i : ℕ)
    (h : i < (stationTiles p false ++ (stationTiles p true).filter tileBitDep).length) :
    (tilesP p)[i]? = (stationTiles p false ++ (stationTiles p true).filter tileBitDep)[i]? :=
  List.getElem?_append_left h

theorem len_e01 : (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep).length =
    208 := by
  rw [List.length_append, len_s0e, stationBitDep_length_even]

theorem len_o01 : (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep).length =
    218 := by
  rw [List.length_append, len_s0o, stationBitDep_length_odd]

theorem allT_launch : ∀ p : Parity, allT[launchIdx p]? = (stationTiles p false)[0]?
  | .even => by
    show allT[0]? = _
    rw [allT_even 0 (by decide),
      tilesP_station0 .even 0 (by rw [len_e01]; decide), s0e_lt 0 (by decide)]
  | .odd => by
    show allT[433]? = _
    rw [allT_odd' 0 433 (by omega),
      tilesP_station0 .odd 0 (by rw [len_o01]; decide), s0o_lt 0 (by decide)]

end Tile.Construction.Passes.Fup.TypedRows



end

-- source: Tile.Construction.Passes.Fup.Check
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Check

open Tile.ATAM Tile.Geometry

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows Label decodePort xm xp ym yp zm zp)

theorem mem_dirs : ∀ d : Direction 3, d ∈ dirs := by decide

theorem dirOf_idx : ∀ d : Direction 3, dirOf (idx d) = some d := by decide

theorem toPhysical_code (r : TileRow) (d : Direction 3) :
    r.toPhysical d = decodePort (code r d) := by
  simp only [TileRow.toPhysical, Tile.Construction.Passes.Fup.PieceGenerated.mk, code]
  split_ifs <;> rfl

theorem decodePort_some {n : Nat} {l : Label} (h : decodePort n = some l) : n = l.val + 1 := by
  cases n with
  | zero => cases h
  | succ n =>
    by_cases hn : n < 7888
    · simp only [decodePort, dif_pos hn, Option.some.injEq] at h
      subst h
      rfl
    · simp only [decodePort, dif_neg hn] at h
      cases h

theorem rowsOK_nth : ∀ (m : Nat) (rs : List TileRow) (n : Nat), rowsOK m rs n = true →
    ∀ k, k < m → rowOK (nth rs k blank) (n / 8 ^ k % 8) = true
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | _ + 1, [], _, h, _, _ => by simp [rowsOK] at h
  | m + 1, r :: rs, n, h, k, hk => by
    simp only [rowsOK, Bool.and_eq_true] at h
    cases k with
    | zero => simpa [nth] using h.1
    | succ k =>
      have := rowsOK_nth m rs (n / 8) h.2 k (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this
      simpa [nth] using this

/-- **(C1) at a row**: every row `k < 7884` has an input face, and every other nonblank face sets
its own bit in the mask of its label. -/
theorem out_mask (hc : fupCheck = true) (k : Nat) (hk : k < 7884) :
    ∃ p, predOf k = some p ∧ ∀ (d : Direction 3) (l : Label), rowTile k d = some l → d ≠ p →
      bit (maskOf l.val) (idx d) = true := by
  simp only [fupCheck, Bool.and_eq_true] at hc
  obtain ⟨hrows, -⟩ := hc
  have hr := rowsOK_nth 7884 tileRows predNat hrows k hk
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  obtain ⟨hp6, hfaces⟩ := hr
  have hsome : ∃ p, dirOf ((predNat / 8 ^ k % 8)) = some p := by
    generalize (predNat / 8 ^ k % 8) = n at hp6 ⊢
    match n, hp6 with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
    | 2, _ => exact ⟨_, rfl⟩
    | 3, _ => exact ⟨_, rfl⟩
    | 4, _ => exact ⟨_, rfl⟩
    | 5, _ => exact ⟨_, rfl⟩
    | n + 6, h => exact absurd h (by omega)
  obtain ⟨p, hp⟩ := hsome
  refine ⟨p, hp, ?_⟩
  intro d l hl hdp
  have hf := hfaces d (mem_dirs d)
  unfold rowTile at hl
  rw [toPhysical_code] at hl
  have hcode := decodePort_some hl
  have hip : idx d ≠ (predNat / 8 ^ k % 8) := by
    intro h
    apply hdp
    have := dirOf_idx d
    rw [h, hp] at this
    exact (Option.some.inj this).symm
  simp only [faceOK, hcode, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with (h0 | h1) | h2
  · omega
  · exact absurd h1 hip
  · simpa using h2

/-- **(C2)**: no mask has two opposite bits. -/
theorem pair_free (hc : fupCheck = true) (c : Nat) (hc' : c < 7888) (g : Nat) (hg : g < 6) :
    ¬ (bit (maskOf c) g = true ∧ bit (maskOf c) (oppIdx g) = true) := by
  simp only [fupCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have h := hc.2 c hc'
  simp only [pairFree, List.all_eq_true, List.mem_range] at h
  have h' := h g hg
  rintro ⟨h1, h2⟩
  rw [h1, h2] at h'
  exact absurd h' (by decide)

end Tile.Construction.Passes.Fup.Check



end

-- source: Tile.Construction.Passes.Fup.Restrict
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Restrict

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated (tileRows tileSet stockCount TileRow)

theorem fupFamily_eq : fupFamily = Tile.Construction.Family.Family.ofFinset fupRestricted := by
  unfold fupFamily
  rfl

end Tile.Construction.Passes.Fup.Restrict



end

-- source: Tile.Construction.Passes.Fup.String
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.String

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.G4Spell (tailG tailG_inj)

theorem fup_fan_ne (x y : String) :
    "c43-r1-FUP" ++ x ≠ "c43-r1-FAN" ++ y := by
  intro h
  have hchar := congrArg (fun s : String => s.toList[8]?) h
  simp [String.toList_append] at hchar

theorem fup_ne_fanEven (side : Fin 4) (x : String) :
    fupPrefix side ++ x ≠ fanEven side := by
  intro h
  exact fup_fan_ne (sideText side ++ ":" ++ x)
    (sideText side ++ ":north[north17[base,lo[e,e:kFAN" ++ sideText side ++ ".14,3]]]")
    (by simpa [fanEven, fanPrefix, fupPrefix, String.append_assoc] using h)

theorem fup_ne_fanOdd (side : Fin 4) (x : String) :
    fupPrefix side ++ x ≠ fanOdd side := by
  intro h
  exact fup_fan_ne (sideText side ++ ":" ++ x)
    (sideText side ++ ":north[north17[base,lo[o,o:kFAN" ++ sideText side ++ ".14,3]]]")
    (by simpa [fanOdd, fanPrefix, fupPrefix, String.append_assoc] using h)

theorem fanEven_ne_fanOdd (side : Fin 4) : fanEven side ≠ fanOdd side := by
  fin_cases side <;> decide

theorem labelName_injective (side : Fin 4) : Function.Injective (labelName side) := by
  intro i j h
  by_cases hie : i.val = 7884
  · by_cases hje : j.val = 7884
    · exact Fin.ext (hie.trans hje.symm)
    · by_cases hjo : j.val = 7885
      · have hf : fanEven side = fanOdd side := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf)
      · have hf : fanEven side = fupPrefix side ++ tailG j := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim (fup_ne_fanEven side (tailG j) hf.symm)
  · by_cases hio : i.val = 7885
    · by_cases hje : j.val = 7884
      · have hf : fanOdd side = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf.symm)
      · by_cases hjo : j.val = 7885
        · exact Fin.ext (hio.trans hjo.symm)
        · have hf : fanOdd side = fupPrefix side ++ tailG j := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailG j) hf.symm)
    · by_cases hje : j.val = 7884
      · have hf : fupPrefix side ++ tailG i = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim (fup_ne_fanEven side (tailG i) hf)
      · by_cases hjo : j.val = 7885
        · have hf : fupPrefix side ++ tailG i = fanOdd side := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailG i) hf)
        · have hf : tailG i = tailG j :=
            (String.append_right_inj (fupPrefix side)).mp
              (by simpa [labelName, hie, hio, hje, hjo] using h)
          exact tailG_inj i j hie hio hje hjo hf

end Tile.Construction.Passes.Fup.String



end

-- source: Tile.Construction.Passes.Fup.StockCodes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

/-- The bucket law of the computed receiver buckets
(`Tile.Construction.Passes.Fup.Stock.mem_directionRows`). -/
theorem mem_bucket (e : Direction 3) (u s : ℕ) :
    s ∈ (indexBucket (directionRows e) u).toList ↔ s < stockCount ∧ fcode s e = u := by
  rw [Array.mem_toList_iff]
  exact mem_directionRows e u s

/-- Every computed receiver bucket is increasing
(`Tile.Construction.Passes.Fup.Stock.directionRows_sorted`). -/
theorem bucket_inc (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList.Pairwise (· < ·) :=
  directionRows_sorted e u

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.StockG
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StockG

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Fup.G4Rows (codeG labG faceAt portCode codeG_lt stockRowsT_out tileRowsG tileRowsG_get? tileRowsG_length bucketG mem_bucketG bucketG_sorted)

open Tile.Construction.Passes.Fup.G4Faces (oppI recvG RowShiftG)

theorem faceCode_decodePort (c : ℕ) (h : c < 7889) : faceCode (decodePort c) = c := by
  cases c with
  | zero => rfl
  | succ n =>
    simp only [decodePort, dif_pos (show n < 7888 by omega)]
    rfl

theorem codeG_out (s i : ℕ) (hs : 7886 ≤ s) : codeG s i = 0 := by
  unfold codeG labG
  rw [stockRowsT_out s hs]
  cases i <;> rfl

/-- **The stock code of row `s` on `d` is the generator's code.** -/
theorem fcode_eq_codeG (s : ℕ) (d : Direction 3) : fcode s d = codeG s (idx d) := by
  unfold fcode inventoryTileAt tileRowArray
  rw [List.getElem?_toArray]
  by_cases hs : s < 7886
  · rw [tileRows, tileRowsG_get? s hs, Option.getD_some]
    unfold TileRow.toPhysical mk idx
    try dsimp only
    split_ifs <;> exact faceCode_decodePort _ (codeG_lt _ _)
  · rw [List.getElem?_eq_none (by rw [tileRows, tileRowsG_length]; omega),
      Option.getD_none, codeG_out s _ (by omega)]
    unfold TileRow.toPhysical mk blankTileRow
    try dsimp only
    split_ifs <;> rfl

end Tile.Construction.Passes.Fup.StockG



end

-- source: Tile.Construction.Passes.Fup.TemplateTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TemplateTables

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (directions)

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TypedTables (rowOf entOf)

open Tile.Construction.Passes.Fup.TypedRows (launchIdx allT_launch)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_base codeG_shift codeG_decomp codeG_fan bucketG mem_bucketG bucketG_sorted tlab_occ enc0_lu_lt dec0_lu)

open Tile.Construction.Passes.Fup.G4Faces (allT allT_length tlab_eq recvG launch_face lu_face)

open Tile.Construction.Passes.Fup.G4Contact (faces_idx)

open Tile.Construction.Passes.Fup.Check (idx)

theorem launch_zm (q : Parity) :
    ((stationTiles q false)[0]?).map (fun t => t zm) = some (some (luLab q)) := by
  cases q <;> decide +kernel

/-- The LU tile carries the LU input on `zm`. -/
theorem tlab_launch (q : Parity) : tlab (launchIdx q) 4 = some (luLab q) := by
  have h876 : launchIdx q < 876 := by cases q <;> decide
  have hl : launchIdx q < allT.length := by
    rw [allT_length]
    exact h876
  rw [tlab_eq _ _ hl]
  have h := allT_launch q
  rw [List.getElem?_eq_getElem hl] at h
  have h2 := launch_zm q
  rw [← h, Option.map_some] at h2
  rw [← Option.some.inj h2]
  exact faces_idx _ zm

theorem lu_inj (a b : Parity) (h : luLab a = luLab b) : a = b := by
  cases a <;> cases b
  · rfl
  · exfalso
    revert h
    decide
  · exfalso
    revert h
    decide
  · rfl

end Tile.Construction.Passes.Fup.TemplateTables



end

-- source: Tile.Construction.Passes.Fup.FanTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Fup.TemplateTables (Pl ent par headP lastStepT stepPart handoffB)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases c0_le codeG codeG_shift codeG_decomp labG_pass nextLab_last stockRowsT_fan bucketG mem_bucketG bucketG_sorted)

open Tile.Construction.Passes.Fup.G4Faces (recvG launch_face lu_face)

open Tile.Construction.Passes.Fup.G4Rows (luLab codeG_base tlab_occ enc0_lu_lt dec0_lu codeG_fan)

open Tile.Construction.Passes.Fup.G4Codec (enc0 enc0_spec)

open Tile.Construction.Passes.Fup.TemplateTables (tlab_launch lu_inj)

open Tile.Construction.Passes.Fup.TypedRows (launchIdx)

open Tile.Construction.Passes.Fup.StockG (fcode_eq_codeG)

open Tile.Construction.Passes.Fup.TypedTables (rowOf)

open Tile.Construction.Passes.Fup.G4Codec (parityBit)

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Checker.FiniteSingletonTrace (directions indexBucket)

/-- The computed receiver bucket of a direction is the generator's (`stockR_toList`'s argument). -/
theorem bucket_toList (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList = bucketG (idx e) u := by
  apply Tile.Construction.Passes.Fup.G4Rows.eq_of_mem_iff (bucket_inc _ _) (bucketG_sorted _ _)
  intro x
  rw [mem_bucket, mem_bucketG, fcode_eq_codeG]

/-- Pass `0`'s LU row carries the LU input on `zm`. -/
theorem lu_zm_code (q : Parity) : codeG (launchIdx q) 4 = enc0 (luLab q) + 1 := by
  have hlt : launchIdx q < 876 := by cases q <;> decide
  have hlu := tlab_launch q
  rw [codeG_base _ 4 hlt]
  rcases c0_cases _ 4 hlt with ⟨h0, -⟩ | ⟨x, hx, -, hc', -⟩ | ⟨p', k', hx, -⟩
  · rw [hlu] at h0
    cases h0
  · rw [hlu] at hx
    cases hx
    exact hc'
  · rw [hlu] at hx
    cases hx

/-- **The `zm` bucket of a pass-`0` LU code**: its LU row alone. -/
theorem lu_bucket (q : Parity) : bucketG 4 (enc0 (luLab q) + 1) = [launchIdx q] := by
  have hE := enc0_lu_lt q
  apply Tile.Construction.Passes.Fup.G4Rows.eq_of_mem_iff (bucketG_sorted _ _)
      (List.pairwise_singleton _ _)
  intro s
  rw [mem_bucketG, List.mem_singleton]
  constructor
  · rintro ⟨hs, hcs⟩
    by_cases hfan : 7884 ≤ s
    · have h := codeG_fan (s - 7884) 4 (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · rcases codeG_decomp s 4 (by omega) with ⟨-, h⟩ | ⟨hne, -, h⟩ | ⟨-, -, h, -⟩
      · omega
      · have hm : s % 876 < 876 := Nat.mod_lt _ (by decide)
        rcases c0_cases (s % 876) 4 hm with
            ⟨-, h'⟩ | ⟨x, hx, hxl, h', hxlt⟩ | ⟨p', k', hx, -⟩
        · exact absurd h' hne
        · have hq : s / 876 = 0 := by omega
          have hxe : enc0 x = enc0 (luLab q) := by omega
          have hx' : x = luLab q := by
            have hs' := (enc0_spec x (tlab_occ _ 4 hm x hx) hxl).2
            rw [← hs', hxe, dec0_lu]
          rw [hx'] at hx
          have hrow : s % 876 = launchIdx q := by
            rcases lu_face _ hm _ hx with h0 | h0
            · rw [h0] at hx
              have he := lu_inj _ _ (Option.some.inj ((tlab_launch .even).symm.trans hx))
              rw [h0, ← he]
              all_goals rfl
            · rw [h0] at hx
              have he := lu_inj _ _ (Option.some.inj ((tlab_launch .odd).symm.trans hx))
              rw [h0, ← he]
              all_goals rfl
          omega
        · exact absurd (launch_face _ 4 hm _ hx rfl).1 (by decide)
      · omega
  · rintro rfl
    exact ⟨by cases q <;> decide, lu_zm_code q⟩

/-- The computed `zm` bucket of a pass-`0` LU code. -/
theorem zm_bucket_lu (q : Parity) :
    indexBucket (directionRows zm) (enc0 (luLab q) + 1) = #[launchIdx q] := by
  apply Array.toList_inj.mp
  rw [bucket_toList]
  exact lu_bucket q

end Tile.Construction.Passes.Fup.FanTables



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

end Tile.Construction.Intake.DeliveryLinks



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

theorem installed_sound (side : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).FaceLabelsIn
      (allows side) := by
  change (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side)
  exact frame_sound side

end Tile.Construction.Labels.LabelOwnershipCBP



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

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

-- source: Tile.Construction.Align.PaceJ
section

set_option autoImplicit false

namespace Tile.Construction.Align.PaceJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

section Sequence

theorem passParity_succ (p₀ : Bool) (i : ℕ) : passParity p₀ (i + 1) = !passParity p₀ i := rfl

end Sequence

namespace BFTableJ

variable (T : BFTable)

end BFTableJ

section Rows

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open BFTableJ

end Rows

section SeamRetRow

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh luEntry luTile toMove tileOf)

open Tile.Construction.Family.SelectKeyedRoute (Port sourceFaces)

end SeamRetRow

end Tile.Construction.Align.PaceJ



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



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

-- source: Tile.Construction.Passes.Out.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

end Tile.Construction.Passes.Out.PrefixEffect

namespace Tile.Construction.Passes.Out.PrefixEffect.SameMachine

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

variable {D D' : Data}

end Tile.Construction.Passes.Out.PrefixEffect.SameMachine

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

theorem detRow_spec {mask : Nat} {row : List (Bool × Nat)} (h : detRow mask row = true) :
    ∃ o, row = [o] ∧ mask.testBit o.2 = true := by
  rcases row with _ | ⟨o, _ | ⟨o', rest⟩⟩
  · simp [detRow] at h
  · exact ⟨o, rfl, h⟩
  · simp [detRow] at h

theorem detFrom_sound (mask n : Nat) :
    ∀ (ks : List Nat) (rows : List (List (Bool × Nat))) (i : Nat),
      detFrom mask n i ks rows = true → ∀ j, mask.testBit (i + j) = true → 4 ≤ ks.getD j 0 →
        i + j < n ∧ ∀ b : Bool, ∃ o, rows.getD (2 * j + b.toNat) [] = [o] ∧
          mask.testBit o.2 = true
  | [], _, _, _, j, _, hk => by simp at hk
  | k :: ks, rows, i, h, j, hm, hk => by
    simp only [detFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨h0, hrest⟩ := h
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hm
      simp only [List.getD_cons_zero] at hk
      rcases h0 with (hn | hn) | ⟨⟨hi, hr0⟩, hr1⟩
      · rw [hm] at hn; cases hn
      · omega
      · refine ⟨by omega, fun b => ?_⟩
        cases b
        · simpa using detRow_spec hr0
        · simpa using detRow_spec hr1
    | succ j =>
      simp only [List.getD_cons_succ] at hk
      obtain ⟨hlt, hb⟩ := detFrom_sound mask n ks (rows.drop 2) (i + 1) hrest j
        (by rw [show i + 1 + j = i + (j + 1) by omega]; exact hm) hk
      refine ⟨by omega, fun b => ?_⟩
      obtain ⟨o, ho, hmo⟩ := hb b
      refine ⟨o, ?_, hmo⟩
      rw [Tile.Construction.Select.ReachTable.getD_drop_two] at ho
      rw [show 2 * (j + 1) + b.toNat = 2 * j + b.toNat + 2 by omega]
      exact ho

theorem det_sound {D : Data} {mask : Nat} (h : detCheck D mask = true) {s : Nat}
    (hm : mask.testBit s = true) (hk : 4 ≤ D.keyOf s) :
    s < D.n ∧ ∀ b : Bool, ∃ o, D.opts s b = [o] ∧ mask.testBit o.2 = true := by
  have hk' : 4 ≤ D.keyTable.getD s 0 := hk
  obtain ⟨hn, hb⟩ := detFrom_sound mask D.n D.keyTable D.optTable 0 h s
    (by simpa using hm) hk'
  exact ⟨by simpa using hn, fun b => by simpa [Data.opts] using hb b⟩

theorem pick_of_single {D : Data} {s : Nat} {b : Bool} {o : Bool × Nat}
    (h : D.opts s b = [o]) : D.pick s b false = o := by
  rw [pick_false, h]; rfl

theorem path_scan {D : Data} {mask : Nat} (h : detCheck D mask = true) {s t : Nat}
    {input out : List Bool} (p : OutputPath D s input out t) :
    mask.testBit s = true → D.tableScan s (lift input) = (t, out) ∧ mask.testBit t = true := by
  induction p with
  | nil s => exact fun hm => ⟨rfl, hm⟩
  | cons s b bs out t r hr hs hb hk _ ih =>
    intro hm
    obtain ⟨-, hdet⟩ := det_sound h hm hk
    obtain ⟨o, ho, hmo⟩ := hdet b
    have hro : (r.bp, r.t) = o := by
      have hmem := ((D.mem_rows r).mp hr).2
      rw [hs, hb, ho] at hmem
      simpa using hmem
    have hmt : mask.testBit r.t = true := by rw [← hro] at hmo; exact hmo
    obtain ⟨hscan, hmT⟩ := ih hmt
    refine ⟨?_, hmT⟩
    simp only [lift_cons, Data.tableScan, pick_of_single ho, ← hro, hscan]

theorem row_det {D : Data} {mask : Nat} (h : detCheck D mask = true) {s : Nat}
    (hm : mask.testBit s = true) (hk : 4 ≤ D.keyOf s) {r : Row} (hr : r ∈ D.rows)
    (hs : r.s = s) : (r.bp, r.t) = D.pick s r.b false := by
  obtain ⟨-, hdet⟩ := det_sound h hm hk
  obtain ⟨o, ho, -⟩ := hdet r.b
  have hmem := ((D.mem_rows r).mp hr).2
  rw [hs, ho] at hmem
  rw [pick_of_single ho]
  simpa using hmem

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Generic

end Tile.Construction.Passes.Out.PrefixEffect



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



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

-- source: Tile.Construction.Transport.TrunkTraces
section

set_option autoImplicit false

namespace Tile.Construction.Transport.TrunkTraces

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.PrefixEffect (SameMachine lift lift_cons lift_nil lift_append bitsF_eq_lift pick_false)

open Tile.Construction.Select.TraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin)

section Generic

variable {σ : Type} [DecidableEq σ]

end Generic

open Tile.Construction.Align.Chain (sideTable phaseT)

section Columns

variable {side : Fin 4} {odd : Bool} {D : Data}

theorem scanExit_output (hM : SameMachine (cbpData side odd) D) (start : Nat)
    (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (h : ScanRun D start word.bits)
    (hlen : 0 < word.bits.length) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (hkey : D.keyOf (D.tableScan start (lift word.bits)).1 = keyId key) :
    (scanExit hM start word h hlen key hkey).output = (D.tableScan start (lift word.bits)).2 :=
  (scanColumn_last hM start word.bits h ⟨word.bits.length - 1, by omega⟩ (by simp only; omega)).2

end Columns

section Root

variable (root : Root)

theorem phaseExit_trace (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).trace = phaseTrace root phase (phaseExit root phase).column := by
  dsimp only [phaseExit, scanExit, phaseTrace]

theorem phaseExit_column (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).column.val + 1 = (root.phaseWord phase.val).bits.length :=
  (phaseExit root phase).final

/-- The exit writes the next phase word. -/
theorem phaseExit_output (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).output = root.rawPhaseWord (phase.val + 1) := by
  rw [phaseExit, scanExit_output]
  exact (phase_facts root phase).1

theorem phaseExit_output_fup (phase : Fin (root.content.n + 1))
    (hlast : phase.val = root.content.n) :
    (phaseExit root phase).output = (root.fupWord 0).bits := by
  rw [phaseExit_output, hlast]
  rfl

end Root

end Tile.Construction.Transport.TrunkTraces



end

-- source: Tile.Construction.Return.KeyedReturnLinks
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

end Spell

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold NativeFrame.shift NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem parAt_succ : ∀ (p : Bool) (k : Nat),
    Tile.Construction.Passes.Fup.Stage.parAt p (k + 1) =
        !Tile.Construction.Passes.Fup.Stage.parAt p k
  | p, 0 => rfl
  | p, k + 1 => by
    show Tile.Construction.Passes.Fup.Stage.parAt (!p) (k + 1) =
        !Tile.Construction.Passes.Fup.Stage.parAt (!p) k
    exact parAt_succ (!p) k

theorem passParity_eq_parAt (p : Bool) :
    ∀ k : Nat, Tile.Construction.Align.PaceJ.passParity p k =
        Tile.Construction.Passes.Fup.Stage.parAt p (k + 1)
  | 0 => rfl
  | k + 1 => by
    rw [Tile.Construction.Align.PaceJ.passParity_succ, passParity_eq_parAt p k]
    exact (parAt_succ p (k + 1)).symm

/-- The first FUP pass has the parity opposite to the last dispatch phase. -/
theorem fupParity_zero (root : Root) :
    root.fupParity 0 = !root.phaseParity root.content.n := by
  show Tile.Construction.Passes.Fup.Stage.parAt root.parity (root.content.n + 2) = _
  rw [parAt_succ, Root.phaseParity, passParity_eq_parAt]

/-- The first entry of the first FUP station reading `1`: the LU `(-1,1,1)`. -/
theorem fup_first (p : Bool) :
    (Tile.Construction.Passes.Fup.Tables.stationTable 0 p true).head? =
      some ((-1), 1, 1, if p then 433 else 0) := by
  rw [Tile.Construction.Passes.Fup.Tables.stationTable_head 0 p true]
  cases p <;> rfl

theorem stationOrigin_zero {L : Type} (D : Tile.Construction.Passes.Driver.Driver 3 L) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.stationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

end Tile.Construction.Return.KeyedReturnLinks



end

-- source: Tile.Construction.Align.PaceDeterminism
section

set_option autoImplicit false

namespace Tile.Construction.Align.PaceDeterminism

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK)

open Tile.Construction.Align.Chain (sideTable)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root SourcePiece)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

/-- `alpaCheck` reads only `n`, the machine tables and the two header states of the table. -/
theorem alpaCheck_congr {T T' : BFTable} (hn : T.data.n = T'.data.n)
    (hk : T.data.keyTable = T'.data.keyTable) (ho : T.data.optTable = T'.data.optTable)
    (ha : T.alignStart = T'.alignStart) (hp : T.paceStart = T'.paceStart) :
    alpaCheck (recTree T.data) T = alpaCheck (recTree T'.data) T' := by
  unfold alpaCheck detAt detCheck recTree
  rw [hn, hk, ho, ha, hp]

theorem check_0e : alpaCheck (recTree BF.data) (sideTable 0 false) = true := by decide +kernel

/-- The parity-`o` table of each side has the machine tables and header states of the
parity-`e` table of that side. -/
theorem check_0o : alpaCheck (recTree BF0o.data) (sideTable 0 true) = true :=
  (alpaCheck_congr (T := sideTable 0 true) (T' := sideTable 0 false) rfl rfl rfl rfl rfl).trans
    check_0e

theorem check_1e : alpaCheck (recTree BF1e.data) (sideTable 1 false) = true := by decide +kernel

theorem check_1o : alpaCheck (recTree BF1o.data) (sideTable 1 true) = true :=
  (alpaCheck_congr (T := sideTable 1 true) (T' := sideTable 1 false) rfl rfl rfl rfl rfl).trans
    check_1e

theorem check_2e : alpaCheck (recTree BF2e.data) (sideTable 2 false) = true := by decide +kernel

theorem check_2o : alpaCheck (recTree BF2o.data) (sideTable 2 true) = true :=
  (alpaCheck_congr (T := sideTable 2 true) (T' := sideTable 2 false) rfl rfl rfl rfl rfl).trans
    check_2e

theorem check_3e : alpaCheck (recTree BF3e.data) (sideTable 3 false) = true := by decide +kernel

theorem check_3o : alpaCheck (recTree BF3o.data) (sideTable 3 true) = true :=
  (alpaCheck_congr (T := sideTable 3 true) (T' := sideTable 3 false) rfl rfl rfl rfl rfl).trans
    check_3e

theorem sideTable_alpa (side : Fin 4) (odd : Bool) :
    alpaCheck (recTree (sideTable side odd).data) (sideTable side odd) = true := by
  fin_cases side <;> cases odd
  exacts [check_0e, check_0o, check_1e, check_1o, check_2e, check_2o, check_3e, check_3o]

theorem detAt_spec {t : Tile.Checker.IndexTree.T Rec} {D : Data} {s : Nat}
    (h : detAt t D s = true) : ∃ mask : Nat, detCheck D mask = true ∧ mask.testBit s = true := by
  unfold detAt at h
  rw [Bool.and_eq_true] at h
  exact ⟨_, h.1, h.2⟩

theorem alpa_spec {t : Tile.Checker.IndexTree.T Rec} {T : BFTable} (h : alpaCheck t T = true) :
    detAt t T.data T.alignStart = true ∧ detAt t T.data T.paceStart = true := by
  unfold alpaCheck at h
  rw [Bool.and_eq_true] at h
  exact h

theorem phaseStart_cases (T : BFTable) (j i : Nat) :
    (T.phaseStart j i).val = T.alignStart ∨ (T.phaseStart j i).val = T.paceStart := by
  unfold BFTable.phaseStart
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every phase start of a root has a deterministic active closure. -/
theorem phaseStart_det (root : Root) (phase : Nat) :
    ∃ mask : Nat,
      detCheck (sideTable root.side (root.phaseParity phase)).data mask = true ∧
        mask.testBit (root.phaseStart phase) = true := by
  obtain ⟨ha, hp⟩ := alpa_spec (sideTable_alpa root.side (root.phaseParity phase))
  have e : root.phaseStart phase =
      ((sideTable root.side (root.phaseParity phase)).phaseStart root.chosen.val phase).val := rfl
  rw [e]
  rcases phaseStart_cases (sideTable root.side (root.phaseParity phase)) root.chosen.val phase
    with hs | hs
  · rw [hs]; exact detAt_spec ha
  · rw [hs]; exact detAt_spec hp

theorem row_ext {r r' : Row} (hs : r.s = r'.s) (hb : r.b = r'.b)
    (h : (r.bp, r.t) = (r'.bp, r'.t)) : r = r' := by
  cases r; cases r'
  simp only [Prod.mk.injEq] at h
  simp_all

/-- **Every installed column trace of a phase of a root has the canonical row.** -/
theorem column_row (root : Root) (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits c) :
    tr.row = (phaseTrace root phase c).row := by
  have hM := Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
      (root.phaseParity phase.val)
  obtain ⟨mask, hdet, hm⟩ := phaseStart_det root phase.val
  have p := hM.outputPath tr.path
  obtain ⟨hscan, hmT⟩ := path_scan hdet p hm
  have hrun := Tile.Construction.Transport.TrunkTraces.phase_run root phase
  have hdrop := Tile.Construction.Transport.TrunkTraces.scanRun_drop hrun c.val
  rw [List.drop_eq_getElem_cons c.isLt, hscan] at hdrop
  have hk : 4 ≤ (sideTable root.side (root.phaseParity phase.val)).data.keyOf tr.state :=
    hdrop.2.1
  have hr := hM.rows_eq ▸ tr.row_mem
  have hdet' := row_det hdet hmT hk hr tr.source_eq
  have hfst : (sideTable root.side (root.phaseParity phase.val)).data.tableScan
      (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val)) =
      (tr.state, tr.writtenPrefix) := hscan
  have hst : ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
      (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1 =
      tr.state := by rw [hfst]
  have hcs : (phaseTrace root phase c).row.s =
      ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
        (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1 := rfl
  have hcan : ((phaseTrace root phase c).row.bp, (phaseTrace root phase c).row.t) =
      (sideTable root.side (root.phaseParity phase.val)).data.pick
        ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
          (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1
        ((root.phaseWord phase.val).bits[c.val]'c.isLt) false := rfl
  apply row_ext
  · rw [hcs, hst]
    exact tr.source_eq
  · exact tr.read_eq
  · rw [hdet', hcan, hst, tr.read_eq]

/-- Every installed exit of a phase sits at the canonical final column. -/
theorem exit_column (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) :
    ex.column = (phaseExit root phase).column := by
  apply Fin.ext
  have h1 := ex.final
  have h2 := Tile.Construction.Transport.TrunkTraces.phaseExit_column root phase
  omega

/-- **Every installed exit of a phase has the canonical final row.** -/
theorem exit_row (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) :
    ex.trace.row = (phaseExit root phase).trace.row := by
  rw [column_row root phase ex.column ex.trace,
      Tile.Construction.Transport.TrunkTraces.phaseExit_trace,
    exit_column root phase ex]

end Tile.Construction.Align.PaceDeterminism



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem predCell_mem_Blk (s : AuthSource code hcode hseed) : s.predCell ∈ s.Blk :=
  List.mem_cons_self

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.BirthChain
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

namespace Tile.Construction.Tower.BirthChain

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A prior binding at `p` moves to a later occurrence `c` whose prior family extends `p`'s. -/
theorem selectedRootBindingPrior_mono {p c : history.NonseedOccurrence}
    {prev' : Prior history p} {prev : Prior history c}
    (hp : history.rank p < history.rank c)
    (hagree : ∀ c' (h : history.rank c' < history.rank p), prev' c' h = prev c' (lt_trans h hp))
    {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    (h : SelectedRootBindingPrior prev' root) : SelectedRootBindingPrior prev root := by
  obtain ⟨selected, terminal, role, final, lastChoice, hs, ht, hsel, hrs, hrt, rest⟩ := h
  refine ⟨selected, terminal, role, final, lastChoice, lt_trans hs hp, lt_trans ht hp, hsel,
    ?_, ?_, rest⟩
  · rw [← hagree selected hs]; exact hrs
  · rw [← hagree terminal ht]; exact hrt

end Tile.Construction.Tower.BirthChain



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

/-- **A station label of CBP is not in the FUP namespace**, in any frame. -/
theorem station_not_hu (d : Fin 4) (i : (Tile.Construction.Passes.Cbp.Elbow.cbp d).Index)
    (e : Direction 3)
    (l : Bool × Label) (h : (Tile.Construction.Passes.Cbp.Elbow.cbp d).gen i e = some l)
        (j : Fin 4) :
    ¬ HeadIn HU (Tile.Construction.Frames.Frozen.label j (spell d l)) := by
  have hlt := station_class_lt d i e l h
  unfold spell Tile.Construction.Frames.Frozen.label
  cases hs : nativeSpell? l.1 l.2 with
  | none =>
    obtain ⟨r, hr⟩ := sideSpell_invalid d l.2.1
    simp only [Option.getD_none]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)
  | some x =>
    obtain ⟨t, rfl⟩ := template_pre l.1 l.2 hlt x hs
    obtain ⟨r, hr⟩ := sideSpell_bf d t
    simp only [Option.getD_some]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)

/-- A quarter turn about the `z` axis fixes `+z`. -/
theorem symm_zp : ∀ (j : Fin 4) (e : Direction 3),
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e = zp → e = zp := by
  decide

/-- **A route label of CBP in the FUP namespace is the `fup` launch on `+z`.** -/
theorem route_hu (side : Fin 4) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SelectKeyedRoute.baseAllows side e s) (j : Fin 4)
    (hL : HeadIn HU (Tile.Construction.Frames.Frozen.label j s)) :
    e = zp ∧ ∃ parity, s = Tile.Construction.Family.SelectKeyedRoute.launchSpell side
        parity .fup := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  obtain ⟨parity, key, p, hpf, hl⟩ := h
  by_cases hp : p = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst hp
    have he : e = zp := hpf
    refine ⟨he, parity, ?_⟩
    cases key with
    | fup => exact hl.symm
    | align =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.al,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
    | pace =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.pa,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
    | bterm =>
      exfalso
      have hl' : s = "c43-r1-north[north17[base,lo[" ++
          (Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kLFT1.H,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp [String.append_assoc, htoString]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
  · exfalso
    have hl' : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
              [String.append_assoc, htoString]
    rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
    exact not_headIn_of_sep (by decide) hL

/-- **A CBP tile presents a FUP-namespace label only on `+z`, and only as the framed `kFUP.1`
route launch of its own side.** -/
theorem cbp_hu (side : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Inv.family (.cbp side)).stock) (e : Direction 3) (L : String)
    (h : t e = some L) (hL : HeadIn HU L) :
    e = zp ∧ ∃ parity, L = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e L h
  rcases hs with ⟨i', l, hl, rfl⟩ | hs
  · exact (station_not_hu side i' _ l hl _ hL).elim
  · obtain ⟨he, parity, rfl⟩ := route_hu side _ s hs _ hL
    exact ⟨symm_zp _ e he, parity, rfl⟩

end Tile.Construction.Passes.Cbp.FupFace



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Passes.Fup.Contact
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Contact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Fup.Check

open Tile.Construction.Family.FNs (HU HA)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows tileSet)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Passes.Fup.PieceGenerated.tileRows

theorem fupTile_apply (s : Fin 4) (k : Nat) (e : Direction 3) :
    fupTile s k e = ((rowTile k ((R s).symm e)).map (Tile.Construction.Passes.Fup.String.labelName
        s)).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
          s)) := by
  simp only [fupTile, R, Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply]

theorem R_symm_zm : ∀ s : Fin 4, (R s).symm ⟨2, .negative⟩ = ⟨2, .negative⟩ := by decide

theorem nth_eq {α : Type} : ∀ (l : List α) (k : Nat) (a : α) (h : k < l.length),
    nth l k a = l[k]
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, a, h => nth_eq xs k a (by simpa using h)

/-- **Every tile of the installed FUP family of side `s` is `fupTile s k` for a row `k < 7884`.** -/
theorem mem_fup_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fup s)).stock) : ∃ k, k < 7884 ∧ u = fupTile s k := by
  change u ∈ (Tile.Construction.Passes.Fup.String.family s).stock at hu
  rw [Tile.Construction.Passes.Fup.String.family, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Passes.Fup.String.sourceFamily, Tile.Construction.Family.Family.stock_map,
    Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
        Tile.Construction.Family.Family.stock_ofFinset] at hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hset, hex⟩ := Finset.mem_sdiff.mp ht0
  have hset' : t0 ∈ (tileRows.map TileRow.toPhysical).toFinset := hset
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hset')
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hr
  have hlen : tileRows.length = 7886 := Tile.Construction.Passes.Fup.PieceGenerated.tileRows_length
  have hk7 : k < 7884 := by
    by_contra hge
    apply hex
    change r.toPhysical ∈ ((tileRows.drop 7884).map TileRow.toPhysical).toFinset
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, ?_, rfl⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7884 ≤ k)
    refine List.mem_iff_getElem.mpr ⟨m, by rw [List.length_drop, hlen]; omega, ?_⟩
    rw [List.getElem_drop]
    exact hkr
  refine ⟨k, hk7, ?_⟩
  unfold fupTile rowTile
  rw [nth_eq tileRows k blank hk, hkr]

theorem sideText_pos : ∀ s : Fin 4, 0 < (Tile.Construction.Passes.Fup.String.sideText
    s).toList.length := by decide

theorem sideText_head_inj : ∀ s s' : Fin 4,
    (Tile.Construction.Passes.Fup.String.sideText s).toList[0]? =
        (Tile.Construction.Passes.Fup.String.sideText s').toList[0]? → s = s' := by
  decide

/-- Every FUP label is a ten-character head, the side digit, and a tail. -/
theorem labelName_split (s : Fin 4) (c : Fin 7888) :
    ∃ H r, Tile.Construction.Passes.Fup.String.labelName s c = H ++
        (Tile.Construction.Passes.Fup.String.sideText s ++ r) ∧
      (H = "c43-r1-FUP" ∨ H = "c43-r1-FAN") := by
  unfold Tile.Construction.Passes.Fup.String.labelName Tile.Construction.Passes.Fup.String.fanEven
      Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    Tile.Construction.Passes.Fup.String.fupPrefix
  split_ifs
  · exact ⟨"c43-r1-FAN", ":" ++ ("north[north17[base,lo[e,e:kFAN" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]")), by
          simp only [String.append_assoc], Or.inr rfl⟩
  · exact ⟨"c43-r1-FAN", ":" ++ ("north[north17[base,lo[o,o:kFAN" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]")), by
          simp only [String.append_assoc], Or.inr rfl⟩
  · exact ⟨"c43-r1-FUP", ":" ++ Tile.Construction.Passes.Fup.G4Spell.tailG c, by
      simp only [String.append_assoc],
      Or.inl rfl⟩

/-- Position 10 of a framed FUP label is the side digit. -/
theorem char10 (H r x : String) (hH : H.toList.length = 10) (s : Fin 4) :
    (H ++ (Tile.Construction.Passes.Fup.String.sideText s ++ r) ++ x).toList[10]? =
        (Tile.Construction.Passes.Fup.String.sideText s).toList[0]? := by
  simp only [String.toList_append, List.append_assoc]
  rw [List.getElem?_append_right (by omega), hH, Nat.sub_self,
    List.getElem?_append_left (sideText_pos s)]

theorem head_len {H : String} (h : H = "c43-r1-FUP" ∨ H = "c43-r1-FAN") : H.toList.length = 10 := by
  rcases h with rfl | rfl <;> decide

/-- **Framed FUP labels determine side and label.** -/
theorem fupLabel_inj (s s' : Fin 4) (c c' : Fin 7888)
    (h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame s')
        (Tile.Construction.Passes.Fup.String.labelName s' c') =
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame s)
          (Tile.Construction.Passes.Fup.String.labelName s c)) :
    s' = s ∧ c' = c := by
  obtain ⟨H, r, hHr, hH⟩ := labelName_split s c
  obtain ⟨H', r', hHr', hH'⟩ := labelName_split s' c'
  have hs : s' = s := by
    have h10 := congrArg (fun x : String => x.toList[10]?) h
    simp only [Tile.Construction.Frames.Frozen.label, hHr, hHr'] at h10
    rw [char10 _ _ _ (head_len hH'), char10 _ _ _ (head_len hH)] at h10
    exact sideText_head_inj _ _ h10
  subst hs
  exact ⟨rfl, Tile.Construction.Passes.Fup.String.labelName_injective s'
      (Tile.Construction.Frames.Frozen.label_injective _ h)⟩

theorem labelName_hu (s : Fin 4) (c : Fin 7888) (hc : ¬ (c.val = 7884 ∨ c.val = 7885))
    (j : Fin 4) : HeadIn HU (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Fup.String.labelName s c)) := by
  have hl : Tile.Construction.Passes.Fup.String.labelName s c = "c43-r1-FUP" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG c) := by
    unfold Tile.Construction.Passes.Fup.String.labelName
        Tile.Construction.Passes.Fup.String.fupPrefix
    rw [if_neg (fun h => hc (Or.inl h)), if_neg (fun h => hc (Or.inr h))]
    simp only [String.append_assoc]
  refine ⟨"c43-r1-FUP", List.Mem.head _, ?_⟩
  rw [Tile.Construction.Frames.Frozen.label, hl, String.append_assoc, String.toList_append]
  exact List.prefix_append _ _

/-- The two CBP `kFUP.1` launches are the FUP labels `434` (even route) and `3` (odd). -/
theorem launch_eq : ∀ side : Fin 4,
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .fup =
        Tile.Construction.Passes.Fup.String.labelName side ⟨434, by decide⟩ ∧
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side true .fup =
        Tile.Construction.Passes.Fup.String.labelName side ⟨3, by decide⟩ := by
  decide

theorem cbpFrame_eq : ∀ s : Fin 4, Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex s =
    Tile.Construction.Passes.Fup.String.outerFrame s := by
  decide

/-- The masks of the two `kFUP.1` labels have the `+z` bit. -/
theorem mask_4578 : bit (maskOf 3) 5 = true := by decide +kernel

theorem mask_4613 : bit (maskOf 434) 5 = true := by decide +kernel

theorem oppIdx_4 : oppIdx 4 = 5 := by decide

attribute [local irreducible] E N starInventory

end Tile.Construction.Passes.Fup.Contact



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Passes.Cbp.FupLaunch
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FupLaunch

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Fup.Check

open Tile.Construction.Passes.Fup.Contact

open Tile.Construction.Family.FNs (HU)

open Tile.Construction.Passes.Delay.DepositRepairStock

/-- The two faces of the source cell `head 50`. -/
theorem head50_faces : ∀ d : Direction 3,
    Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50) d =
      if d = zm then some (.headEdge 49) else if d = zp then some .launch else none := by
  decide

theorem σ_symm_zp : ∀ side : Fin 4, (σ side).symm zp = zp := by decide

theorem σ_symm_eq_zm : ∀ (side : Fin 4) (e : Direction 3), (σ side).symm e = zm → e = zm := by
  decide

theorem σ_symm_eq_zp : ∀ (side : Fin 4) (e : Direction 3), (σ side).symm e = zp → e = zp := by
  decide

theorem launchTile_apply (side : Fin 4) (parity : Bool) (e : Direction 3) :
    launchTile side parity e =
      ((Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50) ((σ side).symm e)).map
        (Tile.Construction.Family.SelectKeyedRoute.spell side parity .fup)).map
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)) := rfl

theorem R_zm : ∀ s : Fin 4, R s zm = zm := by decide

/-- The launch face carries the framed `kFUP.1` launch spelling. -/
theorem launchTile_zp (side : Fin 4) (parity : Bool) :
    launchTile side parity zp = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup)) := by
  rw [launchTile_apply, σ_symm_zp, head50_faces, if_neg (show zp ≠ zm by decide), if_pos rfl]
  rfl

theorem launchSpell_eq (side : Fin 4) (parity : Bool) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup =
      Tile.Construction.Passes.Fup.String.labelName side (launchCode parity) := by
  cases parity
  · exact (launch_eq side).1
  · exact (launch_eq side).2

theorem launchCode_mask (parity : Bool) : bit (maskOf (launchCode parity).val) 5 = true := by
  cases parity
  · exact mask_4613
  · exact mask_4578

theorem launchCode_not_fan (parity : Bool) :
    ¬ ((launchCode parity).val = 7884 ∨ (launchCode parity).val = 7885) := by
  cases parity <;> decide

attribute [local irreducible] E N starInventory

/-- **Whole-U* contact of the CBP `kFUP.1` launch tile.**  A positive bond of
`launchTile side parity` with a U* tile across `e` is its input face `-z`, or the partner is
the FUP row `fupTile side k'` (`k' < 7884`) whose assigned input face is `-z`. -/
theorem launch_positive_contact (side : Fin 4) (parity : Bool)
    (tile : PhysicalTile 3 String) (e : Direction 3) (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (launchTile side parity) tile e) :
    (e = zm ∧ ∃ label : String, launchTile side parity zm = some label ∧
        tile zm.opposite = some label) ∨
      (∃ k', k' < 7884 ∧ predOf k' = some zm ∧ tile = fupTile side k' ∧
        e.opposite = R side zm) := by
  obtain ⟨label, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have hX' := hX
  rw [launchTile_apply, head50_faces] at hX'
  by_cases hzm : (σ side).symm e = zm
  · have he := σ_symm_eq_zm side e hzm
    subst he
    exact Or.inl ⟨rfl, label, hX, hT⟩
  rw [if_neg hzm] at hX'
  by_cases hzp : (σ side).symm e = zp
  swap
  · rw [if_neg hzp] at hX'
    exact absurd hX' (by simp)
  have he := σ_symm_eq_zp side e hzp
  subst he
  rw [launchTile_zp] at hX
  have hL := (Option.some.inj hX).symm
  subst hL
  have hz : zp.opposite = zm := rfl
  rw [hz] at hT
  have hfr := cbpFrame_eq side
  have hHU : HeadIn HU (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup)) := by
    rw [launchSpell_eq]
    exact labelName_hu side _ (launchCode_not_fan parity) _
  rcases Tile.Construction.Family.FNs.fupNs_owner tile ht _ _ hT hHU with ⟨s', hs'⟩ | ⟨s', hs'⟩
  · obtain ⟨k', hk', rfl⟩ := mem_fup_stock s' tile hs'
    rw [fupTile_apply, R_symm_zm] at hT
    obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp hT
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [launchSpell_eq, hfr] at hxl
    obtain ⟨hs, hcc⟩ := fupLabel_inj side s' (launchCode parity) c' hxl
    subst hs
    subst hcc
    refine Or.inr ⟨k', hk', ?_, rfl, ?_⟩
    · obtain ⟨p, hp, hmask⟩ := out_mask Tile.Construction.Passes.Fup.CheckRun.fupCheck_true k' hk'
      by_cases hpz : zm = p
      · rw [hp, hpz]
      · exfalso
        have hb := hmask zm (launchCode parity) hc' hpz
        have hpf := pair_free Tile.Construction.Passes.Fup.CheckRun.fupCheck_true
            (launchCode parity).val
          (launchCode parity).isLt 4 (by decide)
        rw [oppIdx_4] at hpf
        exact hpf ⟨hb, launchCode_mask parity⟩
    · exact (R_zm _).symm
  · exfalso
    obtain ⟨hz', -⟩ := Tile.Construction.Passes.Cbp.FupFace.cbp_hu s' tile hs' _ _ hT hHU
    exact absurd hz' (by decide)

end Tile.Construction.Passes.Cbp.FupLaunch



end

-- source: Tile.Construction.Tower.BirthStep
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace Tile.Construction.Tower.BirthStep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BirthChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

export Tile.Construction.Tower.BirthChain (EdgeData)

/-- **B5 along a `dispatch` edge**: the parent's prior binding, moved up. -/
theorem dispatch_root {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    {c : history.NonseedOccurrence} (hc : history.rank c = n)
    (parent : history.NonseedOccurrence) (hp : history.rank parent < history.rank c)
    (before after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hbefore : (prevOf T c hc parent hp).source = .dispatch before)
    (hedge : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor before after) :
    SelectedRootBindingPrior (prevOf T c hc) after.source.root := by
  have hdata := T.2 parent (hc ▸ hp)
  have hb : (T.1 parent (hc ▸ hp)).source = .dispatch before := hbefore
  have hbind := hdata.1 before hb
  rw [← Tile.Construction.Dispatch.Anchor.root_of_successor hedge]
  exact selectedRootBindingPrior_mono hp (fun _ _ => rfl) hbind

end Tile.Construction.Tower.BirthStep



end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

/-- At a newly registered dispatch occurrence with no choice, the only nontrivial reference
field is its own birth ref. -/
theorem dispatch_none_bound (d : DispatchOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.ChoiceBinding, hs,
          hnone]
  · intro ref h
    rw [hnone] at h
    cases h

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Receiver

end

end Tile.Construction.Select.InteriorLift



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



end

-- source: Tile.Construction.Dispatch.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId Occurrence SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The original option path retains the exact deterministic written prefix. -/
theorem phase_prefix (root : Root) (ph : Fin (root.content.n + 1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col) :
    tr.writtenPrefix = (Tile.Construction.Transport.TrunkTraces.phaseTrace root ph
        col).writtenPrefix := by
  have hM := Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
      (root.phaseParity ph.val)
  obtain ⟨mask, hdet, hm⟩ := Tile.Construction.Align.PaceDeterminism.phaseStart_det root ph.val
  have hp := hM.outputPath tr.path
  have hscan := (Tile.Construction.Passes.Out.PrefixEffect.path_scan hdet hp hm).1
  exact (congrArg Prod.snd hscan).symm

/-- The unchanged source body ends with its original two full head cells. -/
theorem phase_body_suffix (m : Nat) :
    ∃ front : List (PhysicalMove 3 Port), bodyM m = front ++
      [(Tile.Checker.TreeStock.pos (-1) 18 (-1), sourceFaces (.head 49)),
       (Tile.Checker.TreeStock.pos (-1) 18 0, sourceFaces (.head 50))] := by
  have hh : Tile.Construction.Passes.Out.BtermLiftJ.headPiece =
      Tile.Construction.Passes.Out.BtermLiftJ.headPiece.take 49 ++
      [(((0, 18, -1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt),
          Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 49)),
       (((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt),
           Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 50))] := rfl
  refine ⟨Tile.Construction.Passes.Out.BtermLiftJ.tailPiece.map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (sh (m+1))) ++
    ((Tile.Construction.Passes.Out.BtermLiftJ.segPiece .first).map
        (Tile.Construction.Passes.Out.BtermLiftJ.toMove (sh (m+1))) ++
      (Tile.Construction.Passes.Out.BtermLiftJ.segsM m ++
          (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.take 49).map
        (Tile.Construction.Passes.Out.BtermLiftJ.toMove (sh 0)))), ?_⟩
  unfold bodyM
  rw [hh, List.map_append]
  simp only [List.map_cons, List.map_nil, List.append_assoc]
  rfl

/-- Map the unchanged full head suffix through the actual exit spelling. -/
theorem return_suffix {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4}
    {odd : Bool} {start : Nat} (ex : CbpExit word side odd start) :
    ∃ front : List Tile.Construction.Passes.Out.OutgoingSource.StringMove, ex.returnMoves = front ++
      [(Tile.Checker.TreeStock.pos (-1) 18 (-1),
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (GlueLift.liftTile (spell side odd ex.key) (sourceFaces (.head 49)))),
       (Tile.Checker.TreeStock.pos (-1) 18 0,
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (GlueLift.liftTile (spell side odd ex.key) (sourceFaces (.head 50))))] := by
  obtain ⟨front, hf⟩ := phase_body_suffix (word.bits.length - 1)
  refine ⟨front.map (fun m => (m.1, Tile.Construction.Frames.Frozen.tile
                                  (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (GlueLift.liftTile (spell side odd ex.key) m.2))), ?_⟩
  rw [CbpExit.returnMoves, hf, List.map_append]
  rfl

theorem last_pair {α : Type} (l pre : List α) (a b : α)
    (he : l = pre ++ [a,b]) (i : Fin l.length) (last : i.val + 1 = l.length) :
    0 < i.val ∧ l.get i = b ∧
      l.get ⟨i.val - 1, by have := i.isLt; omega⟩ = a := by
  have hlen : l.length = pre.length + 2 := by simp only [he, List.length_append,
    List.length_cons, List.length_nil]
  have hi : i.val = pre.length + 1 := by omega
  have hread (j : Nat) : l[j]? = (pre ++ [a,b])[j]? :=
    congrArg (fun xs : List α => xs[j]?) he
  have hfirst : l[i.val - 1]? = some a := by
    rw [hread (i.val-1), List.getElem?_append_right (by omega)]
    have hz : i.val - 1 - pre.length = 0 := by omega
    rw [hz]
    rfl
  have hsecond : l[i.val]? = some b := by
    rw [hread i.val, List.getElem?_append_right (by omega)]
    have hz : i.val - pre.length = 1 := by omega
    rw [hz]
    rfl
  rw [List.getElem?_eq_getElem i.isLt] at hsecond
  rw [List.getElem?_eq_getElem (by omega)] at hfirst
  exact ⟨by omega, Option.some.inj hsecond, Option.some.inj hfirst⟩

/-- Original indexed terminal return node and its actual source predecessor. -/
theorem return_endpoint (root : Root) (ph : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (d : Occurrence) (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val + 1 = d.source.moves.length) :
    d.position = (root.phaseFrame ph.val).place (Tile.Checker.TreeStock.pos (-1) 18 0) ∧
    d.tile = Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        root.side)
      (GlueLift.liftTile (spell root.side (root.phaseParity ph.val) ex.key)
        (sourceFaces (.head 50))) ∧
    d.predecessorPosition =
      (root.phaseFrame ph.val).place (Tile.Checker.TreeStock.pos (-1) 18 (-1)) := by
  obtain ⟨dr, dp, ds, i, dc, hdc⟩ := d
  dsimp only at source
  subst ds
  obtain ⟨front, hf⟩ := return_suffix ex
  have hi := last_pair ex.returnMoves front _ _ hf i last
  refine ⟨?_, ?_, ?_⟩
  · change (root.phaseFrame ph.val).place (ex.returnMoves.get i).1 = _
    rw [hi.2.1]
  · change (ex.returnMoves.get i).2 = _
    rw [hi.2.1]
  · change (root.phaseFrame ph.val).place
      (if h : i.val = 0 then _ else (ex.returnMoves[i.val-1]'(by have := i.isLt; omega)).1) = _
    rw [dif_neg (show i.val ≠ 0 by omega)]
    change (root.phaseFrame ph.val).place
      (ex.returnMoves.get ⟨i.val-1, by have := i.isLt; omega⟩).1 = _
    rw [hi.2.2]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- Reuse the already checked original receiver index. These are two
lookups in its existing bucket array, with no new stock scan. -/
theorem fup_launch_bucket (p : Bool) :
    indexBucket Tile.Construction.Passes.Fup.PieceGenerated.portZmRows
      (Tile.Construction.Passes.Fup.PieceGenerated.faceCode
        (some (Tile.Construction.Passes.Cbp.FupLaunch.launchCode p))) =
      #[if p then 0 else 433] := by
  cases p
  · exact Tile.Construction.Passes.Fup.FanTables.zm_bucket_lu .odd
  · exact Tile.Construction.Passes.Fup.FanTables.zm_bucket_lu .even

theorem fup_launch_receiver (side : Fin 4) (parity : Bool)
    (t : PhysicalTile 3 String) (e : Direction 3)
    (stock : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Cbp.FupLaunch.launchTile side parity) t e)
    (not_input : e ≠ Tile.Construction.Family.SelectKeyedRoute.zm) :
    e = Tile.Construction.Family.SelectKeyedRoute.zp ∧
      t = Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile side
        (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
            (if parity then 0 else 433)) := by
  rcases Tile.Construction.Passes.Cbp.FupLaunch.launch_positive_contact side parity t e stock
      positive with
    hin | ⟨k, hk, _, ht, he⟩
  · exact False.elim (not_input hin.1)
  have he' : e = Tile.Construction.Family.SelectKeyedRoute.zp := by
    rw [Tile.Construction.Passes.Cbp.FupLaunch.R_zm] at he
    have hh := congrArg Direction.opposite he
    simpa only
        [Direction.opposite_opposite, show Tile.Construction.Passes.Cbp.FupLaunch.zm.opposite =
        Tile.Construction.Family.SelectKeyedRoute.zp from by decide] using hh
  refine ⟨he', ?_⟩
  obtain ⟨label, hp, hc⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  rw [he', Tile.Construction.Passes.Cbp.FupLaunch.launchTile_zp] at hp
  have hl := Option.some.inj hp
  rw [he', ht, ← hl, show Tile.Construction.Family.SelectKeyedRoute.zp.opposite =
      Tile.Construction.Family.SelectKeyedRoute.zm from by decide,
      Tile.Construction.Passes.Fup.Contact.fupTile_apply,
    Tile.Construction.Passes.Fup.Contact.R_symm_zm] at hc
  obtain ⟨a, ha, hb⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨c, hrow, hname⟩ := Option.map_eq_some_iff.mp ha
  rw [Tile.Construction.Passes.Cbp.FupLaunch.launchSpell_eq,
      Tile.Construction.Passes.Fup.Contact.cbpFrame_eq] at hb
  rw [← hname] at hb
  have hlabel : c = Tile.Construction.Passes.Cbp.FupLaunch.launchCode parity :=
    (Tile.Construction.Passes.Fup.Contact.fupLabel_inj side side _ _ hb).2
  rw [hlabel] at hrow
  have hklen : k < Tile.Construction.Passes.Fup.PieceGenerated.tileRows.length := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.tileRows_length]
    change k < 7886
    omega
  have hsame : Tile.Construction.Passes.Fup.Check.rowTile k =
      Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt k := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt_eq_get k hklen]
    unfold Tile.Construction.Passes.Fup.Check.rowTile
    rw [Tile.Construction.Passes.Fup.Contact.nth_eq _ k _ hklen]
  rw [hsame] at hrow
  have hmem : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt k ∈
      Tile.Construction.Passes.Fup.PieceGenerated.portFiber
        (Tile.Construction.Family.SelectKeyedRoute.zm, some
            (Tile.Construction.Passes.Cbp.FupLaunch.launchCode parity)) := by
    rw [← Tile.Construction.Passes.Fup.PieceGenerated.portIndex_lookup,
      PortIndex.mem_lookup_iff Tile.Construction.Passes.Fup.PieceGenerated.portIndex
          Tile.Construction.Passes.Fup.PieceGenerated.tileSet
          Tile.Construction.Passes.Fup.PieceGenerated.portIndex_check]
    exact ⟨Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt_mem k
        (by change k < 7886; omega), hrow⟩
  change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt k ∈
    ((indexBucket (Tile.Construction.Passes.Fup.PieceGenerated.directionRows
        Tile.Construction.Family.SelectKeyedRoute.zm)
      (Tile.Construction.Passes.Fup.PieceGenerated.faceCode
          (some (Tile.Construction.Passes.Cbp.FupLaunch.launchCode parity)))).toList.map
        Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt).toFinset at hmem
  have hdirs : Tile.Construction.Passes.Fup.PieceGenerated.directionRows
      Tile.Construction.Family.SelectKeyedRoute.zm =
      Tile.Construction.Passes.Fup.PieceGenerated.portZmRows := by
    simp only [Tile.Construction.Passes.Fup.PieceGenerated.directionRows_eq,
        Tile.Construction.Passes.Fup.PieceGenerated.portZmRows,
      Tile.Construction.Passes.Fup.PieceGenerated.zm, Tile.Construction.Family.SelectKeyedRoute.zm]
  rw [hdirs, fup_launch_bucket] at hmem
  have htile : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt k =
      Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt (if parity then 0 else 433) := by
    simpa using hmem
  rw [ht]
  change Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile side
      (Tile.Construction.Passes.Fup.Check.rowTile k) = _
  rw [hsame, htile]

theorem phase_output_fup (root : Root) (ph : Fin (root.content.n+1))
    (final : ph.val = root.content.n)
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) : ex.output = (root.fupWord 0).bits := by
  have hout : ex.output = (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).output := by
    change ex.trace.writtenPrefix ++ [ex.trace.row.bp] =
      (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).trace.writtenPrefix ++
        [(Tile.Construction.Transport.TrunkTraces.phaseExit root ph).trace.row.bp]
    rw [phase_prefix root ph ex.column ex.trace,
      Tile.Construction.Align.PaceDeterminism.exit_row root ph ex,
      Tile.Construction.Align.PaceDeterminism.exit_column root ph ex,
      Tile.Construction.Transport.TrunkTraces.phaseExit_trace]
  exact hout.trans (Tile.Construction.Transport.TrunkTraces.phaseExit_output_fup root ph final)

/-- The complete first source move, before any birth contact is inspected. -/
theorem fup_entry (root : Root) (ref parent : EntryRef) :
    ∃ (col : Fin (root.fupWord 0).bits.length) (a : Occurrence),
      col.val = 0 ∧ a.ref = ref ∧ a.parent = parent ∧
      a.source = .fupStation root 0 col ∧ a.index.val = 0 ∧ a.choice = none ∧
      (a.position,a.tile) =
        ((root.fupFrame 0).place (Tile.Checker.TreeStock.pos (-1) 1 1),
          Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile root.side
            (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
                (if root.fupParity 0 then 433 else 0))) ∧
      a.predecessorPosition = (root.fupFrame 0).place (Tile.Checker.TreeStock.pos (-1) 1 0) ∧
      a.inputFace = Tile.Construction.Family.SelectKeyedRoute.zm := by
  have hpos : 0 < (root.fupWord 0).bits.length :=
    Tile.Construction.Transport.TrunkTraces.phaseWord_pos root (root.content.n+1)
  let col : Fin (root.fupWord 0).bits.length := ⟨0,hpos⟩
  have hb : (root.fupWord 0).bits[0]'hpos = true := by rfl
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp
    (Tile.Construction.Return.KeyedReturnLinks.fup_first (root.fupParity 0))
  have hlist : (SourcePiece.fupStation root 0 col).moves =
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile root.side
          (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
              (if root.fupParity 0 then 433 else 0))) ::
        (Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves root.side 0 rest) := by
    simp only [SourcePiece.moves, show col.val = 0 from rfl,
      Tile.Construction.Return.KeyedReturnLinks.stationOrigin_zero]
    rw [hb,hrest]
    have hz : Position.translate (0 : Position 3)
        (Tile.Construction.Passes.Fup.PieceGenerated.cellPos ((-1),1,1)) =
            Tile.Checker.TreeStock.pos (-1) 1 1 := by
      funext axis
      fin_cases axis <;> norm_num
                          [Position.translate,Tile.Construction.Passes.Fup.PieceGenerated.cellPos,
          Tile.Construction.Passes.Fup.PieceGenerated.pos,Tile.Checker.TreeStock.pos]
    change (Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.cellPos ((-1),1,1)),
        _) ::
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves root.side 0 rest = _
    rw [hz]
    rfl
  have hlen : 0 < (SourcePiece.fupStation root 0 col).moves.length := by
      rw [hlist]; exact Nat.zero_lt_succ _
  let a : Occurrence := ⟨ref,parent,.fupStation root 0 col,⟨0,hlen⟩,none,rfl⟩
  have hm : a.localMove =
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile root.side
          (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
              (if root.fupParity 0 then 433 else 0))) := by
    change (SourcePiece.fupStation root 0 col).moves[0]'hlen = _
    rw [List.getElem_eq_iff, hlist]
    rfl
  have hpred : a.predecessorLocal = Tile.Checker.TreeStock.pos (-1) 1 0 := by
    change Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin _ _ 0) _ =
        _
    rw [Tile.Construction.Return.KeyedReturnLinks.stationOrigin_zero]
    exact zero_add _
  refine ⟨col,a,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · change ((root.fupFrame 0).place a.localMove.1,a.localMove.2) = _
    rw [hm]
  · change (root.fupFrame 0).place a.predecessorLocal = _
    rw [hpred]
  · change (root.fupFrame 0).direction (Tile.Construction.Select.Select.routeDirection a.localMove.1
      a.predecessorLocal) = _
    rw [hm,hpred]
    change (root.fupFrame 0).direction Tile.Construction.Family.SelectKeyedRoute.zm = _
    have hv : ∀ j : Fin 4, turnJ j Tile.Construction.Family.SelectKeyedRoute.zm =
        Tile.Construction.Family.SelectKeyedRoute.zm := by decide
    exact hv _

theorem fup_frame_place (root : Root) (ph : Fin (root.content.n+1))
    (final : ph.val = root.content.n) (q : Position 3) :
    (root.fupFrame 0).place q = (root.phaseFrame ph.val).place
      (Position.translate (Tile.Checker.TreeStock.pos 0 17 0) q) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupFrame,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupFirstFrame,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame,
    Tile.Construction.Return.KeyedReturnLinks.shift_place]
  congr 1
  funext axis
  fin_cases axis <;>
    simp [Position.translate, Tile.Checker.TreeStock.pos, Tile.Construction.Passes.Fup.Stage.ofsAt,
        final, Matrix.vecHead, Matrix.vecTail] <;> omega

/-- The terminal dispatch phase produces the actual first FUP full node.
The matching word, flipped parity, tile and occupied input are all derived. -/
theorem raw_dispatch_fup_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val+1 = d.source.moves.length) (final : ph.val = root.content.n) :
    ∃ a : Occurrence, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor d a ∧
      a.ref = .birth (history.rank c) ∧ a.parent = d.ref ∧ a.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) = (a.position,a.tile) := by
  obtain ⟨col,a,hcol,href,hparent,hsrc,hi,hnone,hnode,hpred,hinput⟩ :=
    fup_entry root (.birth (history.rank c)) d.ref
  have hkey : ex.key = .fup := by
    rw [key]
    have hh := root.chosen.isLt
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseKey,final]
    split_ifs <;> first | rfl | omega
  have old := return_endpoint root ph ex key d source last
  have htile : d.tile = Tile.Construction.Passes.Cbp.FupLaunch.launchTile root.side
      (root.phaseParity ph.val) := by
    rw [old.2.1,hkey]
    rfl
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc p hp hpar
  rw [hs] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr d.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile
      (history.placement c).tile e at positive
  have inputBack : nbr d.position Tile.Construction.Family.SelectKeyedRoute.zm =
      d.predecessorPosition := by
    rw [old.1,old.2.2]
    have hd : turnJ (root.phaseFrame ph.val).turn Tile.Construction.Family.SelectKeyedRoute.zm =
        Tile.Construction.Family.SelectKeyedRoute.zm := by
      have hh : ∀ j : Fin 4, turnJ j Tile.Construction.Family.SelectKeyedRoute.zm =
          Tile.Construction.Family.SelectKeyedRoute.zm := by decide
      exact hh _
    rw [← hd,place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have notin : e ≠ Tile.Construction.Family.SelectKeyedRoute.zm := by
    intro he
    apply fresh
    rw [position,he,inputBack]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.dispatch d : AuthSource code hcode hseed)
  have poslaunch := positive
  rw [htile] at poslaunch
  obtain ⟨he,ht⟩ := fup_launch_receiver root.side (root.phaseParity ph.val)
    (history.placement c).tile e stock poslaunch notin
  have hparity : (if root.phaseParity ph.val then 0 else 433) =
      (if root.fupParity 0 then 433 else 0) := by
    rw [Tile.Construction.Return.KeyedReturnLinks.fupParity_zero,← congrArg root.phaseParity final]
    cases root.phaseParity ph.val <;> rfl
  rw [hparity] at ht
  have hapos : a.position = (root.phaseFrame ph.val).place
      (Tile.Checker.TreeStock.pos (-1) 18 1) := by
    have hh : a.position = (root.fupFrame 0).place (Tile.Checker.TreeStock.pos (-1) 1 1) :=
        congrArg Prod.fst hnode
    rw [hh,fup_frame_place root ph final]
    congr 1
    funext axis
    fin_cases axis <;> norm_num [Position.translate,Tile.Checker.TreeStock.pos]
  have hapred : a.predecessorPosition = d.position := by
    rw [hpred,fup_frame_place root ph final,old.1]
    congr 1
    funext axis
    fin_cases axis <;> norm_num [Position.translate,Tile.Checker.TreeStock.pos]
  have actualPosition : (history.placement c).position = a.position := by
    rw [position,he,old.1,hapos]
    have hd : turnJ (root.phaseFrame ph.val).turn Tile.Construction.Family.SelectKeyedRoute.zp =
        Tile.Construction.Family.SelectKeyedRoute.zp := by
      have hh : ∀ j : Fin 4, turnJ j Tile.Construction.Family.SelectKeyedRoute.zp =
          Tile.Construction.Family.SelectKeyedRoute.zp := by decide
      exact hh _
    rw [← hd,place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have actualTile : (history.placement c).tile = a.tile := ht.trans (congrArg Prod.snd hnode).symm
  have hadj : nbr a.position a.inputFace = d.position := by
    rw [hinput,hapos,old.1]
    have hd : turnJ (root.phaseFrame ph.val).turn Tile.Construction.Family.SelectKeyedRoute.zm =
        Tile.Construction.Family.SelectKeyedRoute.zm := by
      have hh : ∀ j : Fin 4, turnJ j Tile.Construction.Family.SelectKeyedRoute.zm =
          Tile.Construction.Family.SelectKeyedRoute.zm := by decide
      exact hh _
    rw [← hd,place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  obtain ⟨g,hpface,hcface⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  change d.tile e = some g at hpface
  change (history.placement c).tile e.opposite = some g at hcface
  have hsucc : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor d a := by
    refine ⟨?_,hparent,hapred.symm,hadj,g,?_,?_⟩
    · apply Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph.join d a
      · rw [source,hsrc]
        exact .cbpFup root ph final ex key (phase_output_fup root ph final ex) col hcol
      · exact last
      · exact hi
      · rw [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice,source,hsrc]
        exact hnone
    · rw [hinput,← actualTile]
      simpa only [he, show Tile.Construction.Family.SelectKeyedRoute.zp.opposite =
          Tile.Construction.Family.SelectKeyedRoute.zm from by decide] using hcface
    · rw [hinput]
      simpa only [he, show Tile.Construction.Family.SelectKeyedRoute.zm.opposite =
          Tile.Construction.Family.SelectKeyedRoute.zp from by decide] using hpface
  exact ⟨a,hsucc,href,hparent,hnone,Prod.ext actualPosition actualTile⟩

theorem raw_dispatch_fup_admitted_proof (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val+1 = d.source.moves.length) (final : ph.val = root.content.n) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨a,succ,href,hparent,hnone,node⟩ :=
    raw_dispatch_fup_node T c hc p hp hpar d hs root ph ex key source last final
  have hdref := (prevOf T c hc p hp).choice_bound
  rw [hs] at hdref
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.dispatch a) node.symm
    (dispatch_none_bound a c href hnone) trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact hparent.trans hdref.1
  · rw [hs]
    exact AuthSourceEdge.dispatch d a succ
  · intro d' h'
    cases h'
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc p hp d a hs succ

end

end Tile.Construction.Dispatch.ReturnRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Dispatch in
open Tile.Construction.Dispatch.ReturnRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Tower.EntryAncestry in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId Occurrence SourcePiece) in
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell) in
open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Return.KeyedReturnContact (placeMove) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {n : Nat} (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c) (hpar : (raw.parent c).atom.ref = .birth (history.rank p)) (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d) (root : Root) (ph : Fin (root.content.n+1)) (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val) (source : d.source = .cbpReturn root ph ex key) (last : d.index.val+1 = d.source.moves.length) (final : ph.val = root.content.n),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_fup_admitted_proof
end
