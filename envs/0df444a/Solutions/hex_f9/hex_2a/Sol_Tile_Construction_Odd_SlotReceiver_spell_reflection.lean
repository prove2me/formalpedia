-- Prove2me | solution 1 for Tile.Construction.Odd.SlotReceiver.spell_reflection
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:14:12.482907+00:00
-- url     : https://prove2.me/submissions/56ae96b2-1938-466b-9fb7-7dea1e9dfe35

import Definitions.hex_94.hex_3f.Def_Tile_Construction_Labels_LabelOwnershipR1Gates_grp
import Theorems.hex_eb.hex_d6.Thm_Tile_Construction_Odd_SlotReceiver_Grammar_Form_entry_ok
import Theorems.hex_f9.hex_cc.Thm_Tile_Construction_Odd_SlotReceiver_Grammar_original_lookup
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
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
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.List.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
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
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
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
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Mathlib.Computability.Partrec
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
import Mathlib.Data.Nat.Nth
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

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

/-- A prefix admitting no start, followed by a string avoiding the first byte. -/
theorem noStartIn_append {p q pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoStartIn p pat) (hq : NoByte (pat.toByteArray[0]'h0) q) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_right (by omega)]
    intro he
    exact hq _ _ (by simpa using Option.some.inj he)

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- **Exactly one match.** If no match of `pat` starts in `A` or in `B`, then
`(A ++ (pat ++ B)).replace pat r = A ++ (r ++ B)`. -/
theorem replace_one (A pat B r : String) (hpat : pat ≠ "")
    (hA0 : 0 < A.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize)
    (hA : NoStartIn A pat) (hB : NoStartIn B pat) :
    (A ++ (pat ++ B)).replace pat r = A ++ (r ++ B) := by
  let s := (A ++ (pat ++ B)).toSlice
  have he : s.copy = A ++ (pat ++ B) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ B := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < A.utf8ByteSize
    exact hA0
  have hpost : finish < s.endPos := by
    change (A ++ pat).utf8ByteSize < (A ++ (pat ++ B)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ B).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (A ++ pat).toByteArray ++ B.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ B).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq hqe
    have hqi : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hqe' : q.offset.byteIdx < (A ++ pat).toByteArray.size + B.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ (pat ++ B)).utf8ByteSize := hqe
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s B _ hB _ q hqi hqe'
    intro i hi
    rw [key1, getElem?_pos ((A ++ pat).toByteArray ++ B.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos B.toByteArray i hi, ByteArray.getElem_append_right (by omega)]
    congr 2
    omega
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (A ++ (pat ++ B)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq]

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

/-- A station name carries no `{`, `B` or `F` byte. -/
theorem stateText_noByte (s : StateName) :
    NoByte 123 s.text ∧ NoByte 66 s.text ∧ NoByte 70 s.text := by
  cases s with
  | q n =>
    exact ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
      NoByte.append (by decide) (noByte_toString 66 (by decide) n),
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)⟩
  | sel | al | pa | out => exact ⟨by decide, by decide, by decide⟩

/-- `Tile.Construction.Passes.Delay.SpellingFields.nat_separator_absent`, for the comma. -/
theorem comma_not_mem_toString (n : Nat) : ',' ∉ (toString n).toList := by
  intro hm
  have hd : (',').isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  exact absurd hd (by decide)

/-- A station name has no comma
(`Tile.Construction.Native.CommonSelectSourceDecoder.StateName.comma_free`). -/
theorem stateText_comma (s : StateName) : ',' ∉ s.text.toList := by
  cases s with
  | q n =>
    simpa [StateName.text, String.toList_append] using comma_not_mem_toString n
  | sel | al | pa | out => decide

/-- Two lists with prefix-incomparable heads are different. -/
theorem prefix_contra {a b c d : List Char} (h : a ++ b = c ++ d) (h1 : ¬ a <+: c)
    (h2 : ¬ c <+: a) : False := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hc, -⟩ | ⟨c', ha, -⟩
  · exact h1 ⟨a', hc.symm⟩
  · exact h2 ⟨c', ha.symm⟩

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem noStartIn_append' {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoStartIn p pat) (hq : NoByte b q) :
    NoStartIn (p ++ q) pat :=
  noStartIn_append h0 hp (hb ▸ hq)

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide

theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide

theorem h0P0 : 0 < "{0}".toByteArray.size := by decide

theorem hbP0 : "{0}".toByteArray[0]'h0P0 = 123 := by decide

theorem h0P1 : 0 < "{1}".toByteArray.size := by decide

theorem hbP1 : "{1}".toByteArray[0]'h0P1 = 123 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem stateName_text_ne_q (n : Nat) (s : String) (hs : s.toList.head? = some 'H') :
    StateName.text (.q n) ≠ s := by
  intro h
  have := congrArg (fun x : String => x.toList.head?) h
  simp [StateName.text, String.toList_append, hs] at this

theorem stationName_noB (n : Nat) (h : n < stationNames.size) : NoB (stationNames[n]'h) := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_noByte _

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem noOcc_of_noStartIn {p pat : String} (h : NoStartIn p pat) : NoOcc p pat := by
  intro q hq _
  obtain ⟨k, hk, -, hne⟩ := h q hq
  exact ⟨k, hk, hne⟩

/-- Two pieces admitting no start. -/
theorem noStartIn_append_both {p q pat : String} (hp : NoStartIn p pat) (hq : NoStartIn q pat) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- A piece admitting no start, then a piece with no occurrence. -/
theorem noOcc_append {p q pat : String} (hp : NoStartIn p pat) (hq : NoOcc q pat) :
    NoOcc (p ++ q) pat := by
  intro i hi hlen
  simp only [String.toByteArray_append, ByteArray.size_append] at hi hlen ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hne⟩ := hq (i - p.toByteArray.size) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hik : i - p.toByteArray.size + k < q.toByteArray.size := by omega
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- **No match** (weak form of `replace_none`). -/
theorem replace_none_occ (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoOcc s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq hm
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
      have hlen' : q.offset.byteIdx + pat.toByteArray.size ≤ s.toByteArray.size := by
        simpa using hlen
      obtain ⟨k, hk, hne⟩ := hn q.offset.byteIdx (by simpa using hq') hlen'
      have h2 : s.toSlice.copy.toByteArray[q.offset.byteIdx + k]? = pat.toByteArray[k]? := by
        rw [getElem?_pos s.toSlice.copy.toByteArray _ (by omega),
          getElem?_pos pat.toByteArray _ hk, hb k hk]
      rw [String.copy_toSlice] at h2
      exact hne h2
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- The side spelling of `c43-r1-BF0 ++ T`. -/
theorem side_tail (k : Fin 4) (T : String) (hT0 : 0 < T.utf8ByteSize) (hB : NoByte 66 T)
    (hF : NoOcc T "FUP0") :
    sideSpell k ("c43-r1-BF0" ++ T) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ T) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" T _ (by decide) (by decide) hT0 (by decide +kernel)
      (noStartIn_of_noByte' 66 h0BF hbBF hB)]
  apply replace_none_occ _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noOcc_append (prefix_noFUP k.val k.isLt) hF

theorem pos_append_right (a : String) {b : String} (h : 0 < b.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

theorem names_eq (km : Bool) : names km = if km = true then keyNames else stationNames := by
  cases km <;> simp [names]

/-- The numbers of `decimalOrderFrom` from a positive number are positive. -/
theorem decimalOrderFrom_pos (N : ℕ) : ∀ (fuel n : ℕ), 1 ≤ n → ∀ m ∈ decimalOrderFrom N fuel n, 1 ≤
    m
  | 0, _, _, m, hm => by simp [decimalOrderFrom] at hm
  | fuel + 1, n, hn, m, hm => by
    simp only [decimalOrderFrom] at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hn
      · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hm
        exact decimalOrderFrom_pos N fuel (10 * n + d) (by omega) m hd
    · simp at hm

theorem usedQOrder_pos (m : ℕ) (hm : m ∈ usedQOrder) : 1 ≤ m := by
  simp only [usedQOrder, decimalOrder, List.mem_filter, List.mem_flatMap] at hm
  obtain ⟨⟨d, -, hd⟩, -⟩ := hm
  exact decimalOrderFrom_pos 2903 4 (d + 1) (by omega) m hd

/-- `m / 10 ^ j = n`: every number listed from `n` has `n` as a decimal prefix. -/
theorem decimalOrderFrom_prefix (N : ℕ) :
    ∀ (fuel n m : ℕ), m ∈ decimalOrderFrom N fuel n → ∃ j, m / 10 ^ j = n
  | 0, _, _, hm => by simp [decimalOrderFrom] at hm
  | fuel + 1, n, m, hm => by
    simp only [decimalOrderFrom] at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨0, by simp⟩
      · obtain ⟨d, hd, hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel (10 * n + d) m hm
        have hd10 : d < 10 := List.mem_range.mp hd
        refine ⟨j + 1, ?_⟩
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hj]
        omega
    · simp at hm

/-- A shorter decimal prefix is at most a tenth of a longer one. -/
theorem prefix_lt {m a b j j' : ℕ} (ha : m / 10 ^ j = a) (hb : m / 10 ^ j' = b) (h : j < j') :
    10 * b ≤ a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hb' : b = a / 10 ^ (t + 1) := by
    rw [← hb, ← ha, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]
  have h10 : 10 ≤ 10 ^ (t + 1) :=
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : a / 10 ^ (t + 1) ≤ a / 10 := Nat.div_le_div_left h10 (by norm_num)
  omega

/-- Two decimal prefixes of the same number with the same number of digits are equal. -/
theorem prefix_unique {m a b j j' : ℕ} (ha : m / 10 ^ j = a) (hb : m / 10 ^ j' = b)
    (hab : a < 10 * b) (hba : b < 10 * a) : a = b := by
  rcases Nat.lt_trichotomy j j' with h | rfl | h
  · have := prefix_lt ha hb h
    omega
  · exact ha.symm.trans hb
  · have := prefix_lt hb ha h
    omega

theorem decimalOrderFrom_nodup (N : ℕ) :
    ∀ (fuel n : ℕ), 1 ≤ n → (decimalOrderFrom N fuel n).Nodup
  | 0, _, _ => by simp [decimalOrderFrom]
  | fuel + 1, n, hn => by
    simp only [decimalOrderFrom]
    split
    · refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
      · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp h
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel (10 * n + d) n hd
        have : n / 10 ^ j ≤ n := Nat.div_le_self n _
        omega
      · refine List.nodup_flatMap.mpr
          ⟨fun d _ => decimalOrderFrom_nodup N fuel (10 * n + d) (by omega), ?_⟩
        refine (show (List.range 10).Nodup from List.nodup_range).pairwise_of_forall_ne
          fun d hd d' hd' hne => ?_
        intro m h1 h2
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel _ m h1
        obtain ⟨j', hj'⟩ := decimalOrderFrom_prefix N fuel _ m h2
        have hd10 := List.mem_range.mp hd
        have hd'10 := List.mem_range.mp hd'
        have := prefix_unique hj hj' (by omega) (by omega)
        omega
    · simp

/-- The decimal spelling order has no repetition, by its rule. -/
theorem decimalOrder_nodup (N : ℕ) : (decimalOrder N).Nodup := by
  unfold decimalOrder
  refine List.nodup_flatMap.mpr ⟨fun d _ => decimalOrderFrom_nodup N 4 (d + 1) (by omega), ?_⟩
  refine (show (List.range 9).Nodup from List.nodup_range).pairwise_of_forall_ne
    fun d hd d' hd' hne => ?_
  intro m h1 h2
  obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N 4 _ m h1
  obtain ⟨j', hj'⟩ := decimalOrderFrom_prefix N 4 _ m h2
  have hd9 := List.mem_range.mp hd
  have hd'9 := List.mem_range.mp hd'
  have := prefix_unique hj hj' (by omega) (by omega)
  omega

theorem stationPositiveQOrder_nodup : stationPositiveQOrder.toList.Nodup := by
  have h : usedQOrder.Nodup := (decimalOrder_nodup 2903).filter _
  have he : stationPositiveQOrder.toList = usedQOrder.map (· - 1) := by
    simp [stationPositiveQOrder]
  rw [he]
  refine h.map_on fun x hx y hy hxy => ?_
  have := usedQOrder_pos x hx
  have := usedQOrder_pos y hy
  omega

theorem nodupMask_of_nodup : ∀ (l : List ℕ) (m : ℕ), l.Nodup → (∀ k ∈ l, m.testBit k = false) →
    nodupMask l m = true
  | [], _, _, _ => rfl
  | k :: ks, m, hl, hm => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hl
    have hmk : m.testBit k = false := hm k (by simp)
    simp only [nodupMask, hmk, Bool.not_false, Bool.true_and]
    refine nodupMask_of_nodup ks _ hks fun j hj => ?_
    have hjk : k ≠ j := fun h => hk (h ▸ hj)
    have hmj : m.testBit j = false := hm j (by simp [hj])
    simp [Nat.testBit_or, hmj, Nat.testBit_two_pow, hjk]

/-- `stationPositiveQOrder` has no repetition: it is the decimal spelling order of the used state
numbers less one (`decimalOrder_nodup`). -/
theorem order_ok : nodupMask stationPositiveQOrder.toList 0 = true :=
  nodupMask_of_nodup _ 0 stationPositiveQOrder_nodup (fun k _ => by simp)

/-- A character `z` with `isSep z` is `,` or `]`. -/
theorem isSep_cases {z : Char} (h : isSep z = true) : z = ',' ∨ z = ']' := by
  simpa [isSep] using h

/-- `]` is not a digit of a numeral. -/
theorem rbr_not_mem_toString (n : Nat) : ']' ∉ (toString n).toList := by
  intro hm
  have hd : (']').isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  exact absurd hd (by decide)

/-- A station name has no `]`. -/
theorem stateText_rbr (s : StateName) : ']' ∉ s.text.toList := by
  cases s with
  | q n =>
    simpa [StateName.text, String.toList_append] using rbr_not_mem_toString n
  | sel | al | pa | out => decide

/-- Numerals are injective. -/
theorem toString_inj {n m : ℕ} (h : toString n = toString m) : n = m := by
  have h2 := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits, String.toList_ofList,
    String.toList_ofList] at h2
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h2
  simpa using this

/-- Station names are injective. -/
theorem text_inj (a b : StateName) (h : a.text = b.text) : a = b := by
  cases a with
  | q n =>
    cases b with
    | q m =>
      have h2 := congrArg String.toList h
      simp only [StateName.text, String.toList_append] at h2
      rw [toString_inj (String.toList_injective (List.append_cancel_left h2))]
    | _ => exact absurd h (stateName_text_ne_q n _ (by decide))
  | _ =>
    cases b with
    | q m => exact absurd h.symm (stateName_text_ne_q m _ (by decide))
    | _ => first | rfl | exact absurd h (by decide)

theorem nodupMask_spec : ∀ (l : List ℕ) (m : ℕ), nodupMask l m = true →
    l.Nodup ∧ ∀ k ∈ l, m.testBit k = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | k :: ks, m, h => by
    simp only [nodupMask, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := nodupMask_spec ks _ h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hk => ?_, h1⟩, ?_⟩
    · have := h2 k hk
      simp [Nat.testBit_or, Nat.testBit_two_pow_self] at this
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h.1
      · have := h2 j hj
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

theorem stationStateNames_nodup : stationStateNames.toList.Nodup := by
  have hq := (nodupMask_spec _ 0 order_ok).1
  unfold stationStateNames
  rw [Array.toList_append, Array.toList_map, List.nodup_append]
  refine ⟨by simp, hq.map (fun a b h => by simpa using h), ?_⟩
  intro a ha b hb hab
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hb
  simp at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at hab

theorem station_inj (a b : ℕ) (ha : a < stationNames.size) (hb : b < stationNames.size)
    (h : stationNames[a] = stationNames[b]) : a = b := by
  simp only [stationNames, Array.getElem_map] at h
  have h2 := text_inj _ _ h
  have ha' : a < stationStateNames.toList.length := by simpa [stationNames] using ha
  have hb' : b < stationStateNames.toList.length := by simpa [stationNames] using hb
  rw [← Array.getElem_toList (h := by simpa using ha'),
    ← Array.getElem_toList (h := by simpa using hb')] at h2
  exact (stationStateNames_nodup.getElem_inj_iff).mp h2

theorem ltN_irrefl : ∀ a : List ℕ, ltN a a = false
  | [] => rfl
  | a :: as => by simp [ltN, ltN_irrefl as]

theorem ltN_trans : ∀ a b c : List ℕ, ltN a b = true → ltN b c = true → ltN a c = true
  | [], [], _, h, _ => by simp [ltN] at h
  | [], _ :: _, [], _, h => by simp [ltN] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [ltN] at h
  | _ :: _, _ :: _, [], _, h => by simp [ltN] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [ltN, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, ltN_trans as bs cs h1 h2⟩

theorem chainN_pairwise : ∀ l : List (List ℕ), chainN l = true →
    l.Pairwise (fun a b => ltN a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [chainN, Bool.and_eq_true] at h
    have ih := chainN_pairwise (b :: rest) h.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact ltN_trans _ _ _ h.1 (List.rel_of_pairwise_cons ih hz)

theorem keyNames_toList : keyNames.toList = keyFixed ++ usedQOrder.map dq ++ ["halt"] := by
  have hdq : (fun n : ℕ => "dormant-q" ++ toString n) = dq := rfl
  have hfix : (["ALIGN", "FUP", "PACE", "bterm", "dormant-A", "dormant-H.al", "dormant-H.out",
      "dormant-H.pa", "dormant-H.sel", "dormant-P", "dormant-bad", "dormant-q0"] : List String) =
      keyFixed := rfl
  simp only [keyNames, List.toList_toArray, hdq, hfix]

/-- The byte conditions and the strict order of the thirteen literal key names. -/
theorem keyLit_ok : ((keyFixed ++ ["halt"]).map bytesN).all keyOK = true ∧
    chainN ((keyFixed ++ ["halt"]).map bytesN) = true := by
  decide +kernel

theorem bytesN_append (x y : String) : bytesN (x ++ y) = bytesN x ++ bytesN y := by
  simp only [bytesN, String.toByteArray_append, ByteArray.data_append, Array.toList_append,
      List.map_append]

theorem dq_inj {n m : ℕ} (h : dq n = dq m) : n = m := by
  have h2 := congrArg String.toList h
  simp only [dq, String.toList_append] at h2
  exact toString_inj (String.toList_injective (List.append_cancel_left h2))

theorem dq_zero : dq 0 = "dormant-q0" := by
  apply String.toList_injective
  rw [dq, String.toList_append, Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  first | decide | rfl

/-- A numbered key name begins with the bytes of `dormant-q`. -/
theorem dq_ne (n : ℕ) (L : String) (hL : (bytesN L).take 9 ≠ bytesN "dormant-q") : dq n ≠ L := by
  intro h
  apply hL
  rw [← h, dq, bytesN_append]
  have h9 : (bytesN "dormant-q").length = 9 := by decide +kernel
  rw [← h9, List.take_left]

/-- The used state numbers have no repetition (`order_ok`). -/
theorem usedQOrder_nodup : usedQOrder.Nodup := by
  have h : (usedQOrder.map (· - 1)).Nodup := (nodupMask_spec _ 0 order_ok).1
  exact h.of_map

theorem nodup_of_chainN (l : List String) (h : chainN (l.map bytesN) = true) : l.Nodup := by
  have hp := chainN_pairwise _ h
  have hn : (l.map bytesN).Nodup :=
    hp.imp (fun {x y} hxy he => by rw [he, ltN_irrefl] at hxy; cases hxy)
  exact hn.of_map

theorem keyNames_nodup : keyNames.toList.Nodup := by
  rw [keyNames_toList]
  have hLit := nodup_of_chainN _ keyLit_ok.2
  rw [List.nodup_append] at hLit
  obtain ⟨hF, -, hFh⟩ := hLit
  have hB : (usedQOrder.map dq).Nodup := usedQOrder_nodup.map (fun _ _ h => dq_inj h)
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hF, hB, ?_⟩, List.nodup_singleton _, ?_⟩
  · intro a ha b hb hab
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb
    have hn0 : n ≠ 0 := by have := usedQOrder_pos n hn; omega
    have hq0 : dq n ≠ "dormant-q0" := fun h => hn0 (dq_inj (h.trans dq_zero.symm))
    simp only [keyFixed, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hq0 hab.symm
      | exact dq_ne n _ (by decide +kernel) hab.symm
  · intro a ha c hc hac
    rw [List.mem_singleton] at hc
    subst hc
    rcases List.mem_append.mp ha with ha | ha
    · exact hFh a ha "halt" (List.mem_singleton_self _) hac
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp ha
      exact dq_ne n "halt" (by decide +kernel) hac

theorem key_inj (a b : ℕ) (ha : a < keyNames.size) (hb : b < keyNames.size)
    (h : keyNames[a] = keyNames[b]) : a = b := by
  rw [← Array.getElem_toList (h := by simpa using ha),
    ← Array.getElem_toList (h := by simpa using hb)] at h
  exact (keyNames_nodup.getElem_inj_iff).mp h

/-- **Name injectivity.** -/
theorem names_inj (km : Bool) (a b : ℕ) (ha : a < (names km).size) (hb : b < (names km).size)
    (h : (names km)[a] = (names km)[b]) : a = b := by
  cases km
  · exact station_inj a b ha hb h
  · exact key_inj a b ha hb h

theorem nameP_empty (km : Bool) : NameP km "" :=
  ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, by simp⟩

/-- A byte absent from `bytesN x`. -/
theorem noByte_of_bytesN {b : UInt8} {x : String} (h : (bytesN x).contains b.toNat = false) :
    NoByte b x := by
  intro i hi he
  have hm : b.toNat ∈ bytesN x := by
    unfold bytesN
    refine List.mem_map.mpr ⟨b, ?_, rfl⟩
    rw [← he, ByteArray.getElem_eq_getElem_data]
    exact Array.getElem_mem_toList _
  simp [hm] at h

/-- The bytes of each character of a string are among its bytes. -/
theorem char_bytes {x : String} {z : Char} (hz : z ∈ x.toList) :
    ∀ b ∈ String.utf8EncodeChar z, b.toNat ∈ bytesN x := by
  intro b hb
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hz
  have hx : x.toByteArray = List.utf8Encode x.toList := by
    conv_lhs => rw [← String.ofList_toList (s := x)]
    exact String.toByteArray_ofList
  unfold bytesN
  rw [hx, hl, List.utf8Encode_append, List.utf8Encode_cons, List.utf8Encode_singleton]
  simp only [ByteArray.data_append, Array.toList_append, List.map_append, List.mem_append]
  refine Or.inr (Or.inl ?_)
  rw [List.toList_data_toByteArray]
  exact List.mem_map.mpr ⟨b, hb, rfl⟩

theorem sep_of_bytes {x : String} (h44 : (bytesN x).contains 44 = false)
    (h93 : (bytesN x).contains 93 = false) : ∀ z ∈ x.toList, isSep z = false := by
  intro z hz
  cases hs : isSep z with
  | false => rfl
  | true =>
    rcases isSep_cases hs with rfl | rfl
    · have h := char_bytes hz 44 (by decide)
      exact absurd (by simpa using h : 44 ∈ bytesN x) (by simpa using h44)
    · have h := char_bytes hz 93 (by decide)
      exact absurd (by simpa using h : 93 ∈ bytesN x) (by simpa using h93)

theorem station_nameP (a : ℕ) (ha : a < stationNames.size) : NameP false stationNames[a] := by
  have hb := stationName_noB a ha
  refine ⟨hb.1, hb.2.1, fun _ => hb.2.2, fun h => absurd h (by decide), ?_⟩
  simp only [stationNames, Array.getElem_map]
  intro z hz
  cases hs : isSep z with
  | false => rfl
  | true =>
    rcases isSep_cases hs with rfl | rfl
    · exact absurd hz (stateText_comma _)
    · exact absurd hz (stateText_rbr _)

/-- A key name with the byte conditions has what the spelling needs. -/
theorem lit_nameP (x : String) (hk : keyOK (bytesN x) = true) : NameP true x := by
  simp only [keyOK, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨h123, h66⟩, h44⟩, h93⟩, h70⟩ := hk
  refine ⟨noByte_of_bytesN (b := 123) h123, noByte_of_bytesN (b := 66) h66,
    fun h => absurd h (by decide), fun _ => ?_, sep_of_bytes h44 h93⟩
  rcases h70 with h70 | h70
  · exact noStartIn_of_noByte' 70 h0FUP hbFUP
      ((noByte_of_bytesN (b := 70) h70).append (by decide))
  · have hx : x = "FUP" := by
      apply String.toByteArray_inj.mp
      apply ByteArray.ext
      apply Array.toList_inj.mp
      have hinj : Function.Injective UInt8.toNat := fun _ _ h => UInt8.toNat_inj.mp h
      apply List.map_injective_iff.mpr hinj
      change bytesN x = bytesN "FUP"
      rw [h70]
      decide
    rw [hx]
    decide

/-- A digit character is not a separator. -/
theorem sep_toString (n : ℕ) (z : Char) (hz : z ∈ (toString n).toList) : isSep z = false := by
  have hd : z.isDigit := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega)
      (by simpa using hz)
  cases hs : isSep z with
  | false => rfl
  | true => rcases isSep_cases hs with rfl | rfl <;> exact absurd hd (by decide)

/-- A numbered key name has what the spelling needs: `dormant-q` and digits carry no `{`, `B`, `F`,
`,`, `]`. -/
theorem dq_nameP (n : ℕ) : NameP true (dq n) := by
  rw [show dq n = "dormant-q" ++ toString n from rfl]
  have h70 : NoByte 70 ("dormant-q" ++ toString n) :=
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)
  refine ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
    NoByte.append (by decide) (noByte_toString 66 (by decide) n), fun h => absurd h (by decide),
    fun _ => noStartIn_of_noByte' 70 h0FUP hbFUP (h70.append (by decide)), ?_⟩
  intro z hz
  rw [String.toList_append, List.mem_append] at hz
  rcases hz with hz | hz
  · have hl : "dormant-q".toList = ['d', 'o', 'r', 'm', 'a', 'n', 't', '-', 'q'] := by
      first | rfl | decide +kernel
    rw [hl] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    exact nomatch hz
  · exact sep_toString n z hz

theorem key_nameP (a : ℕ) (ha : a < keyNames.size) : NameP true keyNames[a] := by
  have hm : keyNames[a] ∈ keyNames.toList := Array.getElem_mem_toList _
  rw [keyNames_toList, List.mem_append, List.mem_append, List.mem_map] at hm
  have hlit : ∀ x ∈ keyFixed ++ ["halt"], NameP true x := fun x hx =>
    lit_nameP x (List.all_eq_true.mp keyLit_ok.1 (bytesN x) (List.mem_map.mpr ⟨x, hx, rfl⟩))
  rcases hm with (hm | ⟨n, -, hn⟩) | hm
  · exact hlit _ (List.mem_append_left _ hm)
  · rw [← hn]
    exact dq_nameP n
  · exact hlit _ (List.mem_append_right _ hm)

theorem names_nameP (km : Bool) (a : ℕ) (ha : a < (names km).size) : NameP km (names km)[a] := by
  cases km
  · exact station_nameP a ha
  · exact key_nameP a ha

theorem tail_facts (E : TEntry) (hok : EntryOK E) (x y : String) (hx : NameP E.km x)
    (hy : NameP E.km y) :
    0 < (tailS E x y).utf8ByteSize ∧ NoByte 66 (tailS E x y) ∧ NoOcc (tailS E x y) "FUP0" := by
  obtain ⟨har, -, -, hP0, -, -, -, hP66, hmid66, hsuf66, hmid70, hsuf70, hocc, hstart, -, -,
    hkm⟩ := hok
  rcases h : E.ar with _ | _ | _ | n
  · simp only [tailS, h]
    exact ⟨hP0, hP66, hocc h⟩
  · simp only [tailS, h]
    refine ⟨pos_append_left _ hP0, hP66.append (hx.b66.append hsuf66), ?_⟩
    cases hk : E.km
    · exact noOcc_of_noStartIn (noStartIn_append' 70 h0FUP hbFUP (hstart (by omega))
        ((hx.b70 hk).append hsuf70))
    · rw [(hkm hk).2]
      exact noOcc_of_noStartIn (noStartIn_append_both (hstart (by omega)) (hx.fup hk))
  · simp only [tailS, h]
    have hk : E.km = false := by
      cases hk : E.km
      · rfl
      · have := (hkm hk).1; omega
    refine ⟨pos_append_left _ hP0,
      hP66.append (hx.b66.append (hmid66.append (hy.b66.append hsuf66))), ?_⟩
    exact noOcc_of_noStartIn (noStartIn_append' 70 h0FUP hbFUP (hstart (by omega))
      ((hx.b70 hk).append (hmid70.append ((hy.b70 hk).append hsuf70))))
  · omega

theorem tailS_toList (E : TEntry) (x y : String) :
    (tailS E x y).toList = tailL E x.toList y.toList := by
  rcases h : E.ar with _ | _ | _ | n <;> simp [tailS, tailL, h, String.toList_append]

theorem sep_inj2 : ∀ (a b c d : List Char) (s t : Char), (∀ z ∈ a, isSep z = false) →
    (∀ z ∈ c, isSep z = false) → isSep s = true → isSep t = true →
    a ++ s :: b = c ++ t :: d → a = c ∧ s = t ∧ b = d
  | [], b, [], d, s, t, _, _, _, _, h => by
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
  | [], b, z :: c, d, s, t, _, hc, hs, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [h.1] at hs
      exact absurd (hc z (List.mem_cons_self ..)) (by simp [hs])
  | z :: a, b, [], d, s, t, ha, _, _, ht, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [← h.1] at ht
      exact absurd (ha z (List.mem_cons_self ..)) (by simp [ht])
  | z :: a, b, w :: c, d, s, t, ha, hc, hs, ht, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := sep_inj2 a b c d s t (fun y hy => ha y (List.mem_cons_of_mem _ hy))
        (fun y hy => hc y (List.mem_cons_of_mem _ hy)) hs ht h.2
      exact ⟨by rw [h.1, h1], h2, h3⟩

theorem sepHead_spec {l : List Char} (h : sepHead l = true) :
    ∃ s st, l = s :: st ∧ isSep s = true := by
  cases l with
  | nil => cases h
  | cons s st => exact ⟨s, st, rfl, h⟩

theorem suffix_contra {a b c d : List Char} (h : a ++ b = c ++ d) (h1 : ¬ b <:+ d)
    (h2 : ¬ d <:+ b) : False := by
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, rfl⟩ | ⟨c', rfl, rfl⟩
  · exact h2 ⟨a', rfl⟩
  · exact h1 ⟨c', rfl⟩

theorem tailL_pre (E : TEntry) (xs ys : List Char) : ∃ R, tailL E xs ys = E.P ++ R := by
  rcases h : E.ar with _ | _ | _ | n <;> simp only [tailL, h]
  · exact ⟨[], (List.append_nil _).symm⟩
  all_goals exact ⟨_, rfl⟩

theorem tailL_last (E : TEntry) (xs ys : List Char) : ∃ R, tailL E xs ys = R ++ lastLit E := by
  rcases h : E.ar with _ | _ | _ | n <;> simp only [tailL, lastLit, h] <;> simp
  · exact ⟨E.P ++ xs, by simp⟩
  · exact ⟨E.P ++ (xs ++ (E.mid ++ ys)), by simp⟩
  · exact ⟨E.P ++ (xs ++ (E.mid ++ ys)), by simp⟩

theorem incompP_spec {a b : List Char} (h : incompP a b = true) : ¬ a <+: b ∧ ¬ b <+: a := by
  simp only [incompP, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [List.isPrefixOf_iff_prefix.mpr hp] at h; cases h.1
  · rw [List.isPrefixOf_iff_prefix.mpr hp] at h; cases h.2

theorem incompS_spec {a b : List Char} (h : incompS a b = true) : ¬ a <:+ b ∧ ¬ b <:+ a := by
  simp only [incompS, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [List.isSuffixOf_iff_suffix.mpr hp] at h; cases h.1
  · rw [List.isSuffixOf_iff_suffix.mpr hp] at h; cases h.2

/-- **Tails of different entries differ; tails of one entry determine the names.** -/
theorem tail_inj (E E' : TEntry) (hok : EntryOK E) (hok' : EntryOK E')
    (hd : E = E' ∨ distinct E E' = true) (xs ys xs' ys' : List Char)
    (hxs : ∀ z ∈ xs, isSep z = false) (hys : ∀ z ∈ ys, isSep z = false)
    (hxs' : ∀ z ∈ xs', isSep z = false) (hys' : ∀ z ∈ ys', isSep z = false)
    (h : tailL E xs ys = tailL E' xs' ys') :
    E = E' ∧ (1 ≤ E.ar → xs = xs') ∧ (E.ar = 2 → ys = ys') := by
  obtain ⟨har, -, -, -, -, -, -, -, -, -, -, -, -, -, hsuf, hmid, -⟩ := hok
  obtain ⟨har', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmid', -⟩ := hok'
  rcases hd with rfl | hd
  · refine ⟨rfl, fun h1 => ?_, fun h2 => ?_⟩
    · obtain ⟨s, st, hs, hss⟩ := sepHead_spec (hsuf h1).1
      rcases hE : E.ar with _ | _ | _ | n
      · omega
      · simp only [tailL, hE, hs] at h
        exact (sep_inj2 _ _ _ _ s s hxs hxs' hss hss (List.append_cancel_left h)).1
      · obtain ⟨m, mt, hm, hms⟩ := sepHead_spec (hmid hE)
        simp only [tailL, hE, hm] at h
        exact (sep_inj2 _ _ _ _ m m hxs hxs' hms hms (List.append_cancel_left h)).1
      · omega
    · obtain ⟨s, st, hs, hss⟩ := sepHead_spec (hsuf (by omega)).1
      obtain ⟨m, mt, hm, hms⟩ := sepHead_spec (hmid h2)
      simp only [tailL, h2, hm, hs] at h
      have h3 := (sep_inj2 _ _ _ _ m m hxs hxs' hms hms (List.append_cancel_left h)).2.2
      exact (sep_inj2 _ _ _ _ s s hys hys' hss hss (List.append_cancel_left h3)).1
  · exfalso
    simp only [distinct, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
    rcases hd with (hd | hd) | ⟨⟨⟨hP, h2⟩, h2'⟩, hd⟩
    · obtain ⟨R, hR⟩ := tailL_pre E xs ys
      obtain ⟨R', hR'⟩ := tailL_pre E' xs' ys'
      rw [hR, hR'] at h
      exact prefix_contra h (incompP_spec hd).1 (incompP_spec hd).2
    · obtain ⟨R, hR⟩ := tailL_last E xs ys
      obtain ⟨R', hR'⟩ := tailL_last E' xs' ys'
      rw [hR, hR'] at h
      exact suffix_contra h (incompS_spec hd).1 (incompS_spec hd).2
    · obtain ⟨m, mt, hm, hms⟩ := sepHead_spec (hmid h2)
      obtain ⟨m', mt', hm', hms'⟩ := sepHead_spec (hmid' h2')
      simp only [tailL, h2, h2', hm, hm', hP] at h
      have h3 := (sep_inj2 _ _ _ _ m m' hxs hxs' hms hms' (List.append_cancel_left h)).2.2
      rw [hm, hm'] at hd
      exact prefix_contra h3 (incompP_spec hd).1 (incompP_spec hd).2

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Odd.SlotReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Odd.SlotReceiver

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

/-- Conversion at abstract arrays avoids unfolding the installed dictionaries
when the native spelling's original conditional is specialized. -/
theorem lookup_true_of {α : Type} (A B : Array α) (i : Nat) (a : α)
    (ha : A[i]? = some a) : (if true then A else B)[i]? = some a := by
  change A[i]? = some a
  exact ha

/-- The existing scanner, with the successful original lookup held abstract.
No odd descriptor array is evaluated and no extra numeric bound is assumed. -/
theorem native_cases (c : Nat) (vs : List Nat) (ar : Nat) (km : Bool) (t v : String)
    (ht : oddTemplates[c]? = some (ar,km,t)) (hv : nativeSpell? true (c,vs) = some v) :
    (ar = 0 ∧ vs = [] ∧ v = t) ∨
    (ar = 1 ∧ ∃ a, ∃ ha : a < (Tile.Construction.Select.SpellInj.names km).size,
      vs = [a] ∧ v = t.replace "{0}" (Tile.Construction.Select.SpellInj.names km)[a]) ∨
    (ar = 2 ∧ ∃ a b, ∃ ha : a < (Tile.Construction.Select.SpellInj.names km).size,
      ∃ hb : b < (Tile.Construction.Select.SpellInj.names km).size, vs = [a,b] ∧
      v = (t.replace "{0}" (Tile.Construction.Select.SpellInj.names km)[a]).replace "{1}"
        (Tile.Construction.Select.SpellInj.names km)[b]) := by
  have ht' := lookup_true_of oddTemplates evenTemplates c (ar,km,t) ht
  unfold nativeSpell? at hv
  generalize (if true then oddTemplates else evenTemplates) = T at ht' hv
  generalize (if true then oddPrivate else evenPrivate) = P at hv
  dsimp only at hv
  rw [ht'] at hv
  dsimp only at hv
  rw [Tile.Construction.Select.SpellInj.names_eq]
  generalize (if km = true then keyNames else stationNames) = N at hv ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨e,rest⟩⟩⟩ <;> rcases ar with _ | _ | _ | ar <;>
    simp at hv
  · exact Or.inl ⟨rfl,rfl,hv.symm⟩
  · obtain ⟨x,hx,hxv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    exact Or.inr (Or.inl ⟨rfl,a,ha,rfl,(Option.some.inj hxv).symm⟩)
  · obtain ⟨x,hx,hxv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨y,hy,hyv⟩ := Option.bind_eq_some_iff.mp hxv
    obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    obtain ⟨hb,rfl⟩ := Array.getElem?_eq_some_iff.mp hy
    exact Or.inr (Or.inr ⟨rfl,a,b,ha,hb,rfl,(Option.some.inj hyv).symm⟩)

namespace Grammar

open Tile.Checker.CBPDescriptor

/-- Equal semantic constructors identify the original position, except the
three genuine duplicate short roles already controlled by stock provenance. -/
theorem position_unique (form : Form) (i j : Nat) (hi : form.Pos i) (hj : form.Pos j) :
    i = j ∨ (AliasClass i ∧ AliasClass j ∧ aliasWrite i ≠ aliasWrite j) := by
  cases form with
  | q b | d b | sa b =>
      cases b
      · exact Or.inl (hi.trans hj.symm)
      · simp only [Form.Pos,if_true] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        all_goals first | exact Or.inl rfl | exact Or.inr ⟨by simp [AliasClass],by
            simp [AliasClass],by decide⟩
  | np b bp n =>
      cases b <;> cases bp
      all_goals exact Or.inl (hi.2.trans hj.2.symm)
  | ret b bp n =>
      cases b <;> cases bp
      all_goals exact Or.inl (hi.2.2.trans hj.2.2.symm)
  | edge n => exact Or.inl (hi.2.trans hj.2.symm)
  | repair b bp n => exact Or.inl (hi.2.trans hj.2.symm)
  | bridge b bp n outward => exact Or.inl (hi.2.trans hj.2.symm)
  | _ => exact Or.inl (hi.trans hj.symm)

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

/-- The semantic source form is exactly the original scanner's template,
including its arity and key-mode flag. -/
theorem Form.entry_render (form : Form) :
    (form.asEntry.ar,form.asEntry.km,form.asEntry.tmpl) = form.render := by
  cases form with
  | store role =>
      cases role
      all_goals
        dsimp only [Form.asEntry,Form.render,entry,oneEntry,twoEntry,tailName,pairMid,pairBody,
          endIndex,Tile.Construction.Select.SpellInj.TEntry.tmpl,
              Tile.Checker.CBPDescriptor.Head.text,
          Tile.Checker.CBPDescriptor.Head.suffix,Tile.Checker.CBPDescriptor.StoreRole.text,
          Tile.Checker.CBPDescriptor.StoreRole.body,Tile.Checker.CBPDescriptor.StoreRole.fields,
              bitText]
        simp only [String.ofList_toList,← String.append_assoc,String.reduceAppend]
        all_goals simp only [String.append_assoc,String.reduceAppend,Bool.false_eq_true,
          if_true,if_false]
  | guide fork | lo fork =>
      cases fork
      all_goals
        dsimp only [Form.asEntry,Form.render,entry,oneEntry,twoEntry,tailName,pairMid,pairBody,
          endIndex,Tile.Construction.Select.SpellInj.TEntry.tmpl,
              Tile.Checker.CBPDescriptor.Head.text,
          Tile.Checker.CBPDescriptor.Head.suffix,Tile.Checker.CBPDescriptor.StoreRole.text,
          Tile.Checker.CBPDescriptor.StoreRole.body,Tile.Checker.CBPDescriptor.StoreRole.fields,
              bitText]
        simp only [String.ofList_toList,← String.append_assoc,String.reduceAppend]
        all_goals simp only [String.append_assoc,String.reduceAppend,Bool.false_eq_true,
          if_true,if_false]
  | _ =>
      dsimp only [Form.asEntry,Form.render,entry,oneEntry,twoEntry,tailName,pairMid,pairBody,
        endIndex,Tile.Construction.Select.SpellInj.TEntry.tmpl,Tile.Checker.CBPDescriptor.Head.text,
        Tile.Checker.CBPDescriptor.Head.suffix,Tile.Checker.CBPDescriptor.StoreRole.text,
        Tile.Checker.CBPDescriptor.StoreRole.body,Tile.Checker.CBPDescriptor.StoreRole.fields,
            bitText]
      simp only [String.ofList_toList,← String.append_assoc,String.reduceAppend]
      all_goals simp only [String.append_assoc,String.reduceAppend,Bool.false_eq_true,
        if_true,if_false]

open Tile.Construction.Select.StoreSpelling

/-- Decimal numerals have neither of the source name-field delimiters. -/
theorem decimal_sep (n : Nat) :
    ∀ c ∈ (toString n).toList, isSep c = false := by
  intro c hc
  have hcomma : c ≠ ',' := by
    intro he; subst c; exact comma_not_mem_toString n hc
  have hrbr : c ≠ ']' := by
    intro he; subst c; exact rbr_not_mem_toString n hc
  simp only [isSep,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  exact ⟨hcomma,hrbr⟩

/-- A comma-delimited decimal field cannot be a proper suffix of another
such field with the same closing literal.  No bound on the natural is used. -/
theorem decimal_suffix_inj (n m : Nat) (S : String)
    (h : ("," ++ toString n ++ S).toList <:+ ("," ++ toString m ++ S).toList) : n = m := by
  obtain ⟨pre,h⟩ := h
  simp only [String.toList_append,show ",".toList = [','] by decide] at h
  have hcut : pre ++ (',' :: (toString n).toList) = ',' :: (toString m).toList := by
    apply List.append_cancel_right (bs := S.toList)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  have hrev := congrArg List.reverse hcut
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc] at hrev
  have hn : ∀ c ∈ (toString n).toList.reverse, isSep c = false :=
    fun c hc => decimal_sep n c (List.mem_reverse.mp hc)
  have hm : ∀ c ∈ (toString m).toList.reverse, isSep c = false :=
    fun c hc => decimal_sep m c (List.mem_reverse.mp hc)
  have hnm := (sep_inj2 _ _ _ _ ',' ',' hn hm (by decide) (by decide) hrev).1
  exact toString_inj (String.toList_injective (List.reverse_injective hnm))

theorem incompS_of_not_suffix {a b : List Char}
    (hab : ¬ a <:+ b) (hba : ¬ b <:+ a) : incompS a b = true := by
  simp only [incompS,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · cases h : a.isSuffixOf b
    · rfl
    · exact False.elim (hab (List.isSuffixOf_iff_suffix.mp h))
  · cases h : b.isSuffixOf a
    · rfl
    · exact False.elim (hba (List.isSuffixOf_iff_suffix.mp h))

theorem decimal_incomp (n m : Nat) (S : String) (hne : n ≠ m) :
    incompS ("," ++ toString n ++ S).toList ("," ++ toString m ++ S).toList = true :=
  incompS_of_not_suffix (fun h => hne (decimal_suffix_inj n m S h))
    (fun h => hne (decimal_suffix_inj m n S h).symm)

/-- Distinct closing source literals remain distinct after arbitrary prefixes. -/
theorem incompS_append (a b S T : List Char) (h : incompS S T = true) :
    incompS (a ++ S) (b ++ T) = true := by
  obtain ⟨hst,hts⟩ := incompS_spec h
  apply incompS_of_not_suffix
  · rintro ⟨pre,hpre⟩
    exact suffix_contra (a := pre ++ a) (b := S) (c := b) (d := T)
      (by simpa only [List.append_assoc] using hpre) hst hts
  · rintro ⟨pre,hpre⟩
    exact suffix_contra (a := pre ++ b) (b := T) (c := a) (d := S)
      (by simpa only [List.append_assoc] using hpre) hts hst

/-- Arbitrary filled names cannot change their preceding source head. -/
theorem headTag_tail (form : Form) (xs ys : List Char) :
    headTag (tailL form.asEntry xs ys) = form.tag := by
  cases form with
  | store role =>
      cases role
      all_goals
        dsimp only [Form.asEntry,twoEntry,tailL,CBPDescriptor.StoreRole.fields]
        simp only [String.toList_append]
        rfl
  | guide b =>
      cases b
      all_goals
        dsimp only [Form.asEntry,oneEntry,tailL]
        rfl
  | _ =>
      dsimp only [Form.asEntry,oneEntry,twoEntry,tailL]
      simp only [String.toList_append]
      rfl

theorem tag_eq_of_tail (form form' : Form) (xs ys xs' ys' : List Char)
    (h : tailL form.asEntry xs ys = tailL form'.asEntry xs' ys') : form.tag = form'.tag := by
  have hh := congrArg headTag h
  simpa only [headTag_tail] using hh

theorem distinct_of_suffix (E E' : TEntry)
    (h : incompS (lastLit E) (lastLit E') = true) : distinct E E' = true := by
  simp only [distinct,h,Bool.or_true,Bool.true_or]

theorem two_distinct_mid (P M M' Q Q' : String)
    (h : incompP M.toList.tail M'.toList.tail = true) :
    distinct (twoEntry P M Q) (twoEntry P M' Q') = true := by
  simp only [distinct,twoEntry,beq_self_eq_true,Nat.reduceBEq,Bool.true_and,h,Bool.or_true]

/-- Only the two original literal bit fields are compared here. -/
theorem pair_mid_compare (b bp b' bp' : Bool) :
    pairMid b bp = pairMid b' bp' ∨
      incompP (pairMid b bp).toList.tail (pairMid b' bp').toList.tail = true := by
  cases b <;> cases bp <;> cases b' <;> cases bp' <;> decide

theorem one_decimal_compare (P S : String) (n m : Nat) :
    oneEntry false P ("," ++ toString n ++ S) = oneEntry false P ("," ++ toString m ++ S) ∨
      distinct (oneEntry false P ("," ++ toString n ++ S))
        (oneEntry false P ("," ++ toString m ++ S)) = true := by
  by_cases h : n = m
  · subst m; exact Or.inl rfl
  · apply Or.inr
    apply distinct_of_suffix
    exact decimal_incomp n m S h

theorem two_decimal_compare (P S : String) (b bp b' bp' : Bool) (n m : Nat) :
    twoEntry P (pairMid b bp) ("," ++ toString n ++ S) =
      twoEntry P (pairMid b' bp') ("," ++ toString m ++ S) ∨
      distinct (twoEntry P (pairMid b bp) ("," ++ toString n ++ S))
        (twoEntry P (pairMid b' bp') ("," ++ toString m ++ S)) = true := by
  rcases pair_mid_compare b bp b' bp' with hmid | hmid
  · by_cases h : n = m
    · subst m; rw [hmid]; exact Or.inl rfl
    · exact Or.inr (distinct_of_suffix _ _ (decimal_incomp n m S h))
  · exact Or.inr (two_distinct_mid _ _ _ _ _ hmid)

theorem bridge_compare (b bp b' bp' : Bool) (n m : Nat) (out out' : Bool) :
    (Form.bridge b bp n out).asEntry = (Form.bridge b' bp' m out').asEntry ∨
      distinct (Form.bridge b bp n out).asEntry (Form.bridge b' bp' m out').asEntry = true := by
  cases out <;> cases out'
  · dsimp only [Form.asEntry]
    simpa only [Bool.false_eq_true,if_true,if_false,String.append_assoc,String.reduceAppend] using
      two_decimal_compare ":north[north17[bridge,o,o:k" ",in]]" b bp b' bp' n m
  · apply Or.inr
    apply distinct_of_suffix
    dsimp only [Form.asEntry,twoEntry,lastLit]
    have hi := incompS_append ("," ++ toString n).toList ("," ++ toString m).toList
        ",in]]".toList ",out]]".toList (by decide)
    simp only [String.append_assoc,String.reduceAppend,String.toList_append,List.append_assoc]
        at ⊢ hi
    exact hi
  · apply Or.inr
    apply distinct_of_suffix
    dsimp only [Form.asEntry,twoEntry,lastLit]
    have hi := incompS_append ("," ++ toString n).toList ("," ++ toString m).toList
        ",out]]".toList ",in]]".toList (by decide)
    simp only [String.append_assoc,String.reduceAppend,String.toList_append,List.append_assoc]
        at ⊢ hi
    exact hi
  · dsimp only [Form.asEntry]
    simpa only [Bool.false_eq_true,if_true,if_false,String.append_assoc,String.reduceAppend] using
      two_decimal_compare ":north[north17[bridge,o,o:k" ",out]]" b bp b' bp' n m

/-- Equal original source heads have either the same scanner entry or
incomparable literal fields.  Decimal indices remain arbitrary. -/
theorem entry_compare (form form' : Form) (htag : form.tag = form'.tag) :
    form.asEntry = form'.asEntry ∨ distinct form.asEntry form'.asEntry = true := by
  cases form <;> cases form'
  all_goals simp [Form.tag] at htag
  case tail.tail key key' => fin_cases key <;> fin_cases key' <;> decide
  case edge.edge n m => exact one_decimal_compare _ _ n m
  case guide.guide b b' => cases b <;> cases b' <;> decide
  case reset.reset => exact Or.inl rfl
  case ln.ln n m => fin_cases n <;> fin_cases m <;> decide
  case lo.lo b b' => cases b <;> cases b' <;> decide
  case bi.bi => exact Or.inl rfl
  case cp.cp => exact Or.inl rfl
  case branch.branch b b' => cases b <;> cases b' <;> decide
  case q.q b b' => cases b <;> cases b' <;> decide
  case d.d b b' => cases b <;> cases b' <;> decide
  case sa.sa b b' => cases b <;> cases b' <;> decide
  case np.np b bp n b' bp' m => exact two_decimal_compare _ _ b bp b' bp' n m
  case repair.repair b bp n b' bp' m => exact two_decimal_compare _ _ b bp b' bp' n m
  case ret.ret b bp n b' bp' m => exact two_decimal_compare _ _ b bp b' bp' n m
  case bridge.bridge b bp n out b' bp' m out' => exact bridge_compare b bp b' bp' n m out out'
  case store.store role role' => cases role <;> cases role' <;> decide

/-- The existing generic delimiter theorem now applies to the original
odd grammar without any new entry-pair certificate. -/
theorem tail_entries_eq (form form' : Form) (xs ys xs' ys' : List Char)
    (hx : ∀ c ∈ xs, isSep c = false) (hy : ∀ c ∈ ys, isSep c = false)
    (hx' : ∀ c ∈ xs', isSep c = false) (hy' : ∀ c ∈ ys', isSep c = false)
    (h : tailL form.asEntry xs ys = tailL form'.asEntry xs' ys') :
    form.asEntry = form'.asEntry ∧ (1 ≤ form.asEntry.ar → xs = xs') ∧
      (form.asEntry.ar = 2 → ys = ys') :=
  tail_inj _ _ form.entry_ok form'.entry_ok
    (entry_compare form form' (tag_eq_of_tail form form' xs ys xs' ys' h))
    xs ys xs' ys' hx hy hx' hy' h

theorem decimal_eq_inj (n m : Nat) (S : String)
    (h : ("," ++ toString n ++ S).toList = ("," ++ toString m ++ S).toList) : n = m :=
  decimal_suffix_inj n m S (by rw [h])

theorem pair_mid_inj (b bp b' bp' : Bool) :
    pairMid b bp = pairMid b' bp' → b = b' ∧ bp = bp' := by
  cases b <;> cases bp <;> cases b' <;> cases bp' <;> decide

/-- Recover a symbolic decimal field and its following literal separately. -/
theorem decimal_field_inj (n m : Nat) (S T : String)
    (h : "," ++ toString n ++ "," ++ S = "," ++ toString m ++ "," ++ T) : n = m ∧ S = T := by
  have hc := congrArg String.toList h
  simp only [String.toList_append,show ",".toList = [','] by decide,
    List.cons_append,List.nil_append] at hc
  have hcut := (List.cons.inj hc).2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hcut
  obtain ⟨hd,_,ht⟩ := sep_inj2 _ _ _ _ ',' ',' (decimal_sep n) (decimal_sep m)
    (by decide) (by decide) hcut
  exact ⟨toString_inj (String.toList_injective hd),String.toList_injective ht⟩

/-- The scanner record retains every semantic source field, independently
of the absolute descriptor position where that source constructor appears. -/
theorem Form.entry_injective (form form' : Form) (h : form.asEntry = form'.asEntry) : form =
    form' := by
  have htag := tag_eq_of_tail form form' [] [] [] [] (by rw [h])
  cases form <;> cases form'
  all_goals simp [Form.tag] at htag
  case tail.tail key key' =>
    fin_cases key <;> fin_cases key'
    all_goals first | rfl | (exfalso; revert h; decide)
  case edge.edge n m =>
    have hn := decimal_eq_inj n m "]" (congrArg TEntry.suf h)
    subst m; rfl
  case guide.guide b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case reset.reset => rfl
  case ln.ln n m =>
    fin_cases n <;> fin_cases m
    all_goals first | rfl | (exfalso; revert h; decide)
  case lo.lo b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case bi.bi => rfl
  case cp.cp => rfl
  case branch.branch b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case q.q b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case d.d b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case sa.sa b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case np.np b bp n b' bp' m | repair.repair b bp n b' bp' m | ret.ret b bp n b' bp' m =>
    have hm := String.toList_injective (congrArg TEntry.mid h)
    obtain ⟨rfl,rfl⟩ := pair_mid_inj b bp b' bp' hm
    have hn := decimal_eq_inj n m "]]]" (congrArg TEntry.suf h)
    subst m; rfl
  case bridge.bridge b bp n out b' bp' m out' =>
    have hm := String.toList_injective (congrArg TEntry.mid h)
    obtain ⟨rfl,rfl⟩ := pair_mid_inj b bp b' bp' hm
    have hs := String.toList_injective (congrArg TEntry.suf h)
    have he : "," ++ toString n ++ "," ++ ((if out then "out" else "in") ++ "]]") =
        "," ++ toString m ++ "," ++ ((if out' then "out" else "in") ++ "]]") := by
      simpa only [Form.asEntry,twoEntry,String.append_assoc] using hs
    obtain ⟨rfl,ht⟩ := decimal_field_inj n m _ _ he
    have ho : out = out' := by
      cases out <;> cases out'
      all_goals first | rfl | (exfalso; revert ht; decide)
    subst out'; rfl
  case store.store role role' =>
    cases role <;> cases role'
    all_goals first | rfl | (exfalso; revert h; decide)

end Grammar

section NativeForm

open Tile.Construction.Select.SpellInj Tile.Construction.Labels.StringReplaceCertificate

/-- Original placeholder replacement on an odd source template, with its
lookup and name bounds produced by the actual successful scanner. -/
theorem raw_form (c : ℕ) (vs : List ℕ) (v : String) (E : TEntry) (hok : EntryOK E)
    (ht : oddTemplates[c]? = some (E.ar, E.km, E.tmpl))
    (hv : nativeSpell? true (c, vs) = some v) :
    ∃ x y, Fills E vs x y ∧ NameP E.km x ∧ NameP E.km y ∧ v = "c43-r1-BF0" ++ tailS E x y := by
  obtain ⟨har, -, -, -, hP123, hmid123, hsuf123, -, -, -, -, -, -, -, hsuf, -, -⟩ := hok
  rcases native_cases c vs E.ar E.km E.tmpl v ht hv with
    ⟨h0, rfl, rfl⟩ | ⟨h1, a, ha, rfl, rfl⟩ | ⟨h2, a, b, ha, hb, rfl, rfl⟩
  · refine ⟨"", "", Or.inl ⟨h0, rfl⟩, nameP_empty _, nameP_empty _, ?_⟩
    simp only [TEntry.tmpl, tailS, h0]
  · refine ⟨_, "", Or.inr (Or.inl ⟨h1, a, ha, rfl, rfl⟩), names_nameP _ a ha, nameP_empty _, ?_⟩
    have ht1 : E.tmpl = ("c43-r1-BF0" ++ String.ofList E.P) ++ ("{0}" ++ String.ofList E.suf) := by
      simp only [TEntry.tmpl, h1, String.append_assoc]
    rw [ht1, replace_one _ "{0}" _ _ (by decide) (pos_append_left _ (by decide))
      (hsuf (by omega)).2 (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP123))
      (noStartIn_of_noByte' 123 h0P0 hbP0 hsuf123)]
    simp only [tailS, h1, String.append_assoc]
  · have hx := names_nameP _ a ha
    refine ⟨_, _, Or.inr (Or.inr ⟨h2, a, b, ha, hb, rfl, rfl, rfl⟩), hx, names_nameP _ b hb, ?_⟩
    have ht2 : E.tmpl = ("c43-r1-BF0" ++ String.ofList E.P) ++
        ("{0}" ++ (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf))) := by
      simp only [TEntry.tmpl, h2, String.append_assoc]
    have hB : NoStartIn (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf)) "{0}" :=
      noStartIn_append_both (noStartIn_of_noByte' 123 h0P0 hbP0 hmid123)
        (noStartIn_append' 123 h0P0 hbP0 (by decide) hsuf123)
    rw [ht2, replace_one _ "{0}" _ _ (by decide) (pos_append_left _ (by decide))
      (pos_append_right _ (pos_append_left _ (by decide)))
      (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP123)) hB]
    rw [show ("c43-r1-BF0" ++ String.ofList E.P) ++ ((names E.km)[a] ++
        (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf))) =
        (("c43-r1-BF0" ++ String.ofList E.P) ++ ((names E.km)[a] ++ String.ofList E.mid)) ++
          ("{1}" ++ String.ofList E.suf) by simp only [String.append_assoc]]
    rw [replace_one _ "{1}" _ _ (by decide) (pos_append_left _ (pos_append_left _ (by decide)))
      (hsuf (by omega)).2
      (noStartIn_of_noByte' 123 h0P1 hbP1
        ((NoByte.append (by decide) hP123).append (hx.b123.append hmid123)))
      (noStartIn_of_noByte' 123 h0P1 hbP1 hsuf123)]
    simp only [tailS, h2, String.append_assoc]

/-- The actual side substitution, retaining both original filled names. -/
theorem spell_form (k : Fin 4) (c : ℕ) (vs : List ℕ) (v : String) (E : TEntry) (hok : EntryOK E)
    (ht : oddTemplates[c]? = some (E.ar, E.km, E.tmpl))
    (hv : nativeSpell? true (c, vs) = some v) :
    ∃ x y, Fills E vs x y ∧ NameP E.km x ∧ NameP E.km y ∧
      spell k (true, (c, vs)) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ tailS E x y) := by
  obtain ⟨x, y, hf, hx, hy, rfl⟩ := raw_form c vs v E hok ht hv
  refine ⟨x, y, hf, hx, hy, ?_⟩
  obtain ⟨h0, hB, hF⟩ := tail_facts E hok x y hx hy
  show sideSpell k ((nativeSpell? true (c, vs)).getD _) = _
  rw [hv, Option.getD_some]
  exact side_tail k _ h0 hB hF

/-- Reflection for successful original odd source spellings.  The only
possible distinct classes are the original duplicate positions, with the
same numeric name values; stock provenance will exclude those aliases. -/
theorem spell_reflection_proof (side : Fin 4) (l l' : Label)
    (hT : ∃ e, oddTemplates[l.1]? = some e) (hv : ∃ v, nativeSpell? true l = some v)
    (hT' : ∃ e, oddTemplates[l'.1]? = some e) (hv' : ∃ v, nativeSpell? true l' = some v)
    (h : spell side (true,l') = spell side (true,l)) :
    (l'.1 = l.1 ∨ (AliasClass l'.1 ∧ AliasClass l.1 ∧ aliasWrite l'.1 ≠ aliasWrite l.1)) ∧
      l'.2 = l.2 := by
  obtain ⟨c,vs⟩ := l
  obtain ⟨c',vs'⟩ := l'
  obtain ⟨e,he⟩ := hT
  obtain ⟨v,hv⟩ := hv
  obtain ⟨e',he'⟩ := hT'
  obtain ⟨v',hv'⟩ := hv'
  obtain ⟨form,hpos,hrender⟩ := Grammar.original_lookup c e he
  obtain ⟨form',hpos',hrender'⟩ := Grammar.original_lookup c' e' he'
  rw [hrender,← form.entry_render] at he
  rw [hrender',← form'.entry_render] at he'
  obtain ⟨x,y,hfills,hx,hy,hs⟩ := spell_form side c vs v form.asEntry form.entry_ok he hv
  obtain ⟨x',y',hfills',hx',hy',hs'⟩ := spell_form side c' vs' v' form'.asEntry form'.entry_ok he'
      hv'
  rw [hs,hs'] at h
  have ht : tailL form'.asEntry x'.toList y'.toList = tailL form.asEntry x.toList y.toList := by
    rw [← tailS_toList,← tailS_toList]
    have hh := congrArg String.toList h
    simp only [String.toList_append] at hh
    exact List.append_cancel_left (List.append_cancel_left hh)
  obtain ⟨hentry,hxx,hyy⟩ := Grammar.tail_entries_eq form' form _ _ _ _ hx'.sep hy'.sep hx.sep
      hy.sep ht
  have hform := Grammar.Form.entry_injective form' form hentry
  subst form'
  refine ⟨Grammar.position_unique form c' c hpos' hpos,?_⟩
  rcases hfills' with ⟨h0,rfl⟩ | ⟨h1,a',ha',rfl,rfl⟩ | ⟨h2,a',b',ha',hb',rfl,rfl,rfl⟩ <;>
    rcases hfills with ⟨h0',rfl⟩ | ⟨h1',a,ha,rfl,rfl⟩ | ⟨h2',a,b,ha,hb,rfl,rfl,rfl⟩ <;>
    first | omega | skip
  · rfl
  · rw [names_inj _ a' a ha' ha (String.toList_injective (hxx (by omega)))]
  · rw [names_inj _ a' a ha' ha (String.toList_injective (hxx (by omega))),
      names_inj _ b' b hb' hb (String.toList_injective (hyy h2))]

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
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.Select in
open Tile.Checker.CBPDescriptor in
open Tile.Construction.Select.SpellInj in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.SpellInj in
theorem solution :
    ∀ (side : Fin 4) (l l' : Label)
    (hT : ∃ e, oddTemplates[l.1]? = some e) (hv : ∃ v, nativeSpell? true l = some v)
    (hT' : ∃ e, oddTemplates[l'.1]? = some e) (hv' : ∃ v, nativeSpell? true l' = some v)
    (h : spell side (true,l') = spell side (true,l)),
    (l'.1 = l.1 ∨ (AliasClass l'.1 ∧ AliasClass l.1 ∧ aliasWrite l'.1 ≠ aliasWrite l.1)) ∧
      l'.2 = l.2 :=
  @Tile.Construction.Odd.SlotReceiver.spell_reflection_proof
end
