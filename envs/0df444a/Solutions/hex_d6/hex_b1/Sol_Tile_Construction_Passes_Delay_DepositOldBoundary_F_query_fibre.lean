-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.DepositOldBoundary.F_query_fibre
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:58:03.813655+00:00
-- url     : https://prove2.me/submissions/3f3031db-befc-4291-9990-6d775bc811a5

import Definitions.hex_21.hex_5b.Def_Tile_Construction_Passes_Delay_TrvStationExclusion
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Init.Core
import Init.Data.Option.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean.Elab.Tactic.Omega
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
import Init.Data.Char.Basic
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
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.List.Basic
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
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Vector.Basic
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.SizeOf
import Init.Util
import Init.WFExtrinsicFix
import Mathlib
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Filter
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
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Nat.SuccPred
import Mathlib.Order.SuccPred.Basic
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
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
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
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
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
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

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

end Tile.Construction.Labels.SourceLabelGrammar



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

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.LabelOwnershipCore
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- A label rejected by a family's grammar on the queried face has empty fibre.
Stock membership supplies a generator witness to which the contract applies. -/
theorem fibre_eq_empty_of_faceLabelsIn
    {Label : Type} [DecidableEq Label]
    {F : Family Label} {P : Direction 3 → Label → Prop}
    (hF : F.FaceLabelsIn P) (e : Direction 3) (l : Label)
    (hl : ¬ P e l) :
    F.fibre e (some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

end Tile.Construction.Family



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

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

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

/-- Kept prefix of a search (the kept-prefix part of the `Tile.Construction.Return.RetReplacePrefix`
argument). -/
theorem keep_from (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [output]⟩
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    exact ⟨r ++ output r xs, by simp [output, chunk]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨tail, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, slice_concat]

/-- A search with no match in `[pos, bound)` and a match `[bound, finish)` renders the slice
`[pos, bound)`, then the replacement, then the rendering of a valid search from `finish`. -/
theorem output_hit (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound finish : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q)
    (hm : IsLongestMatchAt pat bound finish) :
    ∃ ys, IsValidSearchFrom pat finish ys ∧
      output r xs = (s.slice pos bound hb).copy ++ (r ++ output r ys) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact False.elim ((Std.not_lt_of_ge finish.le_endPos) hm.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    have hbf : b = finish := hab.eq hm
    subst hbf
    refine ⟨xs, hv, ?_⟩
    simp [output, chunk]
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨ys, hys, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨ys, hys, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      exact False.elim (hnom bound hb hlt hm.matchesAt)

/-- **Prefix kept.** No match starts in `p`, so every replacement keeps `p`. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
    rw [he, String.toByteArray_append]
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < p.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s p 0 hn _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key, Nat.zero_add,
      getElem?_pos (p.toByteArray ++ tail.toByteArray) i (by rw [ByteArray.size_append]; omega),
      getElem?_pos p.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨rest, hr⟩ := keep_from pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Hit, then prefix kept.** No match starts in `A`; `pat` follows; no match starts in `Q`.
The rendering is `A`, the replacement, then `Q` and an unknown remainder. -/
theorem replace_hit_keep (A pat Q T r : String) (hpat : pat ≠ "")
    (hA : NoStartIn A pat) (hQ : NoStartIn Q pat) :
    ∃ T', (A ++ (pat ++ (Q ++ T))).replace pat r = A ++ (r ++ (Q ++ T')) := by
  let s := (A ++ (pat ++ (Q ++ T))).toSlice
  have he : s.copy = A ++ (pat ++ (Q ++ T)) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ (Q ++ T) := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have he'' : s.copy = ((A ++ pat) ++ Q) ++ T := he'.trans (String.append_assoc ..).symm
  let bound2 := Slice.Pos.ofEqAppend he''
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hfb : finish ≤ bound2 := by
    change (A ++ pat).utf8ByteSize ≤ (A ++ pat ++ Q).utf8ByteSize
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
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = ((A ++ pat) ++ Q).toByteArray ++ T.toByteArray := by
    rw [he'', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < bound2 → ¬ MatchesAt pat q := by
    intro q hq hq2
    have hlo : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hhi : q.offset.byteIdx < (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ pat ++ Q).utf8ByteSize := hq2
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s Q _ hQ _ q hlo hhi
    intro i hi
    have hsz : ((A ++ pat) ++ Q).toByteArray.size =
        (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      simp [String.toByteArray_append, ByteArray.size_append]
    rw [key1, getElem?_pos (((A ++ pat) ++ Q).toByteArray ++ T.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos Q.toByteArray i hi, ByteArray.getElem_append_left (by omega)]
    simp only [String.toByteArray_append]
    rw [ByteArray.getElem_append_right (by simp)]
    congr 2
    simp
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨ys, hys, hout⟩ := output_hit pat r hpat s s.startPos bound finish _ hv
    (Slice.Pos.startPos_le _) hno1 hm
  obtain ⟨T', hT'⟩ := keep_from pat r hpat s finish bound2 ys hys hfb hno2
  refine ⟨T', ?_⟩
  have hQ' : (s.slice finish bound2 hfb).copy = Q := by
    have hh := slice_concat s s.startPos finish bound2 (Slice.Pos.startPos_le _) hfb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he'').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq] at hh
    exact (String.append_right_inj (A ++ pat)).mp hh
  rw [replace_of_certificate _ pat r hpat _ hv, hout, hT', hQ', Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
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

end Tile.Construction.Travel.TrvStation



end

-- source: Tile.Construction.Travel.TrvFamily
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Construction.Travel.TrvStation.stationFamily.stock ∨
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  simp only [trvFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Travel.TrvFamily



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

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem query_mode (q : Query) : ∃ stem μ,
    querySpell q = stem ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
  cases q with
  | reset μ p t =>
    refine ⟨"c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]",μ,?_⟩
    unfold querySpell Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [show "]~" = "]" ++ "~" from by decide]
    simp only [String.append_assoc]
  | tail μ p k => exact ⟨_,μ,rfl⟩
  | excursion μ p ph b f z n => exact ⟨_,μ,rfl⟩

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem query_namespace (q : Query) :
    (querySpell q).toList[7]? = some 'r' ∨
      (querySpell q).toList[7]? = some 'e' := by
  cases q with
  | reset μ p t =>
    apply Or.inl
    dsimp only [querySpell,Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
    repeat (apply char_append)
    decide
  | tail μ p k =>
    apply Or.inl
    dsimp only [querySpell,Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat (apply char_append)
    decide
  | excursion μ p ph b f z n =>
    apply Or.inr
    dsimp only [querySpell,Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat (apply char_append)
    decide

theorem foreign_framed (F : Tile.Construction.Family.Family String)
    (hF : F.FaceLabelsIn (fun _ s => ∃ a k, Separated a ∧
        Tile.Construction.Labels.SourceSpell.frame a k = s)) :
    Foreign F := by
  constructor
  · intro q j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.1 q j k h.symm
  · intro μ p j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.2 μ p j k h.symm

end Tile.Construction.Passes.Delay.DepositCatalogForeign



end

-- source: Tile.Construction.Passes.Delay.TrvStationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TrvStationExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Travel.TrvControl Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.FrameExclusion Tile.Construction.Passes.Delay.OriginBoundary

open Tile.Construction.Passes.Delay.OriginBoundary

theorem closed_one (a : String) : ClosedString (a ++ "]") := ⟨a,rfl⟩

theorem closed_two (a : String) : ClosedString (a ++ "]]") :=
  ⟨a ++ "]", by simp [String.append_assoc]⟩

theorem north_base_closed (raw : String) : ClosedString (northBase raw) := by
  change ClosedString ("c43-r1-north[north17[base," ++ raw ++ "]]")
  exact closed_two _

theorem north_closed (port : NorthPort) : ClosedString (northPortSpell port) := by
  cases port <;> dsimp only [northPortSpell]
  all_goals first | exact north_base_closed _ | exact closed_two _

theorem guide_closed (p : Parity) (s : State) (port : GuidePort) :
    ClosedString (guidePortSpell p s port) := by
  cases port <;> dsimp only [guidePortSpell] <;> exact closed_one _

theorem reset_closed (p : Parity) (s : State) :
    ClosedString (resetStartSpell p s) := closed_one _

theorem tile2_closed (d₁ d₂ : Direction 3) (g₁ g₂ : String)
    (h₁ : ClosedString g₁) (h₂ : ClosedString g₂) :
    ClosedTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e s h
  unfold tile2 at h
  split_ifs at h <;> cases h
  · exact h₁
  · exact h₂

theorem north_tile2_closed (d₁ d₂ : Direction 3) (a b : NorthPort) :
    ClosedTile (tile2 d₁ (northPortSpell a) d₂ (northPortSpell b)) :=
  tile2_closed _ _ _ _ (north_closed a) (north_closed b)

@[simp] theorem piece_nil : ClosedPiece [] := by simp [ClosedPiece]

@[simp] theorem piece_cons (m) (xs) :
    ClosedPiece (m :: xs) ↔ ClosedTile m.2 ∧ ClosedPiece xs := by
  simp [ClosedPiece]

@[simp] theorem piece_append (xs ys) :
    ClosedPiece (xs ++ ys) ↔ ClosedPiece xs ∧ ClosedPiece ys := by
  simp [ClosedPiece,or_imp,forall_and]

@[simp] theorem piece_map {α : Type} (xs : List α)
    (f : α → Position 3 × PhysicalTile 3 String) :
    ClosedPiece (xs.map f) ↔ ∀ a ∈ xs, ClosedTile (f a).2 := by
  simp [ClosedPiece]

@[simp] theorem piece_flatMap {α : Type} (xs : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String)) :
    ClosedPiece (xs.flatMap f) ↔ ∀ a ∈ xs, ClosedPiece (f a) := by
  constructor
  · intro h a ha m hm
    exact h m (List.mem_flatMap.mpr ⟨a,ha,hm⟩)
  · intro h m hm
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    exact h a ha m hm

theorem reader_closed (p : Parity) (s : State) (b : Bool) (r : Role) :
    ClosedTile (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;>
    split_ifs at h <;> cases h <;> exact north_closed _

theorem reader_piece_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (readerPiece p s b) := by
  rw [readerPiece,piece_map]
  intro r _
  exact reader_closed p s b r

theorem basic_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (startTile p s b) ∧ ClosedTile (startSecondTile p s b) ∧
      ClosedTile (bridgeStartTile p s b) ∧ ClosedTile (northCornerTile p s b) := by
  simp only [startTile,startSecondTile,bridgeStartTile,northCornerTile]
  split_ifs <;> exact ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩

theorem terminal_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenTerminal p s b) ∧ ClosedPiece (oddTerminal p s b) := by
  simp only [evenTerminal,oddTerminal,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩,
    ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
      north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩⟩

theorem raw_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (rawStorePiece p s b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := basic_store_closed p s b
  obtain ⟨he,ho⟩ := terminal_closed p s b
  unfold rawStorePiece
  split_ifs <;> simp only [piece_append,piece_cons,piece_nil,piece_map,and_true]
  all_goals
    repeat' constructor
    all_goals first | assumption | (intro i _; exact north_tile2_closed _ _ _ _)

theorem store_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (storeBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_store_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact ht e l h

theorem native_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  rw [piece_flatMap]
  rintro ⟨q,t⟩ hm
  have ht := changed_store_closed p s b q t (raw_store_closed p s b _ hm)
  dsimp only
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨store_bridge_closed p s b,ht⟩
  · exact ht

theorem return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : ClosedTile (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact north_closed _

theorem return_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (returnBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    ClosedTile (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact return_closed p s b i e l h

theorem native_return_path_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPath p s b) := by
  unfold nativeReturnPath
  rw [piece_flatMap]
  intro i _
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨changed_return_closed p s b i,return_bridge_closed p s b⟩
  · exact changed_return_closed p s b i

theorem lo_tail_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenLoTail p s b) ∧ ClosedPiece (oddLoTail p s b) := by
  simp only [evenLoTail,oddLoTail,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _⟩,north_tile2_closed _ _ _ _⟩

theorem changed_lo_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  · cases h; exact guide_closed _ _ _
  · exact ht e l h

theorem native_return_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPiece p s b) := by
  rw [nativeReturnPiece,piece_append]
  refine ⟨native_return_path_closed p s b,?_⟩
  rw [piece_map]
  rintro ⟨q,t⟩ hm
  apply changed_lo_closed p s b q t
  split_ifs at hm
  · exact (lo_tail_closed p s b).2 _ hm
  · exact (lo_tail_closed p s b).1 _ hm

theorem guide_tile_closed (p : Parity) (s : State) (i : Fin 63) :
    ClosedTile (guideTile p s i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guide_closed _ _ _

theorem guide_piece_closed (p : Parity) (s : State) :
    ClosedPiece (guidePiece p s) := by
  rw [guidePiece,piece_map]
  intro i _
  exact guide_tile_closed p s i

theorem fork_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact guide_closed _ _ _
  · exact north_closed _
  · exact reset_closed _ _

/-- Every live face in the actual station constructor image is closed. -/
theorem station_face_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : (q,t) ∈ stationPiece p s b)
    (e : Direction 3) (l : String) (hf : t e = some l) : ∃ a, l = a ++ "]" := by
  have hc : ClosedPiece (stationPiece p s b) := by
    simp only [stationPiece,nativeStationPiece,piece_append,piece_cons,piece_nil,and_true]
    exact ⟨⟨⟨⟨reader_piece_closed p s b,native_store_closed p s b⟩,
      native_return_closed p s b⟩,guide_piece_closed p (step s b)⟩,fork_closed p s b⟩
  exact hc _ ht e l hf

end Tile.Construction.Passes.Delay.TrvStationExclusion



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

theorem faceHead_of_stock {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Head l) :
    FaceHead F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The shared grammar includes every reset token, not only its reachable
live cases; INVALID spellings remain explicit in the upstream parser. -/
theorem query_stem (q : Query) : QueryStem (querySpell q) := by
  cases q with
  | reset μ p t =>
    cases t with
    | live k => exact live_reset_query μ p k
    | dormant s => exact dormant_reset_query μ p s
  | tail μ p k => exact tail_query μ p k
  | excursion μ p ph b f z n => exact excursion_query μ p ph b f z n

theorem query_rendered_stem (q : Query) (j : Fin 4) : QueryStem (framedQuery q j) := by
  have h := query_stem q
  unfold framedQuery Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem gate_rendered_stem (μ : Mode) (p : Parity) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  have h := gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem head_separated (s : String) (hs : Head s) : Separated s := by
  constructor
  · intro q j k
    exact Ne.symm ((hs.frame k).ne_query (query_rendered_stem q j))
  · intro μ p j k
    exact Ne.symm ((hs.frame k).ne_query (gate_rendered_stem μ p j))

end Tile.Construction.Passes.Delay.DepositCatalogSources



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

theorem component_stock (j : Fin 4) :
    (trvComponent j).stock = Tile.Construction.Travel.TrvFamily.trvFamily.stock.image
        (Tile.Construction.Frames.Frozen.tile j) := by
  rw [trvComponent,Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame,Tile.Construction.Family.F0Four.trvTagged,
    Tile.Construction.Family.F0TaggedCore.plainTagged,Tile.Construction.Family.Family.stock_lift,
        Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact plain_frame_tile j t

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositTdnBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTdnBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Tdn.Core

theorem tdn_lo_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (n : Nat) :
    Head (Tile.Construction.Passes.Tdn.Core.lo j p n) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.northBase,
    Tile.Construction.Passes.Tdn.Core.parityName,Tile.Construction.Passes.Tdn.Core.stateName,
        Tile.Construction.Passes.Tdn.Core.passName] <;>
    (open Tile.Construction.Passes.Delay.Control in (
        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_guideIn_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Core.guideIn j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.guideIn]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_guideEdge_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (n : Fin 62) :
    Head (Tile.Construction.Passes.Tdn.Core.guideEdge j p n) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.guideEdge]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_guideFork_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Core.guideFork j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.guideFork]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_reset_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Core.resetStart j p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
      Tile.Construction.Passes.Tdn.Core.parityName,
    Tile.Construction.Passes.Tdn.Core.keyName]
  all_goals split_ifs <;> (open Tile.Construction.Passes.Delay.Control in (
                              (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                 ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                       (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_q6Launch_head (p : Bool) : Head (Tile.Construction.Passes.Tdn.Core.q6serLaunch p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase,
    Tile.Construction.Passes.Tdn.Core.parityName] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_nextLaunch_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
  split_ifs
  · exact tdn_lo_head _ _ _
  · exact tdn_q6Launch_head _

theorem tdn_shear_head (s : String) (n : Nat) : Head
    (Tile.Construction.Passes.Tdn.Core.shearSpelling s n) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.shearSpelling]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The family argument is checked at its literal constructor at each call;
arbitrary field payloads are then appended symbolically. -/
theorem tdn_baseLab_head (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    Head (Tile.Construction.Passes.Tdn.Station.baseLab family fields) := by
  have h := ((hf.append (String.intercalate "," fields)).append "]").append "]]"
  apply Head.of_prefix
  dsimp only [Tile.Construction.Passes.Tdn.Station.baseLab,
      Tile.Construction.Passes.Tdn.Core.northBase,
    Tile.Construction.Passes.Tdn.Station.rawLab]
  simpa only [String.append_assoc] using h

theorem tdn_localLab_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    Head (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) :=
        tdn_baseLab_head _ _ hf

theorem tdn_transitionLab_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    Head (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) :=
        tdn_baseLab_head _ _ hf

theorem tdn_bridgeLab_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (n : Fin 2) (outgoing : Bool) : Head (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n
        outgoing) := by
  dsimp only [Tile.Construction.Passes.Tdn.Station.bridgeLab]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_sa_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    Head (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  apply tdn_localLab_head
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Head g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Head g₁) (h₂ : Head g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Head g₁) (h₂ : Head g₂) (h₃ : Head g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Head incoming) (hedge : ∀ n, Head (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Head g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

/-- Route families are checked at their actual literal constructor. -/
theorem routeLabel_head (j : Pass) (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-" ++ family ++ "[")) :
    Head (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  apply Head.of_prefix
  have h := (((hf.append (String.intercalate "," fields)).append "]").append "#").append
    (keyName j)
  dsimp only [Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed]
  simpa only [String.append_assoc] using h

theorem tailEdge_head (j : Pass) (p : Bool) (i : Nat) :
    Head (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) := by
  dsimp only [Tile.Construction.Passes.Tdn.Route.tailEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem lowerEdge_head (j : Pass) (p : Bool) (first : Bool) (i : Nat) :
    Head (Tile.Construction.Passes.Tdn.Route.lowerEdge j p first i) := by
  dsimp only [Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem westEdge_head (j : Pass) (p : Bool) (i : Nat) :
    Head (Tile.Construction.Passes.Tdn.Route.westEdge j p i) := by
  dsimp only [Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem headEdge_head (j : Pass) (p : Bool) (i : Nat) :
    Head (Tile.Construction.Passes.Tdn.Route.headEdge j p i) := by
  dsimp only [Tile.Construction.Passes.Tdn.Route.headEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tailFork_head (j : Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Route.tailFork j p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed,parityName,keyName]
  all_goals simp only [Bool.false_eq_true,↓reduceIte,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  all_goals split_ifs <;> (open Tile.Construction.Passes.Delay.Control in (
                              (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                 ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                       (by decide +kernel))) | apply PrefixHead.append)))))))

theorem lowerStart_head (j : Pass) (p : Bool) (first : Bool) :
    Head (Tile.Construction.Passes.Tdn.Route.lowerStart j p first) := by
  apply routeLabel_head
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem westIn_head (j : Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Route.westIn j p) := by
  apply routeLabel_head
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem westArrive_head (j : Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Route.westArrive j p) := by
  apply routeLabel_head
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem upperStart_head (j : Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Route.upperStart j p) := by
  apply routeLabel_head
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact tdn_lo_head _ _ _
                                                                                              | exact tdn_nextLaunch_head _ _
                                                                                              | exact tdn_shear_head _ _
                                                                                              | exact tdn_guideIn_head _ _
                                                                                              | exact tdn_guideEdge_head _ _ _
                                                                                              | exact tdn_guideFork_head _ _
                                                                                              | exact tdn_reset_head _ _
                                                                                              | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                       ← String.append_assoc, String.reduceAppend]
                                                                                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                         exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                             (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                              | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                            ← String.append_assoc, String.reduceAppend]
                                                                                                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                  (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                              | exact tdn_sa_head _ _ _
                                                                                              | exact tdn_bridgeLab_head _ _ _ _ _
                                                                                              | exact tailEdge_head _ _ _
                                                                                              | exact tailFork_head _ _
                                                                                              | exact lowerStart_head _ _ _
                                                                                              | exact lowerEdge_head _ _ _ _
                                                                                              | exact westIn_head _ _
                                                                                              | exact westEdge_head _ _ _
                                                                                              | exact westArrive_head _ _
                                                                                              | exact upperStart_head _ _
                                                                                              | exact headEdge_head _ _ _
                                                                                              | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> ((
                               repeat (with_reducible first
                                   | apply tile2_TS
                                   | apply tile3_TS
                                   | apply ite_TS
                                   | apply withFace_TS
                                   | exact OS_none
                                   | apply OS_some
                                   | exact tdn_lo_head _ _ _
                                   | exact tdn_nextLaunch_head _ _
                                   | exact tdn_shear_head _ _
                                   | exact tdn_guideIn_head _ _
                                   | exact tdn_guideEdge_head _ _ _
                                   | exact tdn_guideFork_head _ _
                                   | exact tdn_reset_head _ _
                                   | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                            ← String.append_assoc, String.reduceAppend]
                                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                  (by decide +kernel))) | apply PrefixHead.append)))))
                                   | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
                                   | exact tdn_sa_head _ _ _
                                   | exact tdn_bridgeLab_head _ _ _ _ _
                                   | exact tailEdge_head _ _ _
                                   | exact tailFork_head _ _
                                   | exact lowerStart_head _ _ _
                                   | exact lowerEdge_head _ _ _ _
                                   | exact westIn_head _ _
                                   | exact westEdge_head _ _ _
                                   | exact westArrive_head _ _
                                   | exact upperStart_head _ _
                                   | exact headEdge_head _ _ _
                                   | assumption)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                    repeat (with_reducible first
                                                                        | apply tile2_TS
                                                                        | apply tile3_TS
                                                                        | apply ite_TS
                                                                        | apply withFace_TS
                                                                        | exact OS_none
                                                                        | apply OS_some
                                                                        | exact tdn_lo_head _ _ _
                                                                        | exact tdn_nextLaunch_head _ _
                                                                        | exact tdn_shear_head _ _
                                                                        | exact tdn_guideIn_head _ _
                                                                        | exact tdn_guideEdge_head _ _ _
                                                                        | exact tdn_guideFork_head _ _
                                                                        | exact tdn_reset_head _ _
                                                                        | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                 ← String.append_assoc, String.reduceAppend]
                                                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
                                                                        | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                      ← String.append_assoc, String.reduceAppend]
                                                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                                                        | exact tdn_sa_head _ _ _
                                                                        | exact tdn_bridgeLab_head _ _ _ _ _
                                                                        | exact tailEdge_head _ _ _
                                                                        | exact tailFork_head _ _
                                                                        | exact lowerStart_head _ _ _
                                                                        | exact lowerEdge_head _ _ _ _
                                                                        | exact westIn_head _ _
                                                                        | exact westEdge_head _ _ _
                                                                        | exact westArrive_head _ _
                                                                        | exact upperStart_head _ _
                                                                        | exact headEdge_head _ _ _
                                                                        | assumption)))
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    ((
        repeat (with_reducible first
            | apply tile2_TS
            | apply tile3_TS
            | apply ite_TS
            | apply withFace_TS
            | exact OS_none
            | apply OS_some
            | exact tdn_lo_head _ _ _
            | exact tdn_nextLaunch_head _ _
            | exact tdn_shear_head _ _
            | exact tdn_guideIn_head _ _
            | exact tdn_guideEdge_head _ _ _
            | exact tdn_guideFork_head _ _
            | exact tdn_reset_head _ _
            | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))
            | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                          ← String.append_assoc, String.reduceAppend]
                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                (by decide +kernel))) | apply PrefixHead.append)))))
            | exact tdn_sa_head _ _ _
            | exact tdn_bridgeLab_head _ _ _ _ _
            | exact tailEdge_head _ _ _
            | exact tailFork_head _ _
            | exact lowerStart_head _ _ _
            | exact lowerEdge_head _ _ _ _
            | exact westIn_head _ _
            | exact westEdge_head _ _ _
            | exact westArrive_head _ _
            | exact upperStart_head _ _
            | exact headEdge_head _ _ _
            | assumption)))
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                     repeat (with_reducible first
                                                                                         | apply tile2_TS
                                                                                         | apply tile3_TS
                                                                                         | apply ite_TS
                                                                                         | apply withFace_TS
                                                                                         | exact OS_none
                                                                                         | apply OS_some
                                                                                         | exact tdn_lo_head _ _ _
                                                                                         | exact tdn_nextLaunch_head _ _
                                                                                         | exact tdn_shear_head _ _
                                                                                         | exact tdn_guideIn_head _ _
                                                                                         | exact tdn_guideEdge_head _ _ _
                                                                                         | exact tdn_guideFork_head _ _
                                                                                         | exact tdn_reset_head _ _
                                                                                         | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                  ← String.append_assoc, String.reduceAppend]
                                                                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                    exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                        (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                         | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                       ← String.append_assoc, String.reduceAppend]
                                                                                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                         exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                             (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                         | exact tdn_sa_head _ _ _
                                                                                         | exact tdn_bridgeLab_head _ _ _ _ _
                                                                                         | exact tailEdge_head _ _ _
                                                                                         | exact tailFork_head _ _
                                                                                         | exact lowerStart_head _ _ _
                                                                                         | exact lowerEdge_head _ _ _ _
                                                                                         | exact westIn_head _ _
                                                                                         | exact westEdge_head _ _ _
                                                                                         | exact westArrive_head _ _
                                                                                         | exact upperStart_head _ _
                                                                                         | exact headEdge_head _ _ _
                                                                                         | assumption)))
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact tdn_lo_head _ _ _
                                                                                             | exact tdn_nextLaunch_head _ _
                                                                                             | exact tdn_shear_head _ _
                                                                                             | exact tdn_guideIn_head _ _
                                                                                             | exact tdn_guideEdge_head _ _ _
                                                                                             | exact tdn_guideFork_head _ _
                                                                                             | exact tdn_reset_head _ _
                                                                                             | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                      ← String.append_assoc, String.reduceAppend]
                                                                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                             | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                             | exact tdn_sa_head _ _ _
                                                                                             | exact tdn_bridgeLab_head _ _ _ _ _
                                                                                             | exact tailEdge_head _ _ _
                                                                                             | exact tailFork_head _ _
                                                                                             | exact lowerStart_head _ _ _
                                                                                             | exact lowerEdge_head _ _ _ _
                                                                                             | exact westIn_head _ _
                                                                                             | exact westEdge_head _ _ _
                                                                                             | exact westArrive_head _ _
                                                                                             | exact upperStart_head _ _
                                                                                             | exact headEdge_head _ _ _
                                                                                             | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · apply tdn_transitionLab_head; (open Tile.Construction.Passes.Delay.Control in (
                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                         ← String.append_assoc, String.reduceAppend]
                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                               (by decide +kernel))) | apply PrefixHead.append))))
  · split
    · apply tdn_transitionLab_head; (open Tile.Construction.Passes.Delay.Control in (
                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append))))
    · exact tdn_lo_head _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Bool) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                      repeat (with_reducible first
                                                                          | apply tile2_TS
                                                                          | apply tile3_TS
                                                                          | apply ite_TS
                                                                          | apply withFace_TS
                                                                          | exact OS_none
                                                                          | apply OS_some
                                                                          | exact tdn_lo_head _ _ _
                                                                          | exact tdn_nextLaunch_head _ _
                                                                          | exact tdn_shear_head _ _
                                                                          | exact tdn_guideIn_head _ _
                                                                          | exact tdn_guideEdge_head _ _ _
                                                                          | exact tdn_guideFork_head _ _
                                                                          | exact tdn_reset_head _ _
                                                                          | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))
                                                                          | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                              (by decide +kernel))) | apply PrefixHead.append)))))
                                                                          | exact tdn_sa_head _ _ _
                                                                          | exact tdn_bridgeLab_head _ _ _ _ _
                                                                          | exact tailEdge_head _ _ _
                                                                          | exact tailFork_head _ _
                                                                          | exact lowerStart_head _ _ _
                                                                          | exact lowerEdge_head _ _ _ _
                                                                          | exact westIn_head _ _
                                                                          | exact westEdge_head _ _ _
                                                                          | exact westArrive_head _ _
                                                                          | exact upperStart_head _ _
                                                                          | exact headEdge_head _ _ _
                                                                          | assumption)))
  · subst hm; (try dsimp only); ((
                                    repeat (with_reducible first
                                        | apply tile2_TS
                                        | apply tile3_TS
                                        | apply ite_TS
                                        | apply withFace_TS
                                        | exact OS_none
                                        | apply OS_some
                                        | exact tdn_lo_head _ _ _
                                        | exact tdn_nextLaunch_head _ _
                                        | exact tdn_shear_head _ _
                                        | exact tdn_guideIn_head _ _
                                        | exact tdn_guideEdge_head _ _ _
                                        | exact tdn_guideFork_head _ _
                                        | exact tdn_reset_head _ _
                                        | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
                                        | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                      ← String.append_assoc, String.reduceAppend]
                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                        | exact tdn_sa_head _ _ _
                                        | exact tdn_bridgeLab_head _ _ _ _ _
                                        | exact tailEdge_head _ _ _
                                        | exact tailFork_head _ _
                                        | exact lowerStart_head _ _ _
                                        | exact lowerEdge_head _ _ _ _
                                        | exact westIn_head _ _
                                        | exact westEdge_head _ _ _
                                        | exact westArrive_head _ _
                                        | exact upperStart_head _ _
                                        | exact headEdge_head _ _ _
                                        | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Bool) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact tdn_lo_head _ _ _
          | exact tdn_nextLaunch_head _ _
          | exact tdn_shear_head _ _
          | exact tdn_guideIn_head _ _
          | exact tdn_guideEdge_head _ _ _
          | exact tdn_guideFork_head _ _
          | exact tdn_reset_head _ _
          | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))
          | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                        ← String.append_assoc, String.reduceAppend]
                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                              (by decide +kernel))) | apply PrefixHead.append)))))
          | exact tdn_sa_head _ _ _
          | exact tdn_bridgeLab_head _ _ _ _ _
          | exact tailEdge_head _ _ _
          | exact tailFork_head _ _
          | exact lowerStart_head _ _ _
          | exact lowerEdge_head _ _ _ _
          | exact westIn_head _ _
          | exact westEdge_head _ _ _
          | exact westArrive_head _ _
          | exact upperStart_head _ _
          | exact headEdge_head _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Bool) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact tdn_lo_head _ _ _
                                      | exact tdn_nextLaunch_head _ _
                                      | exact tdn_shear_head _ _
                                      | exact tdn_guideIn_head _ _
                                      | exact tdn_guideEdge_head _ _ _
                                      | exact tdn_guideFork_head _ _
                                      | exact tdn_reset_head _ _
                                      | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                               ← String.append_assoc, String.reduceAppend]
                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                                      | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                    ← String.append_assoc, String.reduceAppend]
                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                          (by decide +kernel))) | apply PrefixHead.append)))))
                                      | exact tdn_sa_head _ _ _
                                      | exact tdn_bridgeLab_head _ _ _ _ _
                                      | exact tailEdge_head _ _ _
                                      | exact tailFork_head _ _
                                      | exact lowerStart_head _ _ _
                                      | exact lowerEdge_head _ _ _ _
                                      | exact westIn_head _ _
                                      | exact westEdge_head _ _ _
                                      | exact westArrive_head _ _
                                      | exact upperStart_head _ _
                                      | exact headEdge_head _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Bool) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact tdn_lo_head _ _ _
                                      | exact tdn_nextLaunch_head _ _
                                      | exact tdn_shear_head _ _
                                      | exact tdn_guideIn_head _ _
                                      | exact tdn_guideEdge_head _ _ _
                                      | exact tdn_guideFork_head _ _
                                      | exact tdn_reset_head _ _
                                      | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                               ← String.append_assoc, String.reduceAppend]
                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                                      | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                    ← String.append_assoc, String.reduceAppend]
                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                          (by decide +kernel))) | apply PrefixHead.append)))))
                                      | exact tdn_sa_head _ _ _
                                      | exact tdn_bridgeLab_head _ _ _ _ _
                                      | exact tailEdge_head _ _ _
                                      | exact tailFork_head _ _
                                      | exact lowerStart_head _ _ _
                                      | exact lowerEdge_head _ _ _ _
                                      | exact westIn_head _ _
                                      | exact westEdge_head _ _ _
                                      | exact westArrive_head _ _
                                      | exact upperStart_head _ _
                                      | exact headEdge_head _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; ((
                                repeat (with_reducible first
                                    | apply tile2_TS
                                    | apply tile3_TS
                                    | apply ite_TS
                                    | apply withFace_TS
                                    | exact OS_none
                                    | apply OS_some
                                    | exact tdn_lo_head _ _ _
                                    | exact tdn_nextLaunch_head _ _
                                    | exact tdn_shear_head _ _
                                    | exact tdn_guideIn_head _ _
                                    | exact tdn_guideEdge_head _ _ _
                                    | exact tdn_guideFork_head _ _
                                    | exact tdn_reset_head _ _
                                    | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                             ← String.append_assoc, String.reduceAppend]
                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))
                                    | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                  ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                    exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                        (by decide +kernel))) | apply PrefixHead.append)))))
                                    | exact tdn_sa_head _ _ _
                                    | exact tdn_bridgeLab_head _ _ _ _ _
                                    | exact tailEdge_head _ _ _
                                    | exact tailFork_head _ _
                                    | exact lowerStart_head _ _ _
                                    | exact lowerEdge_head _ _ _ _
                                    | exact westIn_head _ _
                                    | exact westEdge_head _ _ _
                                    | exact westArrive_head _ _
                                    | exact upperStart_head _ _
                                    | exact headEdge_head _ _ _
                                    | assumption))))

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Bool) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact tdn_lo_head _ _ _
          | exact tdn_nextLaunch_head _ _
          | exact tdn_shear_head _ _
          | exact tdn_guideIn_head _ _
          | exact tdn_guideEdge_head _ _ _
          | exact tdn_guideFork_head _ _
          | exact tdn_reset_head _ _
          | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))
          | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                        ← String.append_assoc, String.reduceAppend]
                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                              (by decide +kernel))) | apply PrefixHead.append)))))
          | exact tdn_sa_head _ _ _
          | exact tdn_bridgeLab_head _ _ _ _ _
          | exact tailEdge_head _ _ _
          | exact tailFork_head _ _
          | exact lowerStart_head _ _ _
          | exact lowerEdge_head _ _ _ _
          | exact westIn_head _ _
          | exact westEdge_head _ _ _
          | exact westArrive_head _ _
          | exact upperStart_head _ _
          | exact headEdge_head _ _ _
          | assumption)))

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only
                          [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact tdn_lo_head _ _ _
                                                                                             | exact tdn_nextLaunch_head _ _
                                                                                             | exact tdn_shear_head _ _
                                                                                             | exact tdn_guideIn_head _ _
                                                                                             | exact tdn_guideEdge_head _ _ _
                                                                                             | exact tdn_guideFork_head _ _
                                                                                             | exact tdn_reset_head _ _
                                                                                             | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                      ← String.append_assoc, String.reduceAppend]
                                                                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                             | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                             | exact tdn_sa_head _ _ _
                                                                                             | exact tdn_bridgeLab_head _ _ _ _ _
                                                                                             | exact tailEdge_head _ _ _
                                                                                             | exact tailFork_head _ _
                                                                                             | exact lowerStart_head _ _ _
                                                                                             | exact lowerEdge_head _ _ _ _
                                                                                             | exact westIn_head _ _
                                                                                             | exact westEdge_head _ _ _
                                                                                             | exact westArrive_head _ _
                                                                                             | exact upperStart_head _ _
                                                                                             | exact headEdge_head _ _ _
                                                                                             | assumption)))

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> (dsimp only [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;> (try dsimp only)) <;>
          ((
              repeat (with_reducible first
                  | apply tile2_TS
                  | apply tile3_TS
                  | apply ite_TS
                  | apply withFace_TS
                  | exact OS_none
                  | apply OS_some
                  | exact tdn_lo_head _ _ _
                  | exact tdn_nextLaunch_head _ _
                  | exact tdn_shear_head _ _
                  | exact tdn_guideIn_head _ _
                  | exact tdn_guideEdge_head _ _ _
                  | exact tdn_guideFork_head _ _
                  | exact tdn_reset_head _ _
                  | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                  | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                ← String.append_assoc, String.reduceAppend]
                                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                      (by decide +kernel))) | apply PrefixHead.append)))))
                  | exact tdn_sa_head _ _ _
                  | exact tdn_bridgeLab_head _ _ _ _ _
                  | exact tailEdge_head _ _ _
                  | exact tailFork_head _ _
                  | exact lowerStart_head _ _ _
                  | exact lowerEdge_head _ _ _ _
                  | exact westIn_head _ _
                  | exact westEdge_head _ _ _
                  | exact westArrive_head _ _
                  | exact upperStart_head _ _
                  | exact headEdge_head _ _ _
                  | assumption)))

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact tdn_lo_head _ _ _
          | exact tdn_nextLaunch_head _ _
          | exact tdn_shear_head _ _
          | exact tdn_guideIn_head _ _
          | exact tdn_guideEdge_head _ _ _
          | exact tdn_guideFork_head _ _
          | exact tdn_reset_head _ _
          | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))
          | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                        ← String.append_assoc, String.reduceAppend]
                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                              (by decide +kernel))) | apply PrefixHead.append)))))
          | exact tdn_sa_head _ _ _
          | exact tdn_bridgeLab_head _ _ _ _ _
          | exact tailEdge_head _ _ _
          | exact tailFork_head _ _
          | exact lowerStart_head _ _ _
          | exact lowerEdge_head _ _ _ _
          | exact westIn_head _ _
          | exact westEdge_head _ _ _
          | exact westArrive_head _ _
          | exact upperStart_head _ _
          | exact headEdge_head _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Bool) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (tdn_reset_head _ _) (tailEdge_head _ _)
        (fun d g h => by cases h; exact tailFork_head _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact tdn_lo_head _ _ _
                                             | exact tdn_nextLaunch_head _ _
                                             | exact tdn_shear_head _ _
                                             | exact tdn_guideIn_head _ _
                                             | exact tdn_guideEdge_head _ _ _
                                             | exact tdn_guideFork_head _ _
                                             | exact tdn_reset_head _ _
                                             | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                      ← String.append_assoc, String.reduceAppend]
                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                             | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                           ← String.append_assoc, String.reduceAppend]
                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                                             | exact tdn_sa_head _ _ _
                                             | exact tdn_bridgeLab_head _ _ _ _ _
                                             | exact tailEdge_head _ _ _
                                             | exact tailFork_head _ _
                                             | exact lowerStart_head _ _ _
                                             | exact lowerEdge_head _ _ _ _
                                             | exact westIn_head _ _
                                             | exact westEdge_head _ _ _
                                             | exact westArrive_head _ _
                                             | exact upperStart_head _ _
                                             | exact headEdge_head _ _ _
                                             | assumption)))
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_head _ _ _) (lowerEdge_head _ _ _)
        (fun d g h => by cases h; exact westIn_head _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_head _ _ _) (lowerEdge_head _ _ _)
        (fun d g h => by cases h; exact westIn_head _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact tdn_lo_head _ _ _
                                             | exact tdn_nextLaunch_head _ _
                                             | exact tdn_shear_head _ _
                                             | exact tdn_guideIn_head _ _
                                             | exact tdn_guideEdge_head _ _ _
                                             | exact tdn_guideFork_head _ _
                                             | exact tdn_reset_head _ _
                                             | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                      ← String.append_assoc, String.reduceAppend]
                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                             | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                           ← String.append_assoc, String.reduceAppend]
                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                                             | exact tdn_sa_head _ _ _
                                             | exact tdn_bridgeLab_head _ _ _ _ _
                                             | exact tailEdge_head _ _ _
                                             | exact tailFork_head _ _
                                             | exact lowerStart_head _ _ _
                                             | exact lowerEdge_head _ _ _ _
                                             | exact westIn_head _ _
                                             | exact westEdge_head _ _ _
                                             | exact westArrive_head _ _
                                             | exact upperStart_head _ _
                                             | exact headEdge_head _ _ _
                                             | assumption)))
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact tdn_lo_head _ _ _
                                             | exact tdn_nextLaunch_head _ _
                                             | exact tdn_shear_head _ _
                                             | exact tdn_guideIn_head _ _
                                             | exact tdn_guideEdge_head _ _ _
                                             | exact tdn_guideFork_head _ _
                                             | exact tdn_reset_head _ _
                                             | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                      ← String.append_assoc, String.reduceAppend]
                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                             | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                           ← String.append_assoc, String.reduceAppend]
                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                                             | exact tdn_sa_head _ _ _
                                             | exact tdn_bridgeLab_head _ _ _ _ _
                                             | exact tailEdge_head _ _ _
                                             | exact tailFork_head _ _
                                             | exact lowerStart_head _ _ _
                                             | exact lowerEdge_head _ _ _ _
                                             | exact westIn_head _ _
                                             | exact westEdge_head _ _ _
                                             | exact westArrive_head _ _
                                             | exact upperStart_head _ _
                                             | exact headEdge_head _ _ _
                                             | assumption)))
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_head _ _) (headEdge_head _ _)
        (fun d g h => by cases h; exact tdn_nextLaunch_head _ _)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TS (j : Pass) (p : Bool) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> dsimp only [baseTile,clearAndSet]
  all_goals (try split_ifs) <;> first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact tdn_shear_head _ _
          | (dsimp only [shearLabel]; exact tdn_shear_head _ _)
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                 repeat (with_reducible first
                                                                                     | apply tile2_TS
                                                                                     | apply tile3_TS
                                                                                     | apply ite_TS
                                                                                     | apply withFace_TS
                                                                                     | exact OS_none
                                                                                     | apply OS_some
                                                                                     | exact tdn_lo_head _ _ _
                                                                                     | exact tdn_nextLaunch_head _ _
                                                                                     | exact tdn_shear_head _ _
                                                                                     | exact tdn_guideIn_head _ _
                                                                                     | exact tdn_guideEdge_head _ _ _
                                                                                     | exact tdn_guideFork_head _ _
                                                                                     | exact tdn_reset_head _ _
                                                                                     | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                           (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                              ← String.append_assoc, String.reduceAppend]
                                                                                                            repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                    (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | exact tdn_sa_head _ _ _
                                                                                     | exact tdn_bridgeLab_head _ _ _ _ _
                                                                                     | exact tailEdge_head _ _ _
                                                                                     | exact tailFork_head _ _
                                                                                     | exact lowerStart_head _ _ _
                                                                                     | exact lowerEdge_head _ _ _ _
                                                                                     | exact westIn_head _ _
                                                                                     | exact westEdge_head _ _ _
                                                                                     | exact westArrive_head _ _
                                                                                     | exact upperStart_head _ _
                                                                                     | exact headEdge_head _ _ _
                                                                                     | assumption)))

theorem stock_TS_of_gen {F : Tile.Construction.Family.Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

theorem component_head : FaceHead Tile.Construction.Family.F0Tdn.componentFamily := by
  apply faceHead_of_stock
  exact component_stock_TS

theorem tdn_foreign (j : Fin 4) : Foreign (tdnComponent j) := by
  apply foreign_framed
  intro i e s h
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
        (Tile.Construction.Family.F0Tdn.componentFamily.gen i))) e = some s at h
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
      Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a,j,head_separated a (component_head i _ a ha),?_⟩
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using he

end Tile.Construction.Passes.Delay.DepositTdnBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositTdmBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTdmBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

theorem modeSpell_stem {a : String} (h : PrefixHead a) (μ : Mode) : PrefixHead (modeSpell μ a) :=
  h.append _

theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  have h := ((((hf.append (String.intercalate "," fields)).append "]").append "]]").append
    (if μ then "~T" else "~D"))
  simpa only [Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
      modeSpell,
    String.append_assoc] using h

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  baseLab_stem _ _ _ hf

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ hf

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.lo j μ p k) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.North.lo,
      Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
        Tile.Construction.Passes.Tdm.North.stateName,
    parityName,passName,modeSpell]
  all_goals simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.sa j μ p b) := by
  apply localLab_stem
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : PrefixHead (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n
        o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    PrefixHead (guidePortSpell j p g) := by
  cases g <;> dsimp only [guidePortSpell] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                     ← String.append_assoc, String.reduceAppend]
                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                           (by decide +kernel))) | apply PrefixHead.append))))

theorem shearSpelling_stem (c : String) (k : Nat) :
    PrefixHead (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName]
  all_goals apply modeSpell_stem
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem delay_lo_stem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState) (n : Nat) :
    PrefixHead (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := by
  have he : (Tile.Construction.Passes.Delay.Control.Parity.even ==
      Tile.Construction.Passes.Delay.Control.Parity.even) = true := rfl
  have ho : (Tile.Construction.Passes.Delay.Control.Parity.odd ==
      Tile.Construction.Passes.Delay.Control.Parity.even) = false := rfl
  cases p <;> cases hv : s.val <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase,
          Tile.Construction.Passes.Delay.Control.sourceStateName,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  all_goals simp only [he,ho,↓reduceIte,Tile.Construction.Passes.Delay.Control.stateName,hv]
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact delay_lo_stem _ _ _ _

theorem tailFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.tailFork j μ p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
      Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
    Tile.Construction.Passes.Tdm.RouteFamily.keyed,
        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName]
  all_goals simp only [String.intercalate_singleton]
  all_goals apply modeSpell_stem
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : PrefixHead g₁)
    (h₂ : PrefixHead g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : PrefixHead g₁) (h₂ : PrefixHead g₂) (h₃ : PrefixHead g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : PrefixHead g) :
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

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, PrefixHead (f a))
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
    (hin : PrefixHead incoming) (hedge : ∀ n, PrefixHead (edge n)) (hg : PrefixHead g) :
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

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                              (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                             ← String.append_assoc, String.reduceAppend]
                                                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | exact bridgeLab_stem _ _ _ _ _ _
                                                                                     | exact shearSpelling_stem _ _
                                                                                     | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                          ← String.append_assoc, String.reduceAppend]
                                                                                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                               ← String.append_assoc, String.reduceAppend]
                                                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ((
          repeat (with_reducible first
              | exact MovesStem.nil
              | apply MovesStem.cons
              | apply MovesStem.append
              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                     repeat (with_reducible first
                         | assumption
                         | apply ite_stem
                         | apply withFace_none_stem
                         | apply withFace_some_stem
                         | apply tile2_stem
                         | apply tile3_stem
                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                               with_reducible first
                       | exact lo_stem _ _ _ _
                       | exact sa_stem _ _ _ _
                       | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                          ← String.append_assoc, String.reduceAppend]
                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                (by decide +kernel))) | apply PrefixHead.append)))))
                       | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                               ← String.append_assoc, String.reduceAppend]
                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                       | exact bridgeLab_stem _ _ _ _ _ _
                       | exact shearSpelling_stem _ _
                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
    · dsimp only; ((
                      repeat (with_reducible first
                          | assumption
                          | apply ite_stem
                          | apply withFace_none_stem
                          | apply withFace_some_stem
                          | apply tile2_stem
                          | apply tile3_stem
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                with_reducible first
                        | exact lo_stem _ _ _ _
                        | exact sa_stem _ _ _ _
                        | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                        | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                ← String.append_assoc, String.reduceAppend]
                                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                      (by decide +kernel))) | apply PrefixHead.append)))))
                        | exact bridgeLab_stem _ _ _ _ _ _
                        | exact shearSpelling_stem _ _
                        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                          ← String.append_assoc, String.reduceAppend]
                                                                                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                               ← String.append_assoc, String.reduceAppend]
                                                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · ((
        with_reducible first
            | exact lo_stem _ _ _ _
            | exact sa_stem _ _ _ _
            | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                               ← String.append_assoc, String.reduceAppend]
                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                     (by decide +kernel))) | apply PrefixHead.append)))))
            | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                    ← String.append_assoc, String.reduceAppend]
                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                          (by decide +kernel))) | apply PrefixHead.append)))))
            | exact bridgeLab_stem _ _ _ _ _ _
            | exact shearSpelling_stem _ _
            | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))
  · split <;> ((
                  with_reducible first
                      | exact lo_stem _ _ _ _
                      | exact sa_stem _ _ _ _
                      | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                         ← String.append_assoc, String.reduceAppend]
                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                               (by decide +kernel))) | apply PrefixHead.append)))))
                      | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           (try simp only [Bool.false_eq_true, ↓reduceIte,
                                              ← String.append_assoc, String.reduceAppend]
                                            repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                    (by decide +kernel))) | apply PrefixHead.append)))))
                      | exact bridgeLab_stem _ _ _ _ _ _
                      | exact shearSpelling_stem _ _
                      | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                              (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                             ← String.append_assoc, String.reduceAppend]
                                                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | exact bridgeLab_stem _ _ _ _ _ _
                                                                                     | exact shearSpelling_stem _ _
                                                                                     | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))
        | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                ← String.append_assoc, String.reduceAppend]
                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                      (by decide +kernel))) | apply PrefixHead.append)))))
        | exact bridgeLab_stem _ _ _ _ _ _
        | exact shearSpelling_stem _ _
        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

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
      | (apply hp; ((
                       repeat (with_reducible first
                           | assumption
                           | apply ite_stem
                           | apply withFace_none_stem
                           | apply withFace_some_stem
                           | apply tile2_stem
                           | apply tile3_stem
                           | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                 with_reducible first
                         | exact lo_stem _ _ _ _
                         | exact sa_stem _ _ _ _
                         | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                            ← String.append_assoc, String.reduceAppend]
                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                  (by decide +kernel))) | apply PrefixHead.append)))))
                         | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                 ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
                         | exact bridgeLab_stem _ _ _ _ _ _
                         | exact shearSpelling_stem _ _
                         | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))
        | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                ← String.append_assoc, String.reduceAppend]
                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                      (by decide +kernel))) | apply PrefixHead.append)))))
        | exact bridgeLab_stem _ _ _ _ _ _
        | exact shearSpelling_stem _ _
        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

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
  · change PrefixHead (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling i.1 i.2.1
      i.2.2)
    cases hp : i.2.2 <;> dsimp only [Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling]
    all_goals simp only [hp,parityName]
    all_goals apply modeSpell_stem
    all_goals (open Tile.Construction.Passes.Delay.Control in (
                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                     ← String.append_assoc, String.reduceAppend]
                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                           (by decide +kernel))) | apply PrefixHead.append))))

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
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
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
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
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact tailFork_stem _ _ _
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
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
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
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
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
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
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
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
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
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact tailFork_stem _ _ _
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
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact tailFork_stem _ _ _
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
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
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
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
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
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))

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

/-- All physical source generators of the installed TDM component have a
literal prefix incomparable with every DELAY boundary query. -/
theorem component_head : FaceHead Tile.Construction.Passes.Tdm.PassFamily.componentFamily := by
  intro i e l h
  apply Head.of_prefix
  have hs := Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily i
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

theorem tdm_foreign (j : Fin 4) : Foreign (tdmComponent j) := by
  apply foreign_framed
  intro i e s h
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
        (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i))) e = some s at h
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
      Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a,j,head_separated a (component_head i _ a ha),?_⟩
  simpa only [frozen_eq_frame] using he

end Tile.Construction.Passes.Delay.DepositTdmBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem boundarySafe_separated (e : Direction 3) (s : String) (hs : Separated s) :
    BoundarySafe e s := ⟨hs.1,fun _ => hs.2⟩

theorem boundarySafe_head (e : Direction 3) (s : String)
    (hs : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head s) :
    BoundarySafe e s := boundarySafe_separated e s (head_separated s hs)

theorem movesIn_nil (P : Direction 3 → String → Prop) : MovesIn P [] := by
  intro m hm
  simp at hm

theorem movesIn_cons (P : Direction 3 → String → Prop)
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) : MovesIn P (a :: xs) ↔ FaceIn P a.2 ∧
        MovesIn P xs := by
  constructor
  · intro h
    exact ⟨h a (by simp),fun m hm => h m (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨ha,hxs⟩ m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ha
    · exact hxs m hm

theorem movesIn_append (P : Direction 3 → String → Prop)
    (xs ys : List Tile.Construction.Passes.Lift.Lft1Shear.Move) :
    MovesIn P (xs ++ ys) ↔ MovesIn P xs ∧ MovesIn P ys := by
  constructor
  · intro h
    exact ⟨fun m hm => h m (List.mem_append_left _ hm),
      fun m hm => h m (List.mem_append_right _ hm)⟩
  · rintro ⟨hx,hy⟩ m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hx m hm
    · exact hy m hm

theorem faceIn_setSome (P : Direction 3 → String → Prop) (t : PhysicalTile 3 String)
    (d : Direction 3) (s : String) (ht : FaceIn P t) (hs : P d s) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.setFace t d (some s)) := by
  intro e g h
  unfold Tile.Construction.Passes.Lift.Lft1Shear.setFace at h
  split_ifs at h with he
  · subst e
    cases h
    exact hs
  · exact ht e g h

theorem faceIn_setNone (P : Direction 3 → String → Prop) (t : PhysicalTile 3 String)
    (d : Direction 3) (ht : FaceIn P t) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.setFace t d none) := by
  intro e g h
  unfold Tile.Construction.Passes.Lift.Lft1Shear.setFace at h
  split at h
  · cases h
  · exact ht e g h

theorem faceIn_beforeBridge (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move) (g : String) (up : Bool)
        (ha : FaceIn P a.2) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a g up).2 :=
  faceIn_setSome P a.2 _ _ ha (hprivate _ _ _)

theorem faceIn_afterBridge (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move) (g : String) (up : Bool)
        (ha : FaceIn P a.2) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge a g up).2 :=
  faceIn_setSome P _ _ _ (faceIn_setNone P a.2 _ ha) (hprivate _ _ _)

theorem faceIn_bridgeTile (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (g : String) (up : Bool) (k : Fin 7) :
        FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile g up k) := by
  intro e s h
  unfold Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile at h
  split_ifs at h <;> cases h <;> exact hprivate _ _ _

theorem movesIn_bridgeMoves (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (a b : Tile.Construction.Passes.Lift.Lft1Shear.Move) (g : String) (up : Bool) :
    MovesIn P (Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves a b g up) := by
  intro m hm
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
  exact faceIn_bridgeTile P hprivate g up k

/-- The carried previous tile may already contain an incoming bridge edit.
The invariant therefore concerns that actual tile, not only oldPrev. -/
theorem shearGo_preserves (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (oldPrev shiftedPrev : Tile.Construction.Passes.Lift.Lft1Shear.Move)
        (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (hprev : FaceIn P shiftedPrev.2) (hxs : MovesIn P xs) :
    MovesIn P (Tile.Construction.Passes.Lift.Lft1Shear.shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil =>
    exact (movesIn_cons P shiftedPrev []).mpr ⟨hprev,movesIn_nil P⟩
  | cons cur rest ih =>
    obtain ⟨hcur,hrest⟩ := (movesIn_cons P cur rest).mp hxs
    simp only [Tile.Construction.Passes.Lift.Lft1Shear.shearGo]
    split_ifs
    · apply (movesIn_cons P _ _).mpr
      refine ⟨faceIn_beforeBridge P hprivate _ _ _ hprev,?_⟩
      apply (movesIn_append P _ _).mpr
      exact ⟨movesIn_bridgeMoves P hprivate _ _ _ _,
        ih _ _ (faceIn_afterBridge P hprivate _ _ _ hcur) hrest⟩
    · apply (movesIn_cons P _ _).mpr
      refine ⟨faceIn_beforeBridge P hprivate _ _ _ hprev,?_⟩
      apply (movesIn_append P _ _).mpr
      exact ⟨movesIn_bridgeMoves P hprivate _ _ _ _,
        ih _ _ (faceIn_afterBridge P hprivate _ _ _ hcur) hrest⟩
    · exact (movesIn_cons P _ _).mpr ⟨hprev,ih _ _ hcur hrest⟩

theorem shearMoves_preserves (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) (hxs : MovesIn P xs) :
    MovesIn P (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs) := by
  cases xs with
  | nil => exact movesIn_nil P
  | cons a rest =>
    obtain ⟨ha,hr⟩ := (movesIn_cons P a rest).mp hxs
    exact shearGo_preserves P hprivate a (Tile.Construction.Passes.Lift.Lft1Shear.shifted a) rest ha
        hr

theorem setLastLaunch_preserves (P : Direction 3 → String → Prop)
    (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) (s : String) (hs : P zp s)
        (hxs : MovesIn P xs) :
    MovesIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs s) := by
  induction xs with
  | nil => exact movesIn_nil P
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := (movesIn_cons P a rest).mp hxs
    cases rest with
    | nil =>
      exact (movesIn_cons P _ []).mpr
        ⟨faceIn_setSome P a.2 zp s ha hs,movesIn_nil P⟩
    | cons b tail => exact (movesIn_cons P a _).mpr ⟨ha,ih hr⟩

theorem shear_private_safe (e : Direction 3) (g : String) (k : Nat) :
    BoundarySafe e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k) := by
  apply boundarySafe_head
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  ((
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem boundarySafe_shear (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (hxs : MovesIn BoundarySafe xs) :
    MovesIn BoundarySafe (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs) :=
  shearMoves_preserves BoundarySafe shear_private_safe xs hxs

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositLiftBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositLiftBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

open Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Select.StoreSpelling

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.row Tile.Construction.Passes.Lift.Lft1Control.stateName
  Tile.Construction.Passes.Lift.Lft1Control.sourceStateName Tile.Construction.Passes.Lift.Lft1Control.written Tile.Construction.Passes.Lift.Lft1Control.step
  Tile.Construction.Passes.Lift.Lft1Control.finalKey

theorem Stable.literal (pre : String) (hp : PrefixHead pre)
    (hlong : NoStartIn pre "LFT1.END.LFT1D") (hshort : NoStartIn pre "LFT1D") :
    Stable pre := ⟨pre,"",by simp,hp,hlong,hshort⟩

theorem Stable.append {s : String} (h : Stable s) (x : String) : Stable (s ++ x) := by
  obtain ⟨pre,rest,rfl,hp,hlong,hshort⟩ := h
  exact ⟨pre,rest ++ x,String.append_assoc ..,hp,hlong,hshort⟩

theorem stable_spellSafe {s : String} (h : Stable s) : SpellSafe s := by
  obtain ⟨pre,rest,rfl,hp,hlong,hshort⟩ := h
  refine ⟨hp.append _,?_⟩
  intro j μ
  obtain ⟨t1,h1⟩ := replace_keep pre rest "LFT1.END.LFT1D"
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hlong
  obtain ⟨t2,h2⟩ := replace_keep pre t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j)
    (by decide) hshort
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell,
    Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  rw [h1,h2]
  exact ((hp.append t2).append "~").append _

/-- A short key is replaced after a fixed source prefix. The complete
known prefix guards against a partial longer match across its boundary. -/
theorem short_key_spellSafe (A Q tail : String)
    (hp : PrefixHead (A ++ "LFT"))
    (hlong : NoStartIn (A ++ "LFT1D" ++ Q) "LFT1.END.LFT1D")
    (hA : NoStartIn A "LFT1D") (hQ : NoStartIn Q "LFT1D") :
    SpellSafe (A ++ "LFT1D" ++ Q ++ tail) := by
  have hsplit : A ++ "LFT1D" = (A ++ "LFT") ++ "1D" := by
    rw [show "LFT1D" = "LFT" ++ "1D" by decide,String.append_assoc]
  refine ⟨by rw [hsplit]; exact ((hp.append _).append _).append _,?_⟩
  intro j μ
  obtain ⟨t1,h1⟩ := replace_keep (A ++ "LFT1D" ++ Q) tail "LFT1.END.LFT1D"
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hlong
  obtain ⟨t2,h2⟩ := replace_hit_keep A "LFT1D" Q t1
    (Tile.Construction.Passes.Lift.CopyFamily.passKey j) (by decide) hA hQ
  have hout : (A ++ "LFT1D" ++ Q ++ t1).replace "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j) =
      A ++ (Tile.Construction.Passes.Lift.CopyFamily.passKey j ++ (Q ++ t2)) := by
    simpa only [String.append_assoc] using h2
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell,
    Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  rw [h1,hout]
  have hh := ((((hp.append (toString (j.val+2))).append Q).append t2).append "~").append
    (Tile.Construction.Passes.Lift.CopyFamily.modeName μ)
  simpa only [Tile.Construction.Passes.Lift.CopyFamily.passKey,Tile.Construction.Passes.Lift.CopyFamily.passNumber,String.append_assoc] using hh

/-- A final-D state token is the longer first replacement. Its produced
dot immediately separates it from the second replacement pattern. -/
theorem finalD_spellSafe (A Q tail : String)
    (hp : PrefixHead (A ++ "LFT"))
    (hA : NoStartIn A "LFT1.END.LFT1D") (hQ : NoStartIn Q "LFT1.END.LFT1D")
    (hshort : NoStartIn (A ++ "LFT.") "LFT1D") :
    SpellSafe (A ++ "LFT1.END.LFT1D" ++ Q ++ tail) := by
  have hsplit : A ++ "LFT1.END.LFT1D" = (A ++ "LFT") ++ "1.END.LFT1D" := by
    rw [show "LFT1.END.LFT1D" = "LFT" ++ "1.END.LFT1D" by decide,String.append_assoc]
  refine ⟨by rw [hsplit]; exact ((hp.append _).append _).append _,?_⟩
  intro j μ
  obtain ⟨t1,h1⟩ := replace_hit_keep A "LFT1.END.LFT1D" Q tail
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hA hQ
  have hlong : (A ++ "LFT1.END.LFT1D" ++ Q ++ tail).replace "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) =
      (A ++ "LFT.") ++ (toString (j.val+2) ++ Q ++ t1) := by
    simpa only [Tile.Construction.Passes.Lift.CopyFamily.passName,Tile.Construction.Passes.Lift.CopyFamily.passNumber,String.append_assoc] using h1
  obtain ⟨t2,h2⟩ := replace_keep (A ++ "LFT.") (toString (j.val+2) ++ Q ++ t1)
    "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j) (by decide) hshort
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell,
    Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  rw [hlong,h2]
  simpa only [show "LFT." = "LFT" ++ "." by decide,String.append_assoc] using
    ((((hp.append ".").append t2).append "~").append (Tile.Construction.Passes.Lift.CopyFamily.modeName μ))

theorem lo_formula (p : Parity) (s : State) (n : Nat) :
    northPortSpell (.lo p s n) = loPrefix p ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s ++
      "," ++ toString n ++ "]]]" := by
  dsimp only [northPortSpell,northBase,Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,loPrefix]
  rw [show "]]]" = "]" ++ "]]" by decide]
  rw [show "c43-r1-north[north17[base,lo[" = "c43-r1-north[north17[base," ++ "lo[" by decide]
  simp only [String.append_assoc]

theorem lo_finalD_safe (p : Parity) (n : Nat) :
    SpellSafe (loPrefix p ++ "LFT1.END.LFT1D" ++ "," ++ toString n ++ "]]]") := by
  have h := finalD_spellSafe (loPrefix p) "," (toString n ++ "]]]")
    (by cases p <;> dsimp only [loPrefix,paritySpell] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
    (by cases p <;> decide) (by decide) (by cases p <;> decide)
  simpa only [String.append_assoc] using h

theorem northPort_safe (port : NorthPort) : SpellSafe (northPortSpell port) := by
  cases port with
  | lo p s n =>
    rw [lo_formula]
    unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
    cases hn : Tile.Construction.Passes.Lift.Lft1Control.stateName s with
    | q i =>
      cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,loPrefix,paritySpell] <;>
        ((
            (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                               ← String.append_assoc, String.reduceAppend]
                                                                                                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                     (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
    | header =>
      cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,loPrefix,paritySpell] <;>
        ((
            (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                               ← String.append_assoc, String.reduceAppend]
                                                                                                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                     (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
    | final key =>
      cases key with
      | D => exact lo_finalD_safe p n
      | T =>
        cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey,loPrefix,paritySpell] <;> ((
                                                                                                 (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                                                                    ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                                                          (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
      | dormantBad =>
        cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey,loPrefix,paritySpell] <;> ((
                                                                                                 (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                                                                    ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                                                          (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
  | _ =>
    dsimp only [northPortSpell,northBase]
    ((
        (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                 (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem guidePort_safe (p : Parity) (s : State) (port : GuidePort) :
    SpellSafe (guidePortSpell p s port) := by
  cases port <;> dsimp only [guidePortSpell] <;> ((
                                                     (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                              (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem resetD_safe (p : Parity) : SpellSafe (resetPrefix p ++ "LFT1D" ++ "]") := by
  simpa only [String.append_empty] using short_key_spellSafe (resetPrefix p) "]" ""
    (by cases p <;> dsimp only [resetPrefix,paritySpell] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                    ← String.append_assoc, String.reduceAppend]
                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                          (by decide +kernel))) | apply PrefixHead.append)))))
    (by cases p <;> decide) (by cases p <;> decide) (by decide)

theorem resetStartSpell_safe (p : Parity) (s : State) : SpellSafe (resetStartSpell p s) := by
  unfold resetStartSpell resetTokenSpell
  cases hf : finalKey s with
  | none => cases p <;> dsimp only [paritySpell] <;> ((
                                                         (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                            ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                  (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
  | some key =>
    cases key with
    | D =>
      have h := resetD_safe p
      dsimp only [resetPrefix] at h
      exact h
    | T => cases p <;> dsimp only [paritySpell] <;> ((
                                                        (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                 (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
    | dormantBad => cases p <;> dsimp only [paritySpell] <;> ((
                                                                 (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                                    ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                          (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem resetStart_safe (p : Parity) (key : RouteKey) : SpellSafe (resetStart p key) := by
  cases key with
  | D =>
    dsimp only [resetStart,routeKeyName]
    have h := resetD_safe p
    dsimp only [resetPrefix] at h
    exact h
  | T => cases p <;> dsimp only [resetStart,routeKeyName,paritySpell] <;> ((
                                                                              (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                                                 ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                                       (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem tailFork_safe (p : Parity) (key : RouteKey) : SpellSafe (tailFork p key) := by
  cases key with
  | D =>
    dsimp only [tailFork,routeLabel,keyed,routeKeyName]
    simp only [String.intercalate_singleton]
    have h := short_key_spellSafe (tailPrefix p) "" ""
      (by cases p <;> dsimp only [tailPrefix,paritySpell] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply PrefixHead.append)))))
      (by cases p <;> decide) (by cases p <;> decide) (by decide)
    dsimp only [tailPrefix] at h
    rw [show "]#" = "]" ++ "#" by decide] at h
    rw [show "c43-r1-reset-tail-fork[" = "c43-r1-" ++ "reset-tail-fork" ++ "[" by decide] at h
    simpa only [String.append_empty,String.append_assoc] using h
  | T =>
    cases p <;> dsimp only [tailFork,routeLabel,keyed,routeKeyName,paritySpell]
    all_goals simp only [String.intercalate_singleton]
    all_goals ((
                  (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                     ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                           (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem tailEdge_safe (p : Parity) (key : RouteKey) (n : Nat) :
    SpellSafe (tailEdge p key n) := by
  dsimp only [tailEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem lowerStart_safe (p : Parity) (key : RouteKey) (first : Bool) :
    SpellSafe (lowerStart p key first) := by
  dsimp only [lowerStart,routeLabel,keyed]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem lowerEdge_safe (p : Parity) (key : RouteKey) (first : Bool) (n : Nat) :
    SpellSafe (lowerEdge p key first n) := by
  dsimp only [lowerEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem westIn_safe (p : Parity) (key : RouteKey) : SpellSafe (westIn p key) := by
  dsimp only [westIn,routeLabel,keyed]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem westEdge_safe (p : Parity) (key : RouteKey) (n : Nat) : SpellSafe (westEdge p key n) := by
  dsimp only [westEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem westArrive_safe (p : Parity) (key : RouteKey) : SpellSafe (westArrive p key) := by
  dsimp only [westArrive,routeLabel,keyed]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem upperStart_safe (p : Parity) (key : RouteKey) : SpellSafe (upperStart p key) := by
  dsimp only [upperStart,routeLabel,keyed]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem headEdge_safe (p : Parity) (key : RouteKey) (n : Nat) : SpellSafe (headEdge p key n) := by
  dsimp only [headEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem route_nextLaunch_safe (p : Parity) (key : RouteKey) :
    SpellSafe (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch,Tile.Construction.Passes.Delay.Control.Parity.flip,paritySpell] <;>
    ((
        (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                 (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

section Generic

variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

end Generic

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn SpellSafe (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_safe _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | ((exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _)))
      | (intro i _; ((exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _))))

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn SpellSafe t) :
    TileIn SpellSafe (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_safe _
  · cases h; exact northPort_safe _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn SpellSafe t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _))),
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn SpellSafe (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_safe _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn SpellSafe (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_safe _
  · cases h; exact northPort_safe _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn SpellSafe t) :
    TileIn SpellSafe (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_safe _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _))), allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by ((exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _))))

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn SpellSafe (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_safe _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn SpellSafe (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_safe _ _ _
  · cases h; exact northPort_safe _
  · cases h; exact resetStartSpell_safe _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
theorem tileIn_serialTile {P : String → Prop} (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

theorem allIn_serialPiece {P : String → Prop} (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

/-- Every face of a LIFT_1 keyed route of any length carries a rename-stable
stem. -/
theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn SpellSafe (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_safe p k
    · exact tailEdge_safe p k
    · intro d g hdg; cases hdg; exact tailFork_safe p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_safe p k
    · exact lowerStart_safe p k true
    · exact upperStart_safe p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_safe p k _
      · exact lowerEdge_safe p k _
      · intro d g hdg; cases hdg; exact westIn_safe p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : SpellSafe (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_safe p k
        · exact westEdge_safe p k _
      have hout : SpellSafe (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_safe p k _
        · exact westArrive_safe p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_safe p k
      · exact lowerStart_safe p k false
      · exact upperStart_safe p k
  · apply allIn_serialPiece
    · exact upperStart_safe p k
    · exact headEdge_safe p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_safe p k

theorem allIn_boundarySafe (xs : List Move) (hxs : AllIn SpellSafe xs) :
    MovesIn BoundarySafe xs := by
  intro m hm e s h
  exact boundarySafe_head e s (Head.of_prefix (hxs m hm e s h).1)

theorem copyMap_boundarySafe (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) (hxs : AllIn SpellSafe xs) :
    MovesIn BoundarySafe (xs.map fun (q,t) => (q,Tile.Construction.Passes.Lift.CopyFamily.copyTile j μ t)) := by
  intro m hm e s h
  obtain ⟨⟨q,t⟩,ht,rfl⟩ := List.mem_map.mp hm
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile,GlueLift.liftTile_apply] at h
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  exact boundarySafe_head e _ (Head.of_prefix ((hxs (q,t) ht e a ha).2 j μ))

theorem upward_north_safe (s : String) (hn : s.toList[7]? = some 'n') :
    BoundarySafe zp s := by
  constructor
  · intro q r j h
    rw [framedQuery,render_eq_frame] at h
    have hs := frame_char s j 7 'n' hn
    have hq := query_namespace q
    rcases hq with hq | hq
    all_goals
      have hquery := frame_char (querySpell q) r 7 _ hq
      rw [h,hs] at hquery
      contradiction
  · intro hz
    exact False.elim ((by decide : zp ≠ zm) hz)

theorem copy_nextLaunch_safe (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode) : BoundarySafe zp (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j μ) := by
  apply upward_north_safe
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
    repeat (apply char_append)
    decide
  · dsimp only [Tile.Construction.Travel.TrvRoute.trvLaunch,Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase]
    repeat (apply char_append)
    decide

theorem orderedPass_safe (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    MovesIn BoundarySafe (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j μ bits) := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass]
  apply (movesIn_append BoundarySafe _ _).mpr
  constructor
  · intro m hm
    obtain ⟨⟨b,i⟩,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨q,t⟩,ht,rfl⟩ := List.mem_map.mp hm
    exact copyMap_boundarySafe j μ _ (allIn_stationPiece p _ b) (q,t) ht
  · exact setLastLaunch_preserves BoundarySafe _ _ (copy_nextLaunch_safe p j μ)
      (copyMap_boundarySafe j μ _ (allIn_routePieceN p .D bits.length))

/-- Every actual generator of the installed LFT family satisfies the
all-query exclusion and the downward-only TRAVEL gate exclusion. -/
theorem lft_family_safe : ∀ i, FaceIn BoundarySafe (Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i) := by
  rintro ((⟨⟨p,state,b⟩,i⟩ | ⟨⟨p,k,n0⟩,i⟩) | ⟨⟨p,j,μ,n0,u,v⟩,i⟩) e str h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,lift1Family,Tile.Construction.Family.Family.union,Sum.elim_inl,
      shearedStationFamily] at h
    exact boundarySafe_shear _ (allIn_boundarySafe _ (allIn_stationPiece p state b)) _
      (List.getElem_mem i.isLt) e _ h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,lift1Family,Tile.Construction.Family.Family.union,Sum.elim_inl,
      Sum.elim_inr,shearedRouteFamily] at h
    exact boundarySafe_shear _ (allIn_boundarySafe _ (allIn_routePieceN p k _)) _
      (List.getElem_mem i.isLt) e _ h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,Tile.Construction.Family.Family.union,Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact boundarySafe_shear _ (orderedPass_safe p j μ _) _
      (List.getElem_mem i.isLt) e _ h

theorem lft_query_empty (j r : Fin 4) (q : Query) (e : Direction 3) :
    (lftComponent j).fibre e (some (framedQuery q r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) (Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i))) e =
      some (framedQuery q r) at hf
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,Tile.Construction.Frames.Frozen.tile_apply] at hf
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hf
  exact (lft_family_safe i _ a ha).1 q r j (by simpa only [frozen_eq_frame] using he.symm)

end Tile.Construction.Passes.Delay.DepositLiftBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositTravelQueries
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelQueries

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Travel.TrvRoute

theorem head_free (s : String) (hs : Head s) : QueryFree s := (head_separated s hs).1

theorem closed_free (s : String) (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) :
    QueryFree s := by
  intro q r j
  obtain ⟨stem,μ,h⟩ := query_mode q
  unfold framedQuery
  rw [h]
  exact mode_ne_closed stem μ s hs r j

theorem north_free (s : String) (hn : s.toList[7]? = some 'n') : QueryFree s := by
  intro q r j h
  rw [framedQuery,render_eq_frame] at h
  have hs := frame_char s j 7 'n' hn
  rcases query_namespace q with hq | hq
  all_goals
    have hquery := frame_char (querySpell q) r 7 _ hq
    rw [h,hs] at hquery
    contradiction

theorem key_prefix (key : Tile.Construction.Travel.TrvKey.Key) :
    ∃ tail, Tile.Construction.Travel.TrvKey.keyName key = "TRV" ++ tail := by
  cases key with
  | contD => exact ⟨"cD",rfl⟩
  | contT => exact ⟨"cT",rfl⟩
  | nextD => exact ⟨"nD",rfl⟩
  | nextT => exact ⟨"nT",rfl⟩
  | delayD => exact ⟨"dlyD",rfl⟩
  | delayT => exact ⟨"dlyT",rfl⟩
  | tdmD => exact ⟨"tdmD",rfl⟩
  | tdmT => exact ⟨"tdmT",rfl⟩
  | tdn0 => exact ⟨"tdn0",rfl⟩
  | tdn1 => exact ⟨"tdn1",rfl⟩
  | tdn3 => exact ⟨"tdn3",rfl⟩

theorem reset_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryFree (resetStart p key) := closed_free _ (append_closed _)

theorem tailFork_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryFree (tailFork p key) := by
  obtain ⟨tail,ht⟩ := key_prefix key
  apply head_free
  cases p <;> dsimp only [tailFork,routeLabel,keyed,
      Tile.Construction.Travel.TrvSpelling.paritySpell]
  all_goals simp only [String.intercalate_singleton,ht]
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))))

theorem nextLaunch_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryFree (nextLaunch p key) := by
  apply north_free
  cases key <;> dsimp only [nextLaunch,trvLaunch,delayLaunch,tdmLaunch,tdnLaunch,
    Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase,
    Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase,Tile.Construction.Passes.Tdm.North.lo,
        Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
        Tile.Construction.Passes.Tdm.Core.modeSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem queryPiece_append (xs ys : List (Position 3 × PhysicalTile 3 String)) :
    QueryPiece (xs ++ ys) ↔ QueryPiece xs ∧ QueryPiece ys :=
  movesIn_append (fun _ => QueryFree) xs ys

theorem serial_free (xs : List Pt) (producer : Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : QueryFree incoming) (hedge : ∀ n, QueryFree (edge n)) (hg : QueryFree g) :
    QueryTile (serialTile xs producer incoming edge (some (d,g)) i) := by
  intro e l h
  simp only [serialTile] at h
  split_ifs at h <;> simp_all <;>
    first | (subst h; exact hedge _) | (obtain ⟨_,rfl⟩ := h; exact hedge _)

theorem serialPiece_free (xs : List Pt) (producer : Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (g : String)
    (hin : QueryFree incoming) (hedge : ∀ n, QueryFree (edge n)) (hg : QueryFree g) :
    QueryPiece (serialPiece xs producer incoming edge (some (d,g))) := by
  intro m hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact serial_free xs producer incoming edge d g i hin hedge hg

theorem tail_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (x : Int) :
    QueryPiece (tailPiece p key x) := by
  dsimp only [tailPiece]
  apply serialPiece_free
  · exact reset_free p key
  · intro n; ((
                 (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                     upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                     String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))))))))
  · exact tailFork_free p key

theorem lower_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (first : Bool) (x : Int) : QueryPiece (lowerPiece p key first x) := by
  dsimp only [lowerPiece]
  apply serialPiece_free
  · ((
        (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
            upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
            String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append))))))))))
  · intro n; ((
                 (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                     upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                     String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))))))))
  · ((
        (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
            upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
            String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append))))))))))

theorem head_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryPiece (headPiece p key) := by
  dsimp only [headPiece]
  apply serialPiece_free
  · ((
        (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
            upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
            String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append))))))))))
  · intro n; ((
                 (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                     upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                     String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))))))))
  · exact nextLaunch_free p key

theorem fork_tiles_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryTile (tailForkTile p key) ∧ QueryTile (middleForkTile p key) := by
  constructor
  all_goals intro e s h
  · simp only [tailForkTile] at h
    split_ifs at h
    · cases h; exact tailFork_free p key
    · cases h; ((
                   (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                       upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                       String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                   ← String.append_assoc, String.reduceAppend]
                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                         (by decide +kernel))) | apply PrefixHead.append))))))))))
    · cases h; ((
                   (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                       upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                       String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                   ← String.append_assoc, String.reduceAppend]
                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                         (by decide +kernel))) | apply PrefixHead.append))))))))))
  · simp only [middleForkTile] at h
    split_ifs at h <;> cases h <;> ((
                                       (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                                           upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                                           String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                    (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                       ← String.append_assoc, String.reduceAppend]
                                                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                         exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                             (by decide +kernel))) | apply PrefixHead.append))))))))))

theorem west_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (x : Int) :
    QueryPiece (westPiece p key x) := by
  intro m hm e s h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  dsimp only [westTile] at h
  split_ifs at h <;> cases h <;> ((
                                     (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                                         upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                                         String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                     ← String.append_assoc, String.reduceAppend]
                                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                           (by decide +kernel))) | apply PrefixHead.append))))))))))

theorem route_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (n : Fin 5) :
    QueryPiece (routePiece p key n) := by
  unfold routePiece
  simp only [queryPiece_append]
  refine ⟨⟨⟨tail_piece_free p key _,?_⟩,?_⟩,head_piece_free p key⟩
  · intro m hm
    obtain rfl := List.mem_singleton.mp hm
    exact (fork_tiles_free p key).1
  · intro m hm
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hm
    have hs : QueryPiece (segmentPiece p key (decide (i+1=n.val+1)) (i+1)) := by
      unfold segmentPiece
      simp only [queryPiece_append]
      refine ⟨⟨lower_piece_free p key _ _,west_piece_free p key _⟩,?_⟩
      intro m hm
      obtain rfl := List.mem_singleton.mp hm
      exact (fork_tiles_free p key).2
    exact hs m hm

theorem source_free (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    QueryTile t := by
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hs
  · obtain ⟨p,s,b,q,hm⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp hs
    intro e l hf
    obtain ⟨a,rfl⟩ := Tile.Construction.Passes.Delay.TrvStationExclusion.station_face_closed p s b q
        t hm e l hf
    exact closed_free _ (append_closed _)
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
    exact route_piece_free i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt)

/-- Complete query exclusion for the actual framed TRAVEL component. -/
theorem trv_query_empty (j r : Fin 4) (q : Query) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
        (some (framedQuery q r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hf
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hf
  exact source_free u hu _ a ha q r j (by simpa only [frozen_eq_frame] using he.symm)

end Tile.Construction.Passes.Delay.DepositTravelQueries



end

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem F_stock (j : Fin 4) :
    (Tile.Construction.Family.F0.family j).stock =
      (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).stock ∪
          (dlyComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).stock ∪
        (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock := by
  simp only [Tile.Construction.Family.F0.family,Tile.Construction.Family.F0.baseFamily,
    Tile.Construction.Family.F0.taggedFamily,Tile.Construction.Family.F0Four.family,
    Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent,dlyComponent,
        Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent,
    Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent,
        Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent,
    Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
        Tile.Construction.Family.Family.stock_union,Finset.image_union]

theorem F_query_fibre_proof (j r : Fin 4) (q : Query) (e : Direction 3) :
    (Tile.Construction.Family.F0.family j).fibre e (some (framedQuery q r)) =
      (dlyComponent j).fibre e (some (framedQuery q r)) := by
  unfold Tile.Construction.Family.Family.fibre
  rw [F_stock]
  simp only [Finset.filter_union]
  change (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
      (some (framedQuery q r)) ∪
    (dlyComponent j).fibre e (some (framedQuery q r))) ∪
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre e
        (some (framedQuery q r))) ∪
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre e
        (some (framedQuery q r)) ∪
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre e
        (some (framedQuery q r)) = _
  rw [Tile.Construction.Passes.Delay.DepositTravelQueries.trv_query_empty,
      Tile.Construction.Passes.Delay.DepositLiftBoundary.lft_query_empty,
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdm_foreign j).1 q r e,
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdn_foreign j).1 q r e]
  simp
  rfl

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.DepositOldBoundary in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary in
open Tile.Construction.Passes.Delay.DepositCatalogSources in
open Tile.Construction.Passes.Delay.DepositFBoundary in
theorem solution :
    ∀ (j r : Fin 4) (q : Query) (e : Direction 3),
    (Tile.Construction.Family.F0.family j).fibre e (some (framedQuery q r)) =
      (dlyComponent j).fibre e (some (framedQuery q r)) :=
  @Tile.Construction.Passes.Delay.DepositOldBoundary.F_query_fibre_proof
end
