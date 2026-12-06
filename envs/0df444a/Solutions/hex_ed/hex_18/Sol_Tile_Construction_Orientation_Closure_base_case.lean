-- Prove2me | solution 1 for Tile.Construction.Orientation.Closure.base_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T06:37:15.874383+00:00
-- url     : https://prove2.me/submissions/7b052465-b5cf-43e8-ae4d-f7e4ba1c5440

import Theorems.hex_95.hex_84.Thm_Tile_Construction_Passes_Delay_StationRoute_wholeStation_route
import Theorems.hex_2a.hex_94.Thm_Tile_Construction_Orientation_Delay_native_case
import Theorems.hex_ef.hex_1a.Thm_Tile_Construction_Passes_Fup_CheckRun_fupCheck_true
import Theorems.hex_c5.hex_82.Thm_Tile_Construction_Family_FNs_fupNs_owner
import Theorems.hex_04.hex_b3.Thm_Tile_Construction_Orientation_Closure_evenHead_case
import Theorems.hex_bb.hex_9a.Thm_Tile_Construction_Orientation_OrientationCertificate_oddHead_case
import Theorems.hex_f7.hex_ee.Thm_Tile_Construction_Origin_Codebook_E_injective
import Theorems.hex_19.hex_71.Thm_Tile_Construction_Orientation_SelectKeyedLaunch_output_receiver
import Theorems.hex_d4.hex_82.Thm_Tile_Construction_Origin_Ns_origin_owner
import Theorems.hex_f7.hex_61.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_continuing_tail_fibre
import Theorems.hex_02.hex_a6.Thm_Tile_Construction_Orientation_Origin_hin
import Theorems.hex_02.hex_e0.Thm_Tile_Construction_Passes_Fup_G4SpellInj_spellFam_injective
import Theorems.hex_a3.hex_26.Thm_Tile_Construction_Passes_Cbp_FupFace_station_class_lt
import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Theorems.hex_ad.hex_8c.Thm_Tile_Construction_Origin_LabelChars_labelAt_chars
import Theorems.hex_1d.hex_08.Thm_Tile_Construction_Orientation_OrientationCertificate_tdnChild_src
import Theorems.hex_7e.hex_83.Thm_Tile_Construction_Orientation_Tdm_case
import Theorems.hex_f6.hex_cb.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_lo3_fibre
import Theorems.hex_51.hex_44.Thm_Tile_Construction_Orientation_OrientationCertificate_tdn_case
import Theorems.hex_0f.hex_19.Thm_Tile_Construction_Orientation_Closure_odd_case
import Theorems.hex_57.hex_c2.Thm_Tile_Construction_Orientation_Closure_probe_case
import Theorems.hex_e2.hex_93.Thm_Tile_Construction_Orientation_Closure_fan_case
import Theorems.hex_c7.hex_76.Thm_Tile_Construction_Orientation_Closure_even_case
import Theorems.hex_10.hex_b6.Thm_Tile_Construction_Orientation_Closure_gateSelect_case
import Theorems.hex_3e.hex_8c.Thm_Tile_Construction_Orientation_OrientationCertificate_fup_case
import Theorems.hex_ba.hex_11.Thm_Tile_Construction_Orientation_Closure_lft_case
import Theorems.hex_26.hex_89.Thm_Tile_Construction_Orientation_Closure_raceRet_case
import Theorems.hex_90.hex_ea.Thm_Tile_Construction_Travel_TrvStationRegistration_star_station
import Theorems.hex_b4.hex_f4.Thm_Tile_Construction_Return_KeyedFibre_star_fibre
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Init.Data.String.Lemmas.StringOrder
import Init.Core
import Init.Data.Char.Basic
import Init.Data.List.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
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
import Init.SimpLemmas
import Init.Control.StateRef
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Int.Basic
import Init.Data.List.BasicAux
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Ord.UInt
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.Dynamic
import Init.GetElem
import Init.Meta.Defs
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.System.IO
import Init.System.ST
import Init.Util
import Init.WF
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.TreeMap.Basic
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Fin.Fold
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.List.Zip
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Init.Classical
import Init.Control.Id
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Ext
import Init.PropLemmas
import Init.SizeOf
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
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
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
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Vector.Basic
import Init.WFExtrinsicFix
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.List.Monad
import Init.Data.Sum.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Multiset.Range
import Init.Data.List.Sublist
import Init.Data.Nat.Internal.Linear
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Sets
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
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
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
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
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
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
import Mathlib.Tactic.SplitIfs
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
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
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

-- source: Tile.Construction.Travel.TrvControl
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvKey

@[simp] theorem stateName_initial_D : stateName (initial .D) = .header .D := by decide

@[simp] theorem stateName_initial_T : stateName (initial .T) = .header .T := by decide

end Tile.Construction.Travel.TrvControl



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

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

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

-- source: Tile.Construction.Family.OriginE
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

theorem nativeFamily_eq : nativeFamily =
    ({ Index := Fin 17842, gen := nativeTile } : Family Label) := by
  unfold nativeFamily
  rfl

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

theorem retCd_eq (j : Fin 4) : retCd j =
    (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
        (rotate j) := by
  unfold retCd
  rfl

end Tile.Construction.Family.OriginE



end

-- source: Tile.Construction.Origin.LabelChars
section

set_option autoImplicit false

namespace Tile.Construction.Origin.LabelChars

open Lean Elab Command Meta

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

export Tile.Construction.Family.OriginELabelCert (charsTree tmap)

open Tile.Construction.Family.OriginELabelCert (child sub)

variable {α : Type}

theorem tall_get? (p : α → Bool) : ∀ (t : T α), tall p t = true → ∀ i v, t.get? i = some v →
    p v = true
  | .leaf, _, _, _, h => by cases h
  | .node n l v r, h, i, w, hw => by
      simp only [tall, Bool.and_eq_true] at h
      simp only [T.get?] at hw
      split_ifs at hw
      · exact tall_get? p l h.1.1 i w hw
      · cases hw; exact h.1.2
      · exact tall_get? p r h.2 _ w hw

theorem get?_isSome {t : T α} (hwf : t.wfB = true) {i : Nat} (hi : i < t.size) :
    ∃ v, t.get? i = some v := by
  rw [T.get?_eq _ hwf]
  rw [T.size_eq_length _ hwf] at hi
  exact ⟨_, List.getElem?_eq_getElem hi⟩

/-- **Every codebook label ends in `]`.** -/
theorem codebook_lastC (i : Nat) (hi : i < 17931) : LastC (labelAt i) := by
  obtain ⟨l, -, he, hl⟩ := labelAt_chars i hi
  unfold LastC
  rw [he, String.toList_ofList]
  exact hl

theorem suffix_last_eq (d : Fin 4) (hd : d.val ≠ 0) (y : String) :
    (y ++ "@F" ++ toString d.val).toList.getLast? = (toString d.val).toList.getLast? := by
  have hne : ∀ d : Fin 4, d.val ≠ 0 → (toString d.val).toList.getLast? ≠ none := by decide
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hne d hd)
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem suffix_last (d : Fin 4) (hd : d.val ≠ 0) (y : String) :
    (y ++ "@F" ++ toString d.val).toList.getLast? ≠ some ']' := by
  rw [suffix_last_eq d hd y]
  revert hd
  revert d
  decide

/-- A `]`-terminated label is not anything followed by a frame suffix. -/
theorem ne_suffix {x : String} (hx : LastC x) (y : String) (d : Fin 4) (hd : d.val ≠ 0) :
    x ≠ y ++ "@F" ++ toString d.val := by
  rintro rfl
  exact suffix_last d hd y hx

/-- **Frame separation.** -/
theorem frame_sep {x y : String} (hx : LastC x) (hy : LastC y) {j k : Fin 4}
    (h : Tile.Construction.Family.OriginE.frameLabel j (Tile.Construction.Family.OriginE.tag x) =
      Tile.Construction.Family.OriginE.frameLabel k (Tile.Construction.Family.OriginE.tag y)) : j =
          k ∧ x = y := by
  unfold Tile.Construction.Family.OriginE.frameLabel Tile.Construction.Family.OriginE.tag at h
  by_cases hj : j.val = 0 <;> by_cases hk : k.val = 0 <;> simp only [hj, hk, ↓reduceIte] at h
  · exact ⟨Fin.ext (hj.trans hk.symm), (String.append_right_inj _).mp h⟩
  · rw [String.append_assoc, String.append_assoc, String.append_right_inj,
      ← String.append_assoc] at h
    exact absurd h (ne_suffix hx y k hk)
  · rw [String.append_assoc, String.append_assoc, String.append_right_inj,
      ← String.append_assoc] at h
    exact absurd h.symm (ne_suffix hy x j hj)
  · have hb := congrArg (fun s : String => s.toList.getLast?) h
    simp only [suffix_last_eq j hj, suffix_last_eq k hk] at hb
    have key : ∀ j k : Fin 4, j.val ≠ 0 → k.val ≠ 0 →
        (toString j.val).toList.getLast? = (toString k.val).toList.getLast? → j = k := by
      decide
    have hjk : j = k := key j k hj hk hb
    subst hjk
    refine ⟨rfl, ?_⟩
    have h1 := (String.append_left_inj _).mp h
    have h2 := (String.append_left_inj _).mp h1
    exact (String.append_right_inj _).mp h2

end Tile.Construction.Origin.LabelChars



end

-- source: Tile.Construction.Origin.Codebook
section

set_option autoImplicit false

namespace Tile.Construction.Origin.Codebook

open Lean Elab Meta

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.IndexTree Tile.Checker.TreeStock

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Origin.LabelChars

theorem y_chars : yLabels = yChars.map String.ofList := by decide +kernel

theorem yCheck_true : yCheck = true := by decide +kernel

theorem yLabels_length : yLabels.length = 194 := by
  rw [y_chars, List.length_map]
  have h := yCheck_true
  simp only [yCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem yLabel_eq (m : Nat) (hm : m < 194) :
    yLabels.getD m "" = String.ofList (yChars.getD m []) := by
  have hl : yChars.length = 194 := by rw [← yLabels_length, y_chars, List.length_map]
  rw [List.getD_eq_getElem _ _ (by rw [yLabels_length]; exact hm),
    List.getD_eq_getElem _ _ (by rw [hl]; exact hm)]
  simp only [y_chars, List.getElem_map]

theorem string_lt_of (a b : List Char) (h : a < b) : String.ofList a < String.ofList b := by
  show (String.ofList a).toList < (String.ofList b).toList
  rw [String.toList_ofList, String.toList_ofList]
  exact h

/-- The gap facts of entry `m`. -/
theorem y_gap (m : Nat) (hm : m < 194) :
    0 < ygaps.getD m 0 ∧ ygaps.getD m 0 < 17931 ∧
      labelAt (ygaps.getD m 0 - 1) < yLabels.getD m "" ∧
      yLabels.getD m "" < labelAt (ygaps.getD m 0) ∧
      (yChars.getD m []).getLast? = some ']' := by
  have h := yCheck_true
  simp only [yCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hm' := h.1.2 m hm
  simp only [decide_eq_true_eq, beq_iff_eq] at hm'
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hm'
  obtain ⟨a, ha, hae, -⟩ := labelAt_chars _ (by omega : ygaps.getD m 0 - 1 < 17931)
  obtain ⟨b, hb, hbe, -⟩ := labelAt_chars _ h1
  rw [ha, hb] at h3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  refine ⟨h0, h1, ?_, ?_, h2⟩
  · rw [hae, yLabel_eq m hm]; exact string_lt_of _ _ h3.1
  · rw [hbe, yLabel_eq m hm]; exact string_lt_of _ _ h3.2

/-- **Every extended label ends in `]`.** -/
theorem E_lastC (c : Nat) (hc : c < 18125) : LastC (E c) := by
  unfold E
  by_cases hc' : c < 17931
  · simp only [hc', ↓reduceIte]; exact codebook_lastC c hc'
  · simp only [hc', ↓reduceIte]
    unfold LastC
    rw [yLabel_eq _ (by omega), String.toList_ofList]
    exact (y_gap _ (by omega)).2.2.2.2

theorem rc_rows : Tile.Construction.Family.OriginERetCDData.nativeKeys = rcRows.map rcDecode := by
  decide +kernel

theorem E_cS : E cS = "c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" := by
  decide +kernel

theorem E_cG : E cG = "c43-r1-RET:ret[D,gate]" := by decide +kernel

end Tile.Construction.Origin.Codebook



end

-- source: Tile.Construction.Travel.TrvReader
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

theorem lu_to_ln (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .lu xp = readerTile p s b .ln xm := by
  simp [readerTile, xp, xm, zm]

end Tile.Construction.Travel.TrvReader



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

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- The incoming face is always the source incoming label at zero, and
otherwise the immediately preceding indexed edge. -/
theorem serialTile_incoming_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (prior xs producer i)) =
      some (if i.val = 0 then incoming else edge (i.val-1)) := by
  simp [serialTile]

end Tile.Construction.Passes.Delay.SerialClassifier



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

end Tile.Construction.Passes.Fup.G4Codec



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

-- source: Tile.Construction.Passes.Delay.StoreRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

theorem runY_lt (b w : Bool)
    (i : Fin (northRunCount b w)) :
    sourceStartY b + 1 + (i.val : Int) < sourceStoreY w := by
  have hi := i.isLt
  cases b <;> cases w <;>
    simp [northRunCount, sourceStartY, sourceStoreY] at hi ⊢ <;> omega

theorem runRaw_ne_terminal (p : Parity) (b w : Bool)
    (i : Fin (northRunCount b w)) :
    pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 ≠
      pos (storeX p) (sourceStoreY w) 2 := by
  intro h
  have hy := congrArg (fun q : Position 3 => q 1) h
  have hlt := runY_lt b w i
  simp [pos] at hy
  omega

end Tile.Construction.Passes.Delay.StoreRun



end

-- source: Tile.Construction.Passes.Delay.PassRouteRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.StoreRunRoute

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StoreNorth

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.PassRouteNorth

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Inventory

theorem expand_start (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (startMoves μ p s b).flatMap (expandMove μ p s b) =
      startMoves μ p s b := by
  cases hw : (delta s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,
      storeX,sourceStartY,sourceStoreY,pos,hw]

theorem expand_run (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    expandMove μ p s b
      (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
        northRunTile μ p s b i) = [runMove μ p s b i] := by
  have hb := runRaw_ne_terminal p b (delta s b).1 i
  simp [expandMove,patchMove,runMove,hb]

theorem expand_terminal (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b).flatMap
      (expandMove μ p s b) =
        storeBridge μ p s b :: terminalMoves μ p s b := by
  cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,expandMove,
      storeX,pos]

theorem nativeStore_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeStorePiece μ p s b = startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b := by
  change ((startMoves μ p s b ++
      (List.finRange (northRunCount b (delta s b).1)).map
        (fun i => (pos (storeX p)
            (sourceStartY b + 1 + (i.val : Int)) 2,
          northRunTile μ p s b i))) ++
      (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b)).flatMap
      (expandMove μ p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves μ p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (delta s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- Exact source-order expansion of the typed driver's actual template.
The store run and inserted bridge are the same moves checked by RouteOK. -/
theorem driver_template_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Driver.driver μ p).template s b =
      readerPiece μ p s b ++ startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b ++
      nativeReturnPiece μ p s b ++
      guidePiece μ p (delta s b).2 ++
      [(pos 31 1 0,forkTile μ p s b)] := by
  simp only [Tile.Construction.Passes.Delay.Driver.driver,
      Tile.Construction.Passes.Delay.Driver.localMoves,
    stationPiece,nativeStationPiece,nativeStore_decomposition]
  simp only [List.append_assoc]

/-- The common reader/store prefix is exactly the source reader and start list. -/
theorem start_eq_cornerPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerPiece μ p s b ++ startMoves μ p s b = readerCornerPrefix μ p s b := by
  cases p <;>
    simp [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,startMoves,
      oddReaderStorePrefix,readerStoreRoute,readerPiece,storeX,List.append_assoc]

end Tile.Construction.Passes.Delay.PassRouteRun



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

-- source: Tile.Construction.Passes.Delay.LoRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LoRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

theorem oddLoTail_normalized (μ : Mode) (s : DState) (b : Bool) :
    (oddLoTail μ .odd s b).map (fun (q,t) =>
      (q,changedLoTile μ .odd s b q t)) =
      [oddLoMove μ (delta s b).2] := by
  simp only [oddLoTail,List.map_cons,List.map_nil]
  congr 2
  funext e
  simp [changedLoTile,oddLoMove,tile2]
  split_ifs <;> simp_all [xm,xp,zp]

/-- The complete patched source LO list, in source order. -/
theorem loTail_normalized (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b).map
      (fun (q,t) => (q,changedLoTile μ p s b q t))) =
    (List.finRange (loCount p)).map (loMove μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    cases p <;> simp [loCount,evenLoTail,oddLoTail,List.finRange_succ,List.map_cons,List.map_nil,
        loMove]
    all_goals repeat' apply And.intro
    all_goals funext e <;>
      simp [changedLoTile,tile2,pos] <;> split_ifs <;> simp_all [xm,xp,zp]

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

end Tile.Construction.Passes.Delay.LoRoute



end

-- source: Tile.Construction.Passes.Delay.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Store Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreRun Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnReceivers Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.GuideFork Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Station Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard)

/-- The composed source phases are exactly the actual driver template. -/
theorem wholeStation_template (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    wholeStation μ p s b = (driver μ p).template s b := by
  rw [driver_template_decomposition,start_eq_cornerPrefix]
  simp only [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
    beforeTerminal,nativeReturnPiece]
  rw [loTail_normalized]
  simp [loPiece,forkMove,List.append_assoc]

end Tile.Construction.Passes.Delay.StationRoute



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_tileSet : refDly.tileSet = delayFamily.stock := rfl

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

theorem readerTile_eqT (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Travel.TrvReader.readerTile p s b r =
      relabel (spellT p s b) (readerTileL b (roleL r)) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Travel.TrvReader.readerTile, readerTileL, relabel, roleL] <;>
    split_ifs <;> rfl

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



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

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem lo3_formula (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s 3) =
      "c43-r1-north[north17[base,lo[" ++ loPayload p s ++ ",3]]]" := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase,loPayload]
  rw [show "c43-r1-north[north17[base,lo[" =
    "c43-r1-north[north17[base," ++ "lo[" by decide]
  rw [show ",3]]]" = "," ++ "3" ++ "]" ++ "]]" by decide]
  rw [show toString (3 : Nat) = "3" by decide]
  simp only [String.append_assoc]

theorem initial_lo3 (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) 3) =
      Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
  have hc : Tile.Construction.Travel.TrvControl.sourceStateName
      (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) =
      "TRV.H" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
    cases μ with
    | D =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_D,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
    | T =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_T,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
  have hp : Tile.Construction.Travel.TrvSpelling.paritySpell p =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell p := by
    cases p <;> rfl
  rw [lo3_formula]
  unfold loPayload Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Family.F0DelayTagged.gateBase
  rw [hc,hp]
  rw [show ":kTRV.H" = ":k" ++ "TRV.H" by decide]
  simp only [String.append_assoc]

theorem initialLU_face (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    initialLU μ p zm = some (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  simpa only [initialLU,Tile.Construction.Travel.TrvReader.readerTile,ite_true] using congrArg some
      (initial_lo3 μ p)

theorem renderedLU_face (r : Fin 4) (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    renderedLU r μ p zm =
      some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r)) := by
  change (initialLU μ p _).map (Tile.Construction.Frames.Frozen.label r) = _
  have hz : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow r.val)).symm zm = zm := by
    fin_cases r <;> rfl
  rw [hz,initialLU_face]
  simp only [Option.map_some]
  congr 1
  rw [frozen_eq_frame,render_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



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

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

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

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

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

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft replace_keep replace_hit NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem σk_opp (d : Direction 3) : (σk k d).opposite = σk k d.opposite :=
  (Geometry.QuarterTurn.rotateDirection_opposite _ d).symm

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem frame_opposite (j : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.FrameAction.standard String).rotDir j e.opposite =
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph Tile.Construction.Orientation.SelectOccurrence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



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

-- source: Tile.Construction.Orientation.DelayIdleTerminal
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.DelayIdleTerminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.PrefixReceivers

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal (frame_opposite)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem raw_input (μ : Mode) (p : Parity) (a : IdleState) :
    raw μ p a (rawPred a) =
      some (if (lastIndex a).val = 0 then .resetStart μ p (.live (keyOf a.val))
        else prefixEdge μ p (keyOf a.val) ((lastIndex a).val-1)) :=
  Tile.Construction.Passes.Delay.SerialClassifier.serialTile_incoming_face _ _ _ _ _ _

theorem pred_nonblank (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j (pred a j) ≠ none := by
  simp only [source,pred,dlyRenderedTile_face,Equiv.symm_apply_apply,raw_input,
    Option.map_some,ne_eq,Option.some_ne_none,not_false_eq_true]

end Tile.Construction.Orientation.DelayIdleTerminal



end

-- source: Tile.Construction.Orientation.DelayRetained
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.DelayRetained

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Orientation.DelayIdleTerminal (IdleState)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tileRaw_idle (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    tileRaw (.idle μ p a j) = Tile.Construction.Orientation.DelayIdleTerminal.source μ p a j := rfl

theorem tileRaw_tailFork (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (j : Fin 4) :
    tileRaw (.tailFork μ p s hs j) =
      dlyRenderedTile j (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p
          (keyOf s)) := rfl

theorem tileRaw_travelLU (r : Fin 4) (μ : Mode) (p : Parity) :
    tileRaw (.travelLU r μ p) = Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ
        p := rfl

theorem input_idle (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    input (.idle μ p a j) = Tile.Construction.Orientation.DelayIdleTerminal.pred a j := rfl

theorem input_tailFork (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (j : Fin 4) :
    input (.tailFork μ p s hs j) = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        xp := rfl

theorem input_travelLU (r : Fin 4) (μ : Mode) (p : Parity) : input (.travelLU r μ p) = zm := rfl

theorem tailFork_mem_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (j : Fin 4) :
    dlyRenderedTile j (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p
        (keyOf s)) ∈
      starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir j xp)
        (some (framedQuery (.tail μ p (keyOf s)) j)) := by
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.continuing_tail_fibre j μ p s hs]
  exact Finset.mem_singleton_self _

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .idle μ p a j => by
      rw [tileRaw_idle, input_idle]
      exact Option.isSome_iff_ne_none.mpr
        (Tile.Construction.Orientation.DelayIdleTerminal.pred_nonblank μ p a j)
  | .tailFork μ p s hs j => by
      rw [tileRaw_tailFork, input_tailFork, (Tile.Construction.Family.Inventory.mem_fibre.mp
          (tailFork_mem_fibre μ p s hs j)).2]
      rfl
  | .travelLU r μ p => by
      rw [tileRaw_travelLU, input_travelLU,
          Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU_face r μ p]
      rfl

end Tile.Construction.Orientation.DelayRetained



end

-- source: Tile.Construction.Origin.Contact
section

set_option autoImplicit false

namespace Tile.Construction.Origin.Contact

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.IndexTree

open Tile.Checker.TreeStock (TileRow blankRow xm xp ym yp zm zp)

open Tile.Checker.TreeStock.Stock (dir_cases)

open Tile.Construction.Family.OriginEProbeData (nativeRowsTree)

open Tile.Construction.Origin.LabelChars (tall tall_get? get?_isSome frame_sep)

open Tile.Construction.Origin.Codebook

theorem idx_opposite : ∀ q : Direction 3, oppI (idx q.opposite) = idx q := by
  apply dir_cases <;> decide

theorem i_xm : idx xm = 0 := by decide

theorem i_xp : idx xp = 1 := by decide

theorem i_ym : idx ym = 2 := by decide

theorem i_yp : idx yp = 3 := by decide

theorem i_zm : idx zm = 4 := by decide

theorem i_zp : idx zp = 5 := by decide

theorem c_xm (r : TileRow) : r.code xm = r.xmCode := by simp [TileRow.code]

theorem c_xp (r : TileRow) : r.code xp = r.xpCode := by simp [TileRow.code, xm, xp]

theorem c_ym (r : TileRow) : r.code ym = r.ymCode := by simp [TileRow.code, xm, xp, ym]

theorem c_yp (r : TileRow) : r.code yp = r.ypCode := by simp [TileRow.code, xm, xp, ym, yp]

theorem c_zm (r : TileRow) : r.code zm = r.zmCode := by simp [TileRow.code, xm, xp, ym, yp, zm]

theorem c_zp (r : TileRow) : r.code zp = r.zpCode := by
  simp [TileRow.code, xm, xp, ym, yp, zm, zp]

/-- `rowOK` read at a direction. -/
theorem rowOK_face {r : TileRow} (h : rowOK r = true) (q : Direction 3) :
    faceOK (idx q) (r.code q) = true := by
  simp only [rowOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := h
  revert q
  apply dir_cases <;>
    simp only [i_xm, i_xp, i_ym, i_yp, i_zm, i_zp, c_xm, c_xp, c_ym, c_yp, c_zm, c_zp] <;>
    assumption

/-- At most one receiving face. -/
theorem rowOK_unique {r : TileRow} (h : rowOK r = true) (q q' : Direction 3)
    (hq : faceIn (idx q) (r.code q) = true) (hq' : faceIn (idx q') (r.code q') = true) :
    q = q' := by
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at h
  have hs := h.2
  revert q q'
  apply dir_cases <;> apply dir_cases <;> intro h1 h2 <;>
    first
    | rfl
    | (simp only [i_xm, i_xp, i_ym, i_yp, i_zm, i_zp, c_xm, c_xp, c_ym, c_yp, c_zm, c_zp]
          at h1 h2
       have e1 := congrArg Bool.toNat h1
       have e2 := congrArg Bool.toNat h2
       simp only [Bool.toNat_true] at e1 e2
       omega)

/-- The input face receives. -/
theorem inp_in {r : TileRow} (h : rowOK r = true) : faceIn (idx (inp r)) (r.code (inp r)) =
    true := by
  have hs := h
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at hs
  have : ∃ q ∈ dirs, faceIn (idx q) (r.code q) = true := by
    by_contra hn
    push_neg at hn
    have := hs.2
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Bool.not_eq_true] at hn
    simp only [i_xm, i_xp, i_ym, i_yp, i_zm, i_zp, c_xm, c_xp, c_ym, c_yp, c_zm, c_zp] at hn
    simp [hn] at this
  obtain ⟨q, hq, hq'⟩ := this
  unfold inp
  cases hf : dirs.find? (fun q => faceIn (idx q) (r.code q)) with
  | none => exact absurd hq' (by simpa using List.find?_eq_none.mp hf q hq)
  | some q0 => simpa using List.find?_some hf

/-- A receiving face is the input. -/
theorem eq_inp {r : TileRow} (h : rowOK r = true) {q : Direction 3}
    (hq : faceIn (idx q) (r.code q) = true) : q = inp r :=
  rowOK_unique h q (inp r) hq (inp_in h)

theorem faceIn_succ (k c : Nat) : faceIn k (c + 1) = (outAt c == oppI k) := by
  unfold faceIn
  rw [Nat.add_sub_cancel]
  cases outAt c == oppI k <;> simp

theorem faceOK_succ (k c : Nat) :
    faceOK k (c + 1) = (decide (c + 1 ≤ 18125) && (outAt c == k || outAt c == oppI k)) := by
  unfold faceOK
  rw [Nat.add_sub_cancel]
  simp

/-- A nonblank face of a checked row sends or receives. -/
theorem face_cases {r : TileRow} (h : rowOK r = true) (d : Direction 3) (c : Nat)
    (hc : r.code d = c + 1) : c < 18125 ∧ (outAt c = idx d ∨ outAt c = oppI (idx d)) := by
  have hf := rowOK_face h d
  rw [hc, faceOK_succ] at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hf
  exact ⟨by omega, hf.2⟩

/-- A face whose code is sent towards it is the input. -/
theorem in_of_out {r : TileRow} (h : rowOK r = true) (d : Direction 3) (c : Nat)
    (hc : r.code d = c + 1) (hout : outAt c = oppI (idx d)) : d = inp r := by
  apply eq_inp h
  rw [hc, faceIn_succ, hout]
  exact beq_self_eq_true _

/-- The face of `A` with code `c` sends unless it is `A`'s input. -/
theorem sends {rA : TileRow} (hA : rowOK rA = true) (d : Direction 3) (c : Nat)
    (hcA : rA.code d = c + 1) (hd : d ≠ inp rA) : outAt c = idx d := by
  rcases (face_cases hA d c hcA).2 with hout | hout
  · exact hout
  · exact absurd (in_of_out hA d c hcA hout) hd

/-- **Core.** `A` sends code `c` on its non-input face `d`; `B` carries `c` on `d.opposite`;
then `d.opposite` is `B`'s input. -/
theorem core {rA rB : TileRow} (hA : rowOK rA = true) (hB : rowOK rB = true) (d : Direction 3)
    (c : Nat) (hcA : rA.code d = c + 1) (hcB : rB.code d.opposite = c + 1) (hd : d ≠ inp rA) :
    d.opposite = inp rB := by
  apply in_of_out hB d.opposite c hcB
  rw [sends hA d c hcA hd, idx_opposite]

/-- A face of a checked row carries a code below `18125`. -/
theorem code_lt {r : TileRow} (h : rowOK r = true) (q : Direction 3) (c : Nat)
    (hc : r.code q = c + 1) : c < 18125 :=
  (face_cases h q c hc).1

open Tile.Construction.Origin.Orient (rowAt)

/-- One cons cell adds one to the length; used to count a list literal cell by cell. -/
theorem length_cons_of_length {α : Type} {a : α} {l : List α} {n : Nat}
    (h : l.length = n) : (a :: l).length = n + 1 := by
  rw [List.length_cons, h]

/-- The RET/CD′ list has 195 rows: peel the literal one cell at a time, the remaining count
read off the numeral at each step. -/
theorem rcRows_length : rcRows.length = 195 := by
  unfold rcRows
  repeat' apply length_cons_of_length
  exact List.length_nil

/-- A probe/race row is a row of the tree. -/
theorem rowAt_native (hc : originCheck = true) (n : Nat) (hn : n < 17842) :
    nativeRowsTree.get? n = some (rowAt n) := by
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hwf, hsz⟩, -⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨r, hr⟩ := get?_isSome hwf (by rw [hsz]; exact hn)
  simp only [rowAt, hn, ↓reduceIte, hr, Option.getD_some]

/-- **Every ORIGIN row passes the local check.** -/
theorem row_ok (hc : originCheck = true) (n : Nat) (hn : n < rowCount) :
    rowOK (rowAt n) = true := by
  have hc' := hc
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨-, -⟩, hall⟩, hrc⟩, -⟩, -⟩ := hc'
  by_cases hn' : n < 17842
  · have h := tall_get? _ nativeRowsTree hall n (rowAt n) (rowAt_native hc n hn')
    simp only [Bool.and_eq_true] at h
    exact h.1
  · have hn18 : n < 18037 := hn
    have hk : n - 17842 < rcRows.length := by rw [rcRows_length]; omega
    have hrow : rowAt n = rcRows[n - 17842] := by
      simp only [rowAt, hn', ↓reduceIte]
      exact List.getD_eq_getElem _ _ hk
    rw [hrow]
    exact List.all_eq_true.mp hrc _ (List.getElem_mem hk)

/-- Every face code of a probe/race row is in the probe/race codebook. -/
theorem row_le (hc : originCheck = true) (n : Nat) (hn : n < 17842) :
    codesLe 17931 (rowAt n) = true := by
  have hc' := hc
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨-, -⟩, hall⟩, -⟩, -⟩, -⟩ := hc'
  have h := tall_get? _ nativeRowsTree hall n (rowAt n) (rowAt_native hc n hn)
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- The seal's port code is sent on `zp`. -/
theorem out_cS (hc : originCheck = true) : outAt cS = 5 := by
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.2

/-- A checked row carrying the seal's port code `cS` on `zm` receives it there. -/
theorem cS_input (hc : originCheck = true) {r : TileRow} (h : rowOK r = true)
    (hd : r.code zm = cS + 1) : zm = inp r :=
  in_of_out h zm cS hd (by rw [out_cS hc]; rfl)

end

end Tile.Construction.Origin.Contact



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

-- source: Tile.Construction.Origin.ContactRun
section

set_option autoImplicit false

namespace Tile.Construction.Origin.ContactRun

/-- **The one kernel run of the ORIGIN contact checker.** -/
theorem originCheck_true : Tile.Construction.Origin.Contact.originCheck = true := by decide +kernel

end Tile.Construction.Origin.ContactRun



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

-- source: Tile.Construction.Orientation.Origin
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Origin

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (TileRow blankRow xm xp ym yp zm zp)

open Tile.Checker.TreeStock.Stock (dir_cases)

open Tile.Construction.Family.OriginE (rotate tag frameLabel seal0 gateTile)

open Tile.Construction.Origin.Codebook (E dp rcRows rcDecode cS cG)

open Tile.Construction.Origin.Orient (rowAt)

open Tile.Construction.Origin.Contact (rowOK inp rowCount)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

attribute [local irreducible] Tile.Construction.Family.OriginERetCDData.nativeKeys

theorem symm_opposite (j : Fin 4) :
    ∀ e : Direction 3, (σ j).symm e.opposite = ((σ j).symm e).opposite := by
  fin_cases j <;> apply dir_cases <;> decide

theorem wns_frame (j : Fin 4) (x : String) : WNs (frameLabel j (tag x)) := by
  refine ⟨"WRITER_ORIGIN_E:", List.mem_singleton_self _, ?_⟩
  unfold Tile.Construction.Family.OriginE.frameLabel Tile.Construction.Family.OriginE.tag
  split_ifs
  · simp only [String.toList_append]
    exact List.prefix_append _ _
  · simp only [String.toList_append, List.append_assoc]
    exact List.prefix_append _ _

/-- An ORIGIN-tagged label starts with `W`, and has `O` at byte `7`. -/
theorem wns_chars {l : String} (h : WNs l) :
    l.toList[0]? = some 'W' ∧ l.toList[7]? = some 'O' := by
  obtain ⟨p, hp, t, ht⟩ := h
  simp only [Tile.Construction.Origin.FrameZero.wHeads, List.mem_singleton] at hp
  subst hp
  rw [← ht]
  exact ⟨rfl, rfl⟩

theorem frame_char0 (j : Fin 4) (s : String) (c : Char) (h : s.toList[0]? = some c) :
    (frameLabel j s).toList[0]? = some c := by
  have hl : 0 < s.toList.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  unfold Tile.Construction.Family.OriginE.frameLabel
  split_ifs
  · exact h
  · rw [String.toList_append, String.toList_append, List.append_assoc,
      List.getElem?_append_left hl]
    exact h

/-- A label not starting with `W` stays outside the ORIGIN namespace in every frame. -/
theorem not_wns_frame (j : Fin 4) (s : String) (c : Char) (h : s.toList[0]? = some c)
    (hc : c ≠ 'W') : ¬ WNs (frameLabel j s) := by
  intro hw
  have h0 := (wns_chars hw).1
  rw [frame_char0 j s c h] at h0
  exact hc (Option.some.inj h0)

theorem rowTile_apply (j : Fin 4) (n : Nat) (e : Direction 3) :
    rowTile j n e = ((nt n ((σ j).symm e)).map tag).map (frameLabel j) := rfl

theorem nt_some {n : Nat} {q : Direction 3} {x : String} (h : nt n q = some x) :
    ∃ c, (rowAt n).code q = c + 1 ∧ x = E c := by
  unfold nt at h
  cases hc : (rowAt n).code q with
  | zero => rw [hc] at h; cases h
  | succ c =>
    rw [hc] at h
    exact ⟨c, rfl, (Option.some.inj h).symm⟩

theorem codesLe_code {m : Nat} {r : TileRow} (h : Tile.Construction.Origin.Contact.codesLe m r =
    true) :
    ∀ q : Direction 3, r.code q ≤ m := by
  simp only [Tile.Construction.Origin.Contact.codesLe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  apply dir_cases <;>
    simp only [Tile.Construction.Origin.Contact.c_xm, Tile.Construction.Origin.Contact.c_xp,
        Tile.Construction.Origin.Contact.c_ym,
      Tile.Construction.Origin.Contact.c_yp, Tile.Construction.Origin.Contact.c_zm,
          Tile.Construction.Origin.Contact.c_zp] <;>
    assumption

theorem originCheck : Tile.Construction.Origin.Contact.originCheck = true :=
  Tile.Construction.Origin.ContactRun.originCheck_true

/-- The installed probe/race tile `i` is row `i`. -/
theorem nativeTile_eq (i : Fin 17842) : Tile.Construction.Family.OriginE.nativeTile i =
    nt i.val := by
  funext q
  have hle := codesLe_code (Tile.Construction.Origin.Contact.row_le originCheck i.val i.isLt) q
  have hrow :
      (Tile.Checker.IndexTree.T.get? Tile.Construction.Family.OriginEProbeData.nativeRowsTree
      i.val).getD
      blankRow = rowAt i.val := by
    rw [Tile.Construction.Origin.Contact.rowAt_native originCheck i.val i.isLt, Option.getD_some]
  unfold Tile.Construction.Family.OriginE.nativeTile nt
  rw [GlueLift.liftTile_apply]
  change (Tile.Checker.TreeStock.decodePort Tile.Construction.Family.OriginEProbeData.labelCount
    (((Tile.Checker.IndexTree.T.get? Tile.Construction.Family.OriginEProbeData.nativeRowsTree
        i.val).getD
      blankRow).code q)).map Tile.Construction.Family.OriginE.nativeLabel = _
  rw [hrow]
  cases hc : (rowAt i.val).code q with
  | zero => rfl
  | succ c =>
    rw [hc] at hle
    have hlt : c < 17931 := by omega
    simp only
        [Tile.Checker.TreeStock.decodePort, Tile.Construction.Family.OriginEProbeData.labelCount,
        hlt,
      ↓reduceDIte, Option.map_some, dp, E, ↓reduceIte]
    rfl

/-- A probe/race tile of frame `j` is a row of frame `j`. -/
theorem probe_mem {j : Fin 4} {u : PhysicalTile 3 String}
    (hu : u ∈ (Tile.Construction.Family.OriginE.probeRace j).stock) : ∃ n, n < 17842 ∧ u =
        rowTile j n := by
  rw [Tile.Construction.Family.OriginE.probeRace_eq, Tile.Construction.Family.Family.stock_map,
      Finset.mem_image] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  unfold Tile.Construction.Family.OriginE.taggedFamily at ht
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image] at ht
  obtain ⟨t0, ht0, rfl⟩ := ht
  rw [Tile.Construction.Family.OriginE.nativeFamily_eq] at ht0
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht0
  refine ⟨(i : Fin 17842).val, (i : Fin 17842).isLt, ?_⟩
  change rotate j (GlueLift.liftTile tag (Tile.Construction.Family.OriginE.nativeTile i)) = _
  rw [nativeTile_eq]
  rfl

theorem rcDecode_eq (k : Nat) (hk : k < 195) : rcDecode (rcRows[k]'(by
    rw [Tile.Construction.Origin.Contact.rcRows_length]; exact hk)) = nt (17842 + k) := by
  funext q
  have hrow : rowAt (17842 + k) =
      rcRows[k]'(by rw [Tile.Construction.Origin.Contact.rcRows_length]; exact hk) := by
    simp only [rowAt, show ¬ 17842 + k < 17842 by omega, ↓reduceIte,
      show 17842 + k - 17842 = k by omega]
    exact List.getD_eq_getElem _ _ _
  unfold nt
  rw [hrow]
  unfold rcDecode Tile.Construction.Family.OriginERetCDData.mk Tile.Checker.TreeStock.TileRow.code
  split_ifs <;> rfl

/-- A RET/CD′ tile of frame `j` is a row `17842 + k` of frame `j`. -/
theorem rc_mem {j : Fin 4} {u : PhysicalTile 3 String}
    (hu : u ∈ (Tile.Construction.Family.OriginE.retCd j).stock) : ∃ k, k < 195 ∧ u =
        rowTile j (17842 + k) := by
  rw [Tile.Construction.Family.OriginE.retCd_eq, Tile.Construction.Family.Family.stock_map,
      Finset.mem_image] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image] at ht
  obtain ⟨t0, ht0, rfl⟩ := ht
  unfold Tile.Construction.Family.OriginERetCDData.nativeFamily at ht0
  rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      Tile.Construction.Origin.Codebook.rc_rows, List.mem_map] at ht0
  obtain ⟨r, hr, rfl⟩ := ht0
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [Tile.Construction.Origin.Contact.rcRows_length] at hk
  exact ⟨k, hk, by rw [rcDecode_eq k hk]; rfl⟩

theorem seal_spec : ∀ d : Direction 3, seal0 d =
    if d = ym then some sealIn else if d = zp then some (tag (E cS)) else none := by
  rw [Tile.Construction.Origin.Codebook.E_cS]
  apply dir_cases <;> decide +kernel

theorem seal_face {d : Direction 3} {z : String} (h : seal0 d = some z) :
    (d = ym ∧ z = sealIn) ∨ (d = zp ∧ z = tag (E cS)) := by
  rw [seal_spec d] at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

theorem sealIn_char0 : sealIn.toList[0]? = some 'c' := by decide +kernel

theorem gateOK_true : ∀ j : Fin 4, ∀ d : Direction 3, gateOK j d = true := by
  intro j d
  unfold gateOK
  rw [Tile.Construction.Origin.Codebook.E_cG]
  revert d
  fin_cases j <;> apply dir_cases <;> decide +kernel

/-- An ORIGIN-tagged face of a gate is its input. -/
theorem gate_face {j : Fin 4} {d : Direction 3} {l : String} (h : gateTile j d = some l)
    (hw : WNs l) : d = gateIn j := by
  have hg := gateOK_true j d
  unfold gateOK at hg
  rw [h] at hg
  dsimp only at hg
  by_contra hd
  rw [if_neg hd] at hg
  rw [(wns_chars hw).1] at hg
  exact absurd hg (by decide)

theorem tileRaw_row (j : Fin 4) (n : Nat) (hn : n < rowCount)
    (hmem : rowTile j n ∈ starInventory.stock) : tileRaw (.row j n hn hmem) = rowTile j n := rfl

theorem tileRaw_seal (j : Fin 4) (hmem : rotate j seal0 ∈ starInventory.stock) :
    tileRaw (.seal j hmem) = rotate j seal0 := rfl

theorem input_row (j : Fin 4) (n : Nat) (hn : n < rowCount)
    (hmem : rowTile j n ∈ starInventory.stock) :
    input (.row j n hn hmem) = σ j (inp (rowAt n)) := rfl

theorem input_seal (j : Fin 4) (hmem : rotate j seal0 ∈ starInventory.stock) :
    input (.seal j hmem) = σ j ym := rfl

theorem rotate_apply (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    rotate j t e = (t ((σ j).symm e)).map (frameLabel j) := rfl

/-- A row of frame `j'` showing the framed label of code `c` (frame `j`) on face `e'`: the
frames agree and the row carries code `c` on the native face. -/
theorem row_partner {j j' : Fin 4} {n' c : Nat} (hn' : n' < rowCount) (hcl : c < 18125)
    {e' : Direction 3} (hT : rowTile j' n' e' = some (frameLabel j (tag (E c)))) :
    j' = j ∧ (rowAt n').code ((σ j).symm e') = c + 1 := by
  rw [rowTile_apply] at hT
  obtain ⟨y, hy, hyl⟩ := Option.map_eq_some_iff.mp hT
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨c', hc', rfl⟩ := nt_some hx
  have hcl' := Tile.Construction.Origin.Contact.code_lt
      (Tile.Construction.Origin.Contact.row_ok originCheck n' hn') _ c' hc'
  obtain ⟨hj, hE⟩ := Tile.Construction.Origin.LabelChars.frame_sep
      (Tile.Construction.Origin.Codebook.E_lastC c' hcl')
    (Tile.Construction.Origin.Codebook.E_lastC c hcl) hyl
  have hcc := Tile.Construction.Origin.Codebook.E_injective c' c hcl' hcl hE
  subst hj hcc
  exact ⟨rfl, hc'⟩

/-- A row partner is a row source, entered on the bond face, when the bond code reaches its
input. -/
theorem row_child {j : Fin 4} {n' : Nat} (hn' : n' < rowCount) {u : PhysicalTile 3 String}
    (hu : u ∈ starInventory.stock) (hx : u = rowTile j n') {e : Direction 3}
    (hin : (σ j).symm e.opposite = inp (rowAt n')) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  subst hx
  refine ⟨.row j n' hn' hu, rfl, ?_⟩
  exact (Equiv.apply_symm_apply (σ j) e.opposite).symm.trans (congrArg (σ j) hin)

/-- **Rows.** -/
theorem row_case (j : Fin 4) (n : Nat) (hn : n < rowCount)
    (hmem : rowTile j n ∈ starInventory.stock) : Case (.row j n hn hmem) := by
  intro u e hu hpos
  obtain ⟨L, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  replace hX : ((nt n ((σ j).symm e)).map tag).map (frameLabel j) = some L := hX
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hX
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨c, hcq, rfl⟩ := nt_some hx
  have hA := Tile.Construction.Origin.Contact.row_ok originCheck n hn
  have hcl := Tile.Construction.Origin.Contact.code_lt hA _ c hcq
  by_cases hqi : (σ j).symm e = inp (rowAt n)
  · left
    exact (Equiv.apply_symm_apply (σ j) e).symm.trans (congrArg (σ j) hqi)
  right
  -- the partner's tagged face: an ORIGIN tile of the same frame
  have hrow : ∀ j' n', n' < rowCount → u = rowTile j' n' →
      ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
    intro j' n' hn' hux
    rw [hux] at hT
    obtain ⟨rfl, hcB⟩ := row_partner hn' hcl hT
    rw [symm_opposite] at hcB
    have hB := Tile.Construction.Origin.Contact.row_ok originCheck n' hn'
    have hcore := Tile.Construction.Origin.Contact.core hA hB _ c hcq hcB hqi
    exact row_child hn' hu (hux.trans rfl) (by rw [symm_opposite]; exact hcore)
  rcases Tile.Construction.Origin.Ns.origin_owner u hu e.opposite _ hT (wns_frame j (E c)) with
    ⟨j', hP | hR | hS | hG⟩
  · obtain ⟨n', hn', rfl⟩ := probe_mem hP
    exact Or.inl (hrow j' n' (Nat.lt_of_lt_of_le hn' (by decide)) rfl)
  · obtain ⟨k, hk, rfl⟩ := rc_mem hR
    exact Or.inl (hrow j' (17842 + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk 17842) (by decide)) rfl)
  · -- the seal sends `cS` towards a row input: impossible on a row output
    exfalso
    subst hS
    rw [rotate_apply] at hT
    obtain ⟨z, hz, hzl⟩ := Option.map_eq_some_iff.mp hT
    rcases seal_face hz with ⟨-, rfl⟩ | ⟨hzp, rfl⟩
    · exact not_wns_frame j' sealIn 'c' sealIn_char0 (by decide) (hzl ▸ wns_frame j (E c))
    · obtain ⟨hj, hE⟩ := Tile.Construction.Origin.LabelChars.frame_sep
        (Tile.Construction.Origin.Codebook.E_lastC cS (by decide))
            (Tile.Construction.Origin.Codebook.E_lastC c hcl) hzl
      have hcc := Tile.Construction.Origin.Codebook.E_injective cS c (by decide) hcl hE
      subst hj hcc
      rw [symm_opposite] at hzp
      have hzm : (σ j').symm e = zm := by
        rw [← Direction.opposite_opposite ((σ j').symm e), hzp]; rfl
      rw [hzm] at hcq hqi
      exact hqi (Tile.Construction.Origin.Contact.cS_input originCheck hA hcq)
  · exact Or.inr ⟨j', hG, gate_face (hG ▸ hT) (wns_frame j (E c))⟩

/-- **The seal.** -/
theorem seal_case (j : Fin 4) (hmem : rotate j seal0 ∈ starInventory.stock) :
    Case (.seal j hmem) := by
  intro u e hu hpos
  obtain ⟨L, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  replace hX : (seal0 ((σ j).symm e)).map (frameLabel j) = some L := hX
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hX
  rcases seal_face hz with ⟨hym, rfl⟩ | ⟨hzp, rfl⟩
  · left
    exact (Equiv.apply_symm_apply (σ j) e).symm.trans (congrArg (σ j) hym)
  right
  have hcS : cS < 18125 := by decide
  have hrow : ∀ j' n', n' < rowCount → u = rowTile j' n' →
      ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
    intro j' n' hn' hux
    rw [hux] at hT
    obtain ⟨rfl, hcB⟩ := row_partner hn' hcS hT
    rw [symm_opposite, hzp] at hcB
    have hB := Tile.Construction.Origin.Contact.row_ok originCheck n' hn'
    have hin := Tile.Construction.Origin.Contact.cS_input originCheck hB hcB
    exact row_child hn' hu hux (by rw [symm_opposite, hzp]; exact hin)
  rcases Tile.Construction.Origin.Ns.origin_owner u hu e.opposite _ hT (wns_frame j (E cS)) with
    ⟨j', hP | hR | hS | hG⟩
  · obtain ⟨n', hn', rfl⟩ := probe_mem hP
    exact Or.inl (hrow j' n' (Nat.lt_of_lt_of_le hn' (by decide)) rfl)
  · obtain ⟨k, hk, rfl⟩ := rc_mem hR
    exact Or.inl (hrow j' (17842 + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk 17842) (by decide)) rfl)
  · exfalso
    subst hS
    rw [rotate_apply] at hT
    obtain ⟨z, hz', hzl⟩ := Option.map_eq_some_iff.mp hT
    rcases seal_face hz' with ⟨-, rfl⟩ | ⟨hzp', rfl⟩
    · exact not_wns_frame j' sealIn 'c' sealIn_char0 (by decide) (hzl ▸ wns_frame j (E cS))
    · obtain ⟨hj, -⟩ := Tile.Construction.Origin.LabelChars.frame_sep
        (Tile.Construction.Origin.Codebook.E_lastC cS hcS)
            (Tile.Construction.Origin.Codebook.E_lastC cS hcS) hzl
      subst hj
      rw [symm_opposite, hzp] at hzp'
      exact absurd hzp' (by decide)
  · exact Or.inr ⟨j', hG, gate_face (hG ▸ hT) (wns_frame j (E cS))⟩

/-- **Every source of the block satisfies its cone clause.** -/
theorem case : ∀ s : Src, Case s
  | .row j n hn hmem => row_case j n hn hmem
  | .seal j hmem => seal_case j hmem

end

end Tile.Construction.Orientation.Origin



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

-- source: Tile.Construction.Orientation.SelectKeyedClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedClassifier

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Label PTile)

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp DigitBF)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The query is the actual source face after the installed CBP frame. -/
theorem rendered_face (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e = some p) :
    renderKeyed k idx (σk k e) = some (queryLabel k idx.parity idx.key p) := by
  rw [renderKeyed, Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  change ((Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e).map
    (Tile.Construction.Family.SelectKeyedRoute.spell k idx.parity idx.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) = _
  rw [h] <;> rfl

end Tile.Construction.Orientation.SelectKeyedClassifier



end

-- source: Tile.Construction.Orientation.SelectKeyedOrientation
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedOrientation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

open Tile.Construction.Passes.Out.BtermLiftJ (RT recvR inDir face_spec)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort recv_inputPort pred)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp)

/-- The native input recovers any Port whose designated receiver is a Role.
The launch constructor instead receives at the LU stand-in. Each path index
stays symbolic; simplification only cancels its successor/predecessor. -/
theorem inputPort_of_recvR (p : Port) (r : Role)
    (h : recvR p = RT.role r) : inputPort r = p := by
  cases p
  case launch => cases h
  all_goals
    have hr := RT.role.inj h
    subst r
    simp [inputPort, incoming]

/-- Every actual source face is its designated input, or points outward
relative to the receiving direction of that same semantic Port. -/
theorem source_face_orientation (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) :
    (p = inputPort r ∧ d = inDir (inputPort r)) ∨
      d = (inDir p).opposite := by
  rcases face_spec (RT.role r) d p h with ⟨hr, hd⟩ | hd
  · have hp := inputPort_of_recvR p r hr.symm
    exact Or.inl ⟨hp.symm, hd.trans (congrArg inDir hp.symm)⟩
  · exact Or.inr hd

/-- A non-input source face is an output of its semantic Port. -/
theorem source_outgoing (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p)
    (hne : d ≠ inDir (inputPort r)) : d = (inDir p).opposite := by
  rcases source_face_orientation r d p h with ⟨_, hd⟩ | hd
  · exact False.elim (hne hd)
  · exact hd

/-- A native Role facing a producing face with the identical Port is its
designated receiver and has that face as its native predecessor. -/
theorem matched_port_receiver (r : Role) (d : Direction 3) (p : Port)
    (hout : d = (inDir p).opposite)
    (hrecv : sourceFaces r d.opposite = some p) :
    recvR p = RT.role r ∧ inputPort r = p ∧
      inDir (inputPort r) = d.opposite := by
  rcases face_spec (RT.role r) d.opposite p hrecv with ⟨hr, hd⟩ | hd
  · have hp := inputPort_of_recvR p r hr.symm
    refine ⟨hr.symm, hp, ?_⟩
    rw [hp]
    exact hd.symm
  · rw [hout, Direction.opposite_opposite] at hd
    exact False.elim (Direction.opposite_ne_self (inDir p) hd.symm)

/-- Source-to-source specialization. The receiving Role is provided by its
actual matching face, without a receiver-existence or closure premise. -/
theorem matched_source_receiver (sender receiver : Role)
    (d : Direction 3) (p : Port)
    (hsend : sourceFaces sender d = some p)
    (hne : d ≠ inDir (inputPort sender))
    (hrecv : sourceFaces receiver d.opposite = some p) :
    recvR p = RT.role receiver ∧ inputPort receiver = p ∧
      inDir (inputPort receiver) = d.opposite :=
  matched_port_receiver receiver d p (source_outgoing sender d p hsend hne) hrecv

/-- The same native predecessor after the installed CBP direction frame.
The two semantic faces still explicitly carry the identical Port; no string
equality is silently converted to Port equality. -/
theorem matched_source_pred (k : Fin 4) (sender receiver : Index)
    (d : Direction 3) (p : Port)
    (hsend : sourceFaces sender.role d = some p)
    (hne : d ≠ inDir (inputPort sender.role))
    (hrecv : sourceFaces receiver.role d.opposite = some p) :
    pred k receiver = (σk k d).opposite := by
  have hi := (matched_source_receiver sender.role receiver.role d p hsend hne hrecv).2.2
  rw [pred, hi, σk_opp]

end Tile.Construction.Orientation.SelectKeyedOrientation



end

-- source: Tile.Construction.Orientation.SelectKeyedContact
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort pred)

open Tile.Construction.Orientation.SelectKeyedOrientation

open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows

/-- Invert an actual framed keyed face, retaining both the source port and
its exact physical spelling. This is Option elimination, not a codebook law. -/
theorem rendered_face_some (k : Fin 4) (idx : Index) (d : Direction 3)
    (label : String) (h : renderKeyed k idx (σk k d) = some label) :
    ∃ p : Port, sourceFaces idx.role d = some p ∧
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (spell k idx.parity idx.key p) = label := by
  rw [renderKeyed, Tile.Construction.Frames.Frozen.tile_apply, σk_symm] at h
  change ((sourceFaces idx.role d).map (spell k idx.parity idx.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) =
        some label at h
  obtain ⟨s, hs, hlabel⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨p, hp, hlabel⟩

/-- The deleted tail-zero producer is not silently reintroduced: every
occurrence of its port in an actual keyed role is that role's input. -/
theorem outgoing_ne_tail_zero (sender : Role) (d : Direction 3) (p : Port)
    (hface : sourceFaces sender d = some p)
    (hne : d ≠ inDir (inputPort sender)) : p ≠ .tailEdge 0 := by
  intro hp
  subst p
  have hg := sourceFaces_portFace sender d (.tailEdge 0) hface
  change d = (tailStep 0).opposite at hg
  have ho := source_outgoing sender d (.tailEdge 0) hface hne
  change d = ((tailStep 0).opposite).opposite at ho
  rw [Direction.opposite_opposite] at ho
  exact Direction.opposite_ne_self (tailStep 0) (hg.symm.trans ho)

end Tile.Construction.Orientation.SelectKeyedContact



end

-- source: Tile.Construction.Orientation.SelectKeyedLaunch
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedLaunch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedClassifier (queryLabel rendered_face)

open Tile.Construction.Orientation.SelectOccurrence (EvenOccurrence)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp DigitBF bfStem)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The terminal endpoint of the source head polyline, not a path-index scan. -/
theorem last_source_faces :
    sourceFaces (.head 50) = serial (zm, .headEdge 49) (zp, .launch) := rfl

theorem output_face (k : Fin 4) (c : LaunchKey) :
    tile k c (output k) = some (query k c) :=
  rendered_face k (index c) zp .launch (by rfl)

/-- Actual two-face support, pulled back through the installed CBP frame. -/
theorem noninput_face (k : Fin 4) (c : LaunchKey) (e : Direction 3)
    (label : String) (hface : tile k c e = some label)
    (hne : e ≠ input k) : e = output k := by
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  let d : Direction 3 := perm.symm e
  have he : σk k d = e := by
    change perm (perm.symm e) = e
    exact Equiv.apply_symm_apply _ _
  have hf : renderKeyed k (index c) (σk k d) = some label := by
    rw [he]
    exact hface
  obtain ⟨p, hp, _⟩ :=
    Tile.Construction.Orientation.SelectKeyedContact.rendered_face_some k (index c) d label hf
  change sourceFaces (.head 50) d = some p at hp
  rw [last_source_faces] at hp
  rcases serial_elim (zm, .headEdge 49) (zp, .launch) d p hp with
    ⟨hd, _⟩ | ⟨hd, _⟩
  · exact False.elim (hne (he.symm.trans (congrArg (σk k) hd)))
  · exact he.symm.trans (congrArg (σk k) hd)

/-- Whole-U* contact law for the actual odd ALIGN/PACE terminal-head
subfamily, over every positive face and every physical receiver alias. -/
theorem positive_contact (k : Fin 4) (c : LaunchKey)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (e : Direction 3)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tile k c) u e) :
    e = input k ∨ ∃ o : EvenOccurrence k, u = o.tile ∧ e.opposite = o.pred := by
  by_cases hin : e = input k
  · exact Or.inl hin
  · right
    obtain ⟨label, hsource, hreceiver⟩ :=
      Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpositive
    have hout := noninput_face k c e label hsource hin
    subst e
    have hl : label = query k c :=
      Option.some.inj (hsource.symm.trans (output_face k c))
    exact output_receiver k c u hu (by simpa only [hl] using hreceiver)

end Tile.Construction.Orientation.SelectKeyedLaunch



end

-- source: Tile.Construction.Orientation.KeyedChildren
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.KeyedChildren

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Key Port Role Index sourceFaces)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort pred)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Orientation.Keyed (Src tileRaw input)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Only the last head cell carries the consumer launch. -/
theorem launch_role {r : Role} {d : Direction 3} (h : sourceFaces r d = some .launch) :
    r = .head 50 := by
  cases r with
  | tailFork =>
      simp only [sourceFaces] at h
      split_ifs at h <;> cases h
  | middleFork =>
      simp only [sourceFaces] at h
      split_ifs at h <;> cases h
  | tailRest i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp <;> cases hp
  | lower ph i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [Tile.Construction.Family.SelectKeyedRoute.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp <;> cases hp
  | west i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [Tile.Construction.Family.SelectKeyedRoute.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp <;> cases hp
  | head i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [Tile.Construction.Family.SelectKeyedRoute.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp with hi <;> (try cases hp)
        obtain ⟨iv, hiv⟩ := i
        simp only at hi
        have h50 : iv = 50 := by omega
        subst h50
        rfl

theorem σk_zm : ∀ k : Fin 4, σk k ⟨2, .negative⟩ = ⟨2, .negative⟩ := by decide

/-- **The keyed-return contact law, every side, parity, key and role.** -/
theorem keyed_case (k : Fin 4) (idx : Index) : Case (.keyed k idx) := by
  intro u e hu hpos
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (renderKeyed k idx) u e at hpos
  obtain ⟨L, hs, hr⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  obtain ⟨d, rfl⟩ : ∃ d, σk k d = e := ⟨perm.symm e, Equiv.apply_symm_apply perm e⟩
  obtain ⟨p, hp, hpl⟩ :=
    Tile.Construction.Orientation.SelectKeyedContact.rendered_face_some k idx d L hs
  by_cases hin : d = inDir (inputPort idx.role)
  · exact Or.inl (by rw [hin]; rfl)
  subst hpl
  by_cases hl : p = .launch
  · subst hl
    obtain ⟨parity, key, role⟩ := idx
    have hrole : role = .head 50 := launch_role hp
    subst hrole
    cases key with
    | fup =>
        rcases Tile.Construction.Passes.Cbp.FupLaunch.launch_positive_contact k parity u (σk k d) hu
            hpos with
          ⟨hz, -⟩ | ⟨k', hk', hpred, rfl, hop⟩
        · exact Or.inl (hz.trans (σk_zm k).symm)
        · refine Or.inr (Or.inr (Or.inl ⟨.fup k k' hk' _ hpred hu ?_, rfl, hop⟩))
          rw [← hop, hr]
          rfl
    | bterm => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, parity, .bterm, Or.inl rfl, hr⟩)))
    | align =>
        cases parity with
        | false =>
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, false, .align, Or.inr ⟨rfl, Or.inl rfl⟩, hr⟩)))
        | true =>
            rcases Tile.Construction.Orientation.SelectKeyedLaunch.positive_contact k .align u hu _
                hpos with
              h | ⟨o, ho, hd⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, o, ho, hd⟩)))
    | pace =>
        cases parity with
        | false =>
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, false, .pace, Or.inr ⟨rfl, Or.inr rfl⟩, hr⟩)))
        | true =>
            rcases Tile.Construction.Orientation.SelectKeyedLaunch.positive_contact k .pace u hu _
                hpos with
              h | ⟨o, ho, hd⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, o, ho, hd⟩)))
  · have hr' : u (σk k d.opposite) =
        some (Tile.Construction.Return.KeyedFibre.keyedLabel k idx.parity idx.key p) := by
      rw [← σk_opp]; exact hr
    rcases Tile.Construction.Return.KeyedFibre.star_fibre k idx.parity idx.key p hl u hu _ hr' with
      ⟨r, hrf, rfl⟩ | ⟨rfl, -⟩
    · have hq : (Tile.Construction.Return.KeyedFibre.σ k).symm (σk k d.opposite) = d.opposite :=
        Equiv.symm_apply_apply _ _
      rw [hq] at hrf
      have hpred := Tile.Construction.Orientation.SelectKeyedOrientation.matched_source_pred k idx
        ⟨idx.parity, idx.key, r⟩ d p hp hin hrf
      exact Or.inr (Or.inl ⟨.keyed k ⟨idx.parity, idx.key, r⟩, rfl, hpred.symm⟩)
    · exact absurd rfl
        (Tile.Construction.Orientation.SelectKeyedContact.outgoing_ne_tail_zero idx.role d _ hp hin)

/-- **Every source of the block satisfies its case.** -/
theorem case : ∀ s : Src, Case s
  | .keyed k idx => keyed_case k idx

end Tile.Construction.Orientation.KeyedChildren



end

-- source: Tile.Construction.Orientation.Tdm
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

open Tile.Construction.Orientation.Projection (positive_faces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem delayChild_mem (u : PhysicalTile 3 String) (e : Direction 3)
    (h : DelayChild u e) : u ∈ starInventory.stock := by
  rcases h with ⟨f, mu, p, rfl, _⟩
  have member :
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
        (Tile.Construction.Passes.Delay.Driver.luTile mu p
            Tile.Construction.Passes.Delay.Control.initial) ∈
      starInventory.fibre zm
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p Tile.Construction.Passes.Delay.Control.initial 3)) f)) := by
    rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre]
    exact Finset.mem_singleton_self _
  exact (Tile.Construction.Family.Inventory.mem_fibre.mp member).1

namespace StationOwner

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end StationOwner

end Tile.Construction.Orientation.Tdm



end

-- source: Tile.Construction.Orientation.Delay
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Delay

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.Stage.J (refDly refDly_tileSet refDly_pos)

open Tile.Construction.Passes.Delay.DepositFBoundary (dlyRenderedTile dlyRenderedTile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem station_input_of_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) (d : Direction 3)
    (h : nbr ((stationList μ p s b)[i.val]'i.isLt).1 d =
      stationPrior μ p s b i) : stationInput μ p s b i = d :=
  Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ h

theorem station_route (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    RouteOK refDly (canonicalIndex refDly.tileSet)
      (Tile.Construction.Passes.Delay.StationRoute.stationInitial μ p s b false)
      (stationList μ p s b) := by
  have h := Tile.Construction.Passes.Delay.StationRoute.wholeStation_route
    refDly refDly_tileSet refDly_pos μ p s b false
  rw [Tile.Construction.Passes.Delay.StationRoute.wholeStation_template] at h
  exact h

theorem route_step_at {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L) (i : Nat) :
    ∀ (A : Finset (Position 3)) (xs : List (PhysicalMove 3 L)),
      RouteOK S index A xs → ∀ hi : i + 1 < xs.length,
      ∃ d, LocalStepOK S index
        (Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A (xs.take i))
        ⟨xs[i]'(by omega), d, xs[i + 1]'hi⟩ := by
  induction i with
  | zero =>
      intro A xs route bound
      cases xs with
      | nil => simp at bound
      | cons a xs =>
          cases xs with
          | nil => simp at bound
          | cons b rest =>
              simpa only [List.take_zero, Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter,
                List.foldl_nil, Nat.zero_add, List.getElem_cons_succ,
                List.getElem_cons_zero] using route.1
  | succ i ih =>
      intro A xs route bound
      cases xs with
      | nil => simp at bound
      | cons a xs =>
          cases xs with
          | nil => simp at bound
          | cons b rest =>
              have hbound : i + 1 < (b :: rest).length := by
                simp only [List.length_cons] at bound ⊢
                omega
              obtain ⟨d, step⟩ := ih (insert a.1 A) (b :: rest) route.2 hbound
              refine ⟨d, ?_⟩
              simpa only
                  [List.take_succ_cons, Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter,
                List.foldl_cons, List.getElem_cons_succ] using step

theorem station_step (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Nat) (hi : i + 1 < (stationList μ p s b).length) :
    ∃ d, LocalStepOK refDly (canonicalIndex refDly.tileSet)
      (Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter
        (Tile.Construction.Passes.Delay.StationRoute.stationInitial μ p s b false)
        ((stationList μ p s b).take i))
      ⟨(stationList μ p s b)[i]'(by omega), d,
        (stationList μ p s b)[i + 1]'hi⟩ :=
  route_step_at refDly (canonicalIndex refDly.tileSet) i _ _
    (station_route μ p s b) hi

theorem station_input_zero (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (h : 0 < (stationList μ p s b).length) :
    stationInput μ p s b ⟨0,h⟩ = zm := by
  apply station_input_of_geometry
  funext axis
  fin_cases axis <;> rfl

theorem station_input_of_step (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Nat) (hi : i + 1 < (stationList μ p s b).length)
    (d : Direction 3) (A : Finset (Position 3))
    (step : LocalStepOK refDly (canonicalIndex refDly.tileSet) A
      ⟨(stationList μ p s b)[i]'(by omega), d,
        (stationList μ p s b)[i + 1]'hi⟩) :
    stationInput μ p s b ⟨i + 1,hi⟩ = d.opposite := by
  apply station_input_of_geometry
  have hn : i + 1 ≠ 0 := by omega
  simp only [stationPrior, hn, dite_false, Nat.add_sub_cancel]
  rw [← step.1, nbr_nbr_opposite]

theorem station_hin (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) :
    (((stationList μ p s b)[i.val]'i.isLt).2
      (stationInput μ p s b i)).isSome = true := by
  by_cases hz : i.val = 0
  · have h0 : 0 < (stationList μ p s b).length := by have := i.isLt; omega
    have he : i = ⟨0,h0⟩ := Fin.ext hz
    subst i
    rw [station_input_zero]
    rfl
  · have hi : i.val - 1 + 1 < (stationList μ p s b).length := by
      have := i.isLt
      omega
    obtain ⟨d, step⟩ := station_step μ p s b (i.val - 1) hi
    have hidx : i.val - 1 + 1 = i.val := by omega
    have hin : stationInput μ p s b i = d.opposite := by
      have h := station_input_of_step μ p s b (i.val - 1) hi d _ step
      simpa only [hidx] using h
    rw [hin]
    have hm : ((stationList μ p s b)[i.val - 1 + 1]'hi).2 ∈
        incomingTiles refDly ((stationList μ p s b)[i.val - 1]'(by omega)).2 d := by
      rw [← indexedIncoming_eq_incomingTiles refDly
        (canonicalIndex refDly.tileSet) (canonicalIndex_checkB refDly.tileSet)]
      rw [step.2.2.1]
      exact Finset.mem_singleton_self _
    have he := (Tile.Construction.Native.RotatedRef.pos_bond_iff refDly.glue refDly_pos _ _).mp
      (mem_incomingTiles.mp hm).2
    have hsome : ((((stationList μ p s b)[i.val - 1 + 1]'hi).2)
        d.opposite).isSome = true := by
      rw [he.1]
      exact he.2
    simpa only [hidx] using hsome

/-- The incoming face of a source serial tile is present, without naming its label. -/
theorem serialTile_incoming_isSome (xs : List
    Tile.Construction.Passes.Delay.SerialClassifier.Pt)
    (producer : Tile.Construction.Passes.Delay.SerialClassifier.Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) :
    (serialTile xs producer incoming edge finalPort i
      (Tile.Construction.Passes.Fan.StructuralGuide.toward (point xs i)
          (prior xs producer i))).isSome = true := by
  rw [Tile.Construction.Passes.Delay.SerialClassifier.serialTile_incoming_face]
  rfl

theorem route_hin (μ : Mode) (p : Parity) (k : DKey) (r : Role k) :
    (roleTile μ p k r (routeInput k r)).isSome = true := by
  cases r with
  | «prefix» i =>
      exact serialTile_incoming_isSome (prefixPoints 31 0 k) (31,1,0)
        (.resetStart μ p (.live k)) (prefixEdge μ p k) (prefixFinal μ p k) i
  | tailFork h =>
      simp only [roleTile, routeInput, tailForkTile]
      simp
  | lowerFirst h i =>
      exact serialTile_incoming_isSome (lowerPoints 31 0 true) (31,8,5)
        (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
        (some (xm, .west ⟨μ,p,k,.entrance⟩)) i
  | lowerMiddle h i =>
      exact serialTile_incoming_isSome (lowerPoints 31 0 false) (31,8,5)
        (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
        (some (xm, .west ⟨μ,p,k,.entrance⟩)) i
  | west h i =>
      simp only
          [roleTile, routeInput,
          Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile,
        Tile.Construction.Passes.Delay.West.westTile]
      simp
  | middleFork h =>
      simp only [roleTile, routeInput, middleForkTile]
      simp
  | head h i =>
      exact serialTile_incoming_isSome (headPoints (-1) 0) (-1,8,5)
        (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
        (some (zp, nextLaunch μ p k)) i

theorem native_hin (s : NativeSrc) :
    (nativeTile s (nativeInput s)).isSome = true := by
  cases s with
  | inl i => exact station_hin i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2 i.2
  | inr i => exact route_hin i.1.1 i.1.2.1 (keyOf i.1.2.2.val) i.2

theorem lu_index_tile (μ : Mode) (p : Parity) (s : DState) :
    nativeTile (.inl (lu_index μ p s)) =
      Tile.Construction.Passes.Delay.Reader.readerTile μ p s false .lu := rfl

theorem lu_index_input (μ : Mode) (p : Parity) (s : DState) :
    nativeInput (.inl (lu_index μ p s)) = zm :=
  station_input_zero μ p s false _

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Guide Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

end StationSupport

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Station

end StationSupport

theorem rot_zm (j : Fin 4) : rot j zm = zm := by fin_cases j <;> rfl

namespace DecisionFork

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

end DecisionFork

namespace Travel

open Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.Construction.Travel.TrvStationOrient (strTile)

open Tile.Construction.Passes.Lift.Lift1J (Ent readerTileL)

open Tile.Construction.Travel.J (entsT)

open Tile.Construction.Travel.TrvControl (written)

theorem lnEntry_mem (p : Parity) (w : Bool) :
    lnEntry ∈ entsT p false w := by
  change lnEntry ∈ _ :: lnEntry :: _
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem lnEntry_tile (p : Parity) (s : Tile.Construction.Travel.TrvControl.State) :
    strTile p s false lnEntry = Tile.Construction.Travel.TrvReader.readerTile p s false .ln := by
  exact (Tile.Construction.Travel.J.readerTile_eqT p s false .ln).symm

theorem travelLU_positive_contact (j : Fin 4) (mu : Mode) (p : Parity)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (renderedLU j mu p) u e) :
    e = zm ∨ TRVChild u e := by
  let S := Tile.Construction.Travel.TrvControl.initial (travelMode mu)
  have rsurj : Function.Surjective (Tile.Construction.Travel.TrvStationOrient.rot j) :=
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        j.val)).surjective
  obtain ⟨d, rfl⟩ := rsurj e
  obtain ⟨L, hX, hY⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have hsupp : d = zm ∨ d = xp := by
    have hX' := hX
    rw [renderedLU, Tile.Construction.Frames.Frozen.tile_apply] at hX'
    simp only [Tile.Construction.Travel.TrvStationOrient.rot, Equiv.symm_apply_apply] at hX'
    obtain ⟨a, ha, _⟩ := Option.map_eq_some_iff.mp hX'
    simp only [initialLU, Tile.Construction.Travel.TrvReader.readerTile] at ha
    by_cases hz : d = zm
    · exact Or.inl hz
    by_cases hx : d = xp
    · exact Or.inr hx
    · simp only [hz, hx] at ha
      cases ha
  rcases hsupp with rfl | rfl
  · left
    fin_cases j <;> rfl
  · right
    have hd : (Tile.Construction.Travel.TrvStationOrient.rot j xp).opposite =
        Tile.Construction.Travel.TrvStationOrient.rot j xm := by
      exact (Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite j xp).symm
    have hb :
        renderedLU j mu p (Tile.Construction.Travel.TrvStationOrient.rot j xp) =
          Tile.Construction.Frames.Frozen.tile j (strTile p S false lnEntry)
            (Tile.Construction.Travel.TrvStationOrient.rot j xm) := by
      rw [lnEntry_tile, renderedLU, Tile.Construction.Frames.Frozen.tile_apply,
          Tile.Construction.Frames.Frozen.tile_apply]
      simp only [Tile.Construction.Travel.TrvStationOrient.rot, Equiv.symm_apply_apply]
      exact congrArg (Option.map (Tile.Construction.Frames.Frozen.label j))
        (Tile.Construction.Travel.TrvReader.lu_to_ln p S false)
    have hf : u (Tile.Construction.Travel.TrvStationOrient.rot j lnEntry.ind) =
        Tile.Construction.Frames.Frozen.tile j (strTile p S false lnEntry)
          (Tile.Construction.Travel.TrvStationOrient.rot j lnEntry.ind) := by
      change u (Tile.Construction.Travel.TrvStationOrient.rot j xm) =
        Tile.Construction.Frames.Frozen.tile j (strTile p S false lnEntry)
            (Tile.Construction.Travel.TrvStationOrient.rot j xm)
      calc
        u (Tile.Construction.Travel.TrvStationOrient.rot j xm) = some L := by
            simpa only [hd] using hY
        _ = renderedLU j mu p (Tile.Construction.Travel.TrvStationOrient.rot j xp) := hX.symm
        _ = Tile.Construction.Frames.Frozen.tile j (strTile p S false lnEntry)
            (Tile.Construction.Travel.TrvStationOrient.rot j xm) := hb
    have hu' := Tile.Construction.Travel.TrvStationRegistration.star_station p S false lnEntry
      (lnEntry_mem p (written S false)) u hu j hf
    exact ⟨j, mu, p, false, lnEntry, lnEntry_mem p _, hu'.symm, hd⟩

end Travel

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .native j p => by
      obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp (native_hin p.1)
      change (dlyRenderedTile j (nativeTile p.1) (rot j (nativeInput p.1))).isSome = true
      rw [dlyRenderedTile_face]
      simp only [Equiv.symm_apply_apply, hg, Option.map_some, Option.isSome_some]
  | .travelLU j μ p =>
      Tile.Construction.Orientation.DelayRetained.hin (.travelLU j μ p)

/-- **The TDM block's first-DELAY child is a source of this block.**  The exact first repaired
DELAY tile `dlyRenderedTile f (luTile mu p initial)` is the native LU occurrence of the station
index zero, whose designated input is `zm`; this is the `DelayChild` handoff proved by
`Tile.Construction.Orientation.Tdm` (row 23). -/
theorem delayChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : Tile.Construction.Orientation.Tdm.DelayChild u e) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  obtain ⟨f, mu, p, hu, hd⟩ := h
  have hmem : dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile mu p
          Tile.Construction.Passes.Delay.Control.initial)
      ∈ starInventory.stock :=
    Tile.Construction.Orientation.Tdm.delayChild_mem _ _ ⟨f, mu, p, rfl, hd⟩
  refine ⟨.native f ⟨.inl (lu_index mu p Tile.Construction.Passes.Delay.Control.initial), ?_⟩, ?_,
      ?_⟩
  · simpa only [InStar, lu_index_tile, Tile.Construction.Passes.Delay.Driver.luTile] using hmem
  · show dlyRenderedTile f (nativeTile (.inl (lu_index mu p
      Tile.Construction.Passes.Delay.Control.initial))) = u
    rw [hu, lu_index_tile, Tile.Construction.Passes.Delay.Driver.luTile]
  · show e.opposite = rot f (nativeInput (.inl (lu_index mu p
      Tile.Construction.Passes.Delay.Control.initial)))
    rw [lu_index_input, rot_zm]
    exact hd

/-- Every source of the full row-20 block satisfies its cone clause. -/
theorem case : ∀ s : Src, Case s
  | .native j p => native_case j p
  | .travelLU j μ p => by
      intro u e hu hpos
      rcases Travel.travelLU_positive_contact j μ p u e hu hpos with back | child
      · exact Or.inl back
      · exact Or.inr (Or.inr (Or.inr (Or.inl child)))

theorem ofRetained_tile (s : Tile.Construction.Orientation.DelayRetained.Src) :
    tileRaw (ofRetained s) = Tile.Construction.Orientation.DelayRetained.tileRaw s := by
  cases s <;> rfl

theorem ofRetained_input (s : Tile.Construction.Orientation.DelayRetained.Src) :
    input (ofRetained s) = Tile.Construction.Orientation.DelayRetained.input s := by
  cases s <;> rfl

end

end Tile.Construction.Orientation.Delay



end

-- source: Tile.Construction.Orientation.DepositBlock
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.DepositBlock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock starInventory E N
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Platform.Construction.simulator

/-- The full DELAY block's exact first-N child is a source of this block. -/
theorem nChild_src :
    ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      Tile.Construction.Orientation.Delay.NChild u e →
        ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  rintro u e ⟨a, turn, ht, hi⟩
  refine ⟨⟨a, turn, Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a⟩, ht, ?_⟩
  change e.opposite = (Tile.Construction.Family.FrameAction.standard String).rotDir turn
    (Tile.Construction.Passes.Delay.DepositRepairStock.newInputFace a
        (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a))
  exact hi

end Tile.Construction.Orientation.DepositBlock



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

/-- All parity/key sources retain only the actual unresolved launch alternative;
FUP and even-occurrence children already lie inside the sum. -/
theorem keyed_contact (s : Tile.Construction.Orientation.Keyed.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.keyed s)) u e) :
    e = input (.keyed s) ∨
      (∃ child : Src, tileRaw child = u ∧ e.opposite = input child) ∨
      Tile.Construction.Orientation.KeyedChildren.LaunchChild u e := by
  rcases Tile.Construction.Orientation.KeyedChildren.case s u e hu hpos with
    h | ⟨child,ht,hi⟩ | ⟨child,ht,hi⟩ | ⟨k,o,ht,hi⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.keyed child,ht,hi⟩)
  · exact Or.inr (Or.inl ⟨.fup child,ht,hi⟩)
  · exact Or.inr (Or.inl ⟨.gateSelect (.station k o),ht.symm,hi⟩)
  · exact Or.inr (Or.inr h)

/-- **TDM closes.**  The first DELAY child is a source of the full DELAY block and the
first TDN LO3 child is a TDN station source. -/
theorem tdm_case (s : Tile.Construction.Orientation.Tdm.Src) : SumCase (.tdm s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Tdm.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hd | ht
  · exact Or.inl h
  · exact Or.inr ⟨.tdm s', ht, hi⟩
  · obtain ⟨s', ht, hi⟩ := Tile.Construction.Orientation.Delay.delayChild_src u e hd
    exact Or.inr ⟨.delayFull s', ht, hi⟩
  · obtain ⟨s', hi', hi⟩ := tdnChild_src u e ht
    exact Or.inr ⟨.tdn s', hi', hi⟩

/-- Contact of a full DELAY source: the input, a source of the sum (the block's own sources
and the TDM sources), or one of the block's two remaining external child classes. -/
theorem delayFull_contact (s : Tile.Construction.Orientation.Delay.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.delayFull s)) u e) :
    e = input (.delayFull s) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      Tile.Construction.Orientation.Delay.NChild u e ∨ Tile.Construction.Orientation.Delay.TRVChild
          u e := by
  rcases Tile.Construction.Orientation.Delay.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hN | hT | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.delayFull s', ht, hi⟩)
  · exact Or.inr (Or.inr (Or.inl hN))
  · exact Or.inr (Or.inr (Or.inr hT))
  · exact Or.inr (Or.inl ⟨.tdm s', ht, hi⟩)

/-- The retained DELAY block's tiles are the full block's tiles. -/
theorem retained_tile (s : Tile.Construction.Orientation.DelayRetained.Src) :
    tileRaw (.delay s) = tileRaw (.delayFull (Tile.Construction.Orientation.Delay.ofRetained s)) :=
  (Tile.Construction.Orientation.Delay.ofRetained_tile s).symm

/-- The retained DELAY block's designated inputs are the full block's. -/
theorem retained_input (s : Tile.Construction.Orientation.DelayRetained.Src) :
    input (.delay s) = input (.delayFull (Tile.Construction.Orientation.Delay.ofRetained s)) :=
  (Tile.Construction.Orientation.Delay.ofRetained_input s).symm

/-- Contact of an ORIGIN source: the input, an ORIGIN source, or the ORIGIN gate child. -/
theorem origin_contact (s : Tile.Construction.Orientation.Origin.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.origin s)) u e) :
    e = input (.origin s) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      Tile.Construction.Orientation.Origin.GateChild u e := by
  rcases Tile.Construction.Orientation.Origin.case s u e hu hpos with h | ⟨s', ht, hi⟩ | hG
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.origin s', ht, hi⟩)
  · exact Or.inr (Or.inr hG)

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

/-- DELAY's initial TRAVEL station entry is a TRAVEL station source. -/
theorem delayTrvChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock) (h : Tile.Construction.Orientation.Delay.TRVChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨j, mu, p, b, en, hen, ht, hd⟩ := h
  have hmem : Tile.Construction.Frames.Frozen.tile j
      (Tile.Construction.Travel.TrvStationOrient.strTile p
      (Tile.Construction.Travel.TrvControl.initial
          (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu)) b en) ∈
      starInventory.stock := by
    rw [ht]
    exact hu
  exact ⟨.trv (.station j p _ b en ⟨hen⟩ ⟨hmem⟩), ht, hd⟩

/-- DELAY's first repaired N tile is an N deposit source. -/
theorem nChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : Tile.Construction.Orientation.Delay.NChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨s, ht, hi⟩ := Tile.Construction.Orientation.DepositBlock.nChild_src u e h
  exact ⟨.deposit s, ht, hi⟩

theorem delayFull_case (s : Tile.Construction.Orientation.Delay.Src) :
    SumCase (.base (.delayFull s)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.OrientationCertificate.delayFull_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hN | hT
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr (nChild_src u e hN)
  · exact Or.inr (delayTrvChild_src u e hu hT)

theorem retained_case (s : Tile.Construction.Orientation.DelayRetained.Src) :
    SumCase (.base (.delay s)) := by
  intro u e hu hpos
  have hpos' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (tileRaw (.base (.delayFull (Tile.Construction.Orientation.Delay.ofRetained s)))) u e := by
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Orientation.OrientationCertificate.tileRaw
        (.delayFull (Tile.Construction.Orientation.Delay.ofRetained s))) u e
    rw [← Tile.Construction.Orientation.OrientationCertificate.retained_tile s]
    exact hpos
  rcases delayFull_case (Tile.Construction.Orientation.Delay.ofRetained s) u e hu hpos' with hd | h
  · refine Or.inl ?_
    change e = Tile.Construction.Orientation.OrientationCertificate.input (.delay s)
    rw [Tile.Construction.Orientation.OrientationCertificate.retained_input s]
    exact hd
  · exact Or.inr h

theorem origin_case (s : Tile.Construction.Orientation.Origin.Src) :
    SumCase (.base (.origin s)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.OrientationCertificate.origin_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨j, ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr ⟨.originGate j, ht.symm, hi⟩

theorem keyed_case (hL : LaunchOpen) (s : Tile.Construction.Orientation.Keyed.Src) :
    SumCase (.base (.keyed s)) := by
  intro u e hu hpos
  by_cases he : e = Tile.Construction.Orientation.OrientationCertificate.input (.keyed s)
  · exact Or.inl he
  rcases Tile.Construction.Orientation.OrientationCertificate.keyed_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hLc
  · exact absurd h he
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr (hL s u e hu hpos he hLc)

theorem head_case : ∀ s : Tile.Construction.Orientation.Head.Src, SumCase (.base (.head s))
  | (true, turn) => lift (Tile.Construction.Orientation.OrientationCertificate.oddHead_case turn)
  | (false, turn) => evenHead_case turn

theorem base_case_proof (hL : LaunchOpen) :
    ∀ s : Tile.Construction.Orientation.OrientationCertificate.Src, SumCase (.base s)
  | .odd s => odd_case s
  | .raceRet s => raceRet_case s
  | .fup s => lift (Tile.Construction.Orientation.OrientationCertificate.fup_case s)
  | .head s => head_case s
  | .even s => even_case s
  | .delay s => retained_case s
  | .origin s => origin_case s
  | .probe s => probe_case s
  | .gateSelect s => gateSelect_case hL s
  | .fan s => fan_case s
  | .keyed s => keyed_case hL s
  | .tdn s => lift (Tile.Construction.Orientation.OrientationCertificate.tdn_case s)
  | .tdm s => lift (Tile.Construction.Orientation.OrientationCertificate.tdm_case s)
  | .delayFull s => delayFull_case s
  | .lft s => lft_case s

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
    ∀ (hL : LaunchOpen),
    ∀ s : Tile.Construction.Orientation.OrientationCertificate.Src, SumCase (.base s) :=
  @Tile.Construction.Orientation.Closure.base_case_proof
end
