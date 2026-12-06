-- Prove2me | solution 1 for Tile.Construction.Intake.PreEntryScript.claim_plan
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T23:11:41.192783+00:00
-- url     : https://prove2.me/submissions/83df1856-29fa-4599-9588-59173028324a

import Definitions.hex_c9.hex_fd.Def_Tile_Construction_Select_Take
import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Definitions.hex_d1.hex_0b.Def_Tile_Construction_Tower_DecoratedCommit
import Definitions.hex_49.hex_3b.Def_Tile_Construction_Transport_ReceiverGeometry
import Theorems.hex_28.hex_4f.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_2o
import Theorems.hex_aa.hex_79.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_2e
import Theorems.hex_19.hex_87.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_0o
import Theorems.hex_9d.hex_e1.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_3o
import Theorems.hex_41.hex_cc.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_0e
import Theorems.hex_38.hex_3a.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_3e
import Theorems.hex_a8.hex_17.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_1o
import Theorems.hex_d0.hex_c9.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_1e
import Theorems.hex_64.hex_96.Thm_Tile_Construction_Take_PrimeRecognition_prefixEffectFact_even
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Init.Data.Nat.Basic
import Init.Data.Repr
import Mathlib.Tactic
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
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
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Batteries.Data.Fin.Lemmas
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Data.Finset.SDiff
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
import Init.Data.List.BasicAux
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Rat.Basic
import Init.Util
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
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
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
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
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Star.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.WithBot
import Mathlib.Tactic.Tauto
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.ReaderWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.Q6serGen

theorem qrun_append (s : QState) (u v : List Bool) :
    qrun s (u ++ v) = ((qrun s u).1 ++ (qrun (qrun s u).2 v).1, (qrun (qrun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append, qrun, ih, List.cons_append]

/-- In counter `i`, one digit pair `(β, α)` is written `(β, β)`. -/
theorem pair_table : ∀ i, i < 16 → 1 ≤ i → ∀ β α : Bool,
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) := by
  decide +kernel

theorem pair_step (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) (β α : Bool) :
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) :=
  pair_table i (by omega) hi β α

/-- A separator after counter `i < 15` is copied unmarked and opens counter `i + 1`. -/
theorem sep_table : ∀ i, i < 15 → 1 ≤ i → ∀ m : Bool,
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) := by
  decide +kernel

theorem sep_step (i : Nat) (hi : 1 ≤ i) (hi' : i < 15) (m : Bool) :
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) :=
  sep_table i hi' hi m

/-- The first separator (read in the `MARK` state) is copied unmarked. -/
theorem mark_step : ∀ m : Bool, qrun qMark (sepSym m) = (sepSym false, qB 1) := by
  decide +kernel

/-- The unmarked separator after counter `15` closes the block. -/
theorem last_step : qrun (qB 15) (sepSym false) = (sepSym false, qBody) := by
  decide +kernel

/-- **One counter is restored**: from the state of counter `i`, any list of
digit pairs is written with every working digit equal to its pristine digit,
and the driver stays in counter `i`. -/
theorem counter_restore (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) :
    ∀ c : List (Bool × Bool), qrun (qB i) (pairsIn c) = (pairsOut c, qB i) := by
  intro c
  induction c with
  | nil => rfl
  | cons p c ih =>
      have hin : pairsIn (p :: c) = (bitSym p.1 ++ bitSym p.2) ++ pairsIn c := by
        simp [pairsIn]
      have hout : pairsOut (p :: c) = (bitSym p.1 ++ bitSym p.1) ++ pairsOut c := by
        simp [pairsOut]
      rw [hin, hout, qrun_append, pair_step i hi hi' p.1 p.2]
      simp only [ih]

/-- Counters `i+1 .. i+k` (each a marked or unmarked separator and a counter),
read from the state of counter `i`, are written restored and unmarked. -/
theorem fields_restore :
    ∀ (fs : List (Bool × List (Bool × Bool))) (i : Nat), 1 ≤ i → i + fs.length ≤ 15 →
      qrun (qB i) (fieldsIn fs) = (fieldsOut fs, qB (i + fs.length)) := by
  intro fs
  induction fs with
  | nil => intro i _ _; rfl
  | cons f fs ih =>
      intro i hi hlen
      simp only [List.length_cons] at hlen
      have hin : fieldsIn (f :: fs) = sepSym f.1 ++ (pairsIn f.2 ++ fieldsIn fs) := by
        simp [fieldsIn]
      have hout : fieldsOut (f :: fs) = sepSym false ++ (pairsOut f.2 ++ fieldsOut fs) := by
        simp [fieldsOut]
      rw [hin, hout, qrun_append, sep_step i hi (by omega) f.1]
      simp only
      rw [qrun_append, counter_restore (i + 1) (by omega) (by omega) f.2]
      simp only
      rw [ih (i + 1) (by omega) (by omega)]
      simp only [List.length_cons]
      refine Prod.ext rfl ?_
      simp only
      congr 1
      omega

/-- **The counter block is restored (`a := b`, marks cleared).**  For every
first counter `c₁` with separator mark `m`, and every fourteen further counters
`fs` (each with its own separator mark), the Q6SER driver entering the block in
the `MARK` state writes the block with every separator unmarked and every
working digit equal to its pristine digit, and leaves it in the `BODY` state.
Widths and digits are arbitrary. -/
theorem counterBlock_restore (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    qrun qMark (sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false) =
      (sepSym false ++ pairsOut c ++ fieldsOut fs ++ sepSym false, qBody) := by
  rw [qrun_append, qrun_append, qrun_append, mark_step m]
  simp only
  rw [counter_restore 1 le_rfl (by omega) c]
  simp only
  rw [fields_restore fs 1 le_rfl (by omega), hfs]
  simp only
  rw [last_step]

end Tile.Construction.Prefix.ReaderWord



end

-- source: Tile.Construction.Prefix.SourceStateClass
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Transition

theorem symbolStep_written (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).1 =
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (output w).getD p.1.length b := by
  unfold symbolStep
  cases h : (options.filter fun w => p.1 ++ [b] <+: w).head? with
  | none => simp [h]
  | some w => simp [h]; split_ifs <;> rfl

theorem step_body_written (p : Prefix bodyWords) (b : Bool) :
    (step (.body p) b).1 =
      match (bodyOptions.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (bodyOutput w).getD p.1.length b := by
  exact symbolStep_written bodyWords bodyOptions p b bodyOutput State.body
    (fun w => if w == separatorWord false then .probe emptyProbe else .body emptyBody)

theorem step_written_eq (s : State) (b : Bool) :
    (step s b).1 = sourceWritten s b := by
  cases s with
  | head => cases b <;> rfl
  | bad => cases b <;> rfl
  | done => cases b <;> rfl
  | d0 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | d1 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | mark p => exact (symbolStep_written separatorWords separatorOptions p b
      (fun _ => separatorWord false) _ _)
  | a i saved p => exact (symbolStep_written bitWords bitOptions p b
      (fun _ => bitWord saved) _ _)
  | b i p => exact (symbolStep_written (counterWords i) (counterOptions i) p b
      (fun w => if isBit w then w else separatorWord false) _ _)
  | body p => exact step_body_written p b
  | probe p => exact (symbolStep_written bitOrZeroSeparator
      bitOrZeroSeparatorOptions p b id _ _)
  | ending p => exact symbolStep_written endWords [endWord] p b id _ _

theorem sourceState_writtenBit (q : QState) (b : Bool) :
    (step (sourceState q) b).1 = (qdelta q b).1 := by
  rw [step_written_eq]
  cases q <;> cases b <;> decide +kernel

end Tile.Construction.Prefix.StationTemplateAgreement



end

-- source: Tile.Construction.Encoding.SideEncoder
section

set_option autoImplicit false

namespace Tile.Construction.Encoding.SideEncoder

open ATAM Geometry Simulation

variable {targetDim : ℕ}

variable (code : CanonicalTargetCode targetDim)

/-- The decoded inventory is exactly the image of the index enumeration. -/
theorem mem_tileFinset_iff (t : TargetTile code) :
    t ∈ code.tileFinset ↔ ∃ j : Fin code.tiles.length, tileAt code j = t := by
  simp only [CanonicalTargetCode.tileFinset, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨tc, htc, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem htc
    exact ⟨⟨i, hi⟩, congrArg code.decodeTile hget⟩
  · rintro ⟨j, rfl⟩
    exact ⟨code.tiles[(j : ℕ)]'j.isLt, List.getElem_mem j.isLt, rfl⟩

/-- Every enumerated index decodes into the inventory. -/
theorem tileAt_mem_tileFinset (j : Fin code.tiles.length) :
    tileAt code j ∈ code.tileFinset :=
  (mem_tileFinset_iff code (tileAt code j)).mpr ⟨j, rfl⟩

variable (hcode : code.Valid) (t' : TargetTile code) (e : Direction targetDim)

/-- Raw membership in the binding set. -/
theorem mem_bindingSet (t : TargetTile code) :
    t ∈ bindingSet code hcode t' e ↔
      t ∈ code.tileFinset ∧ Binds code hcode t' e t := by
  simp only [bindingSet, Finset.mem_filter]

/-- Membership in the index-level binding set. -/
theorem mem_bindingIdx (j : Fin code.tiles.length) :
    j ∈ bindingIdx code hcode t' e ↔ Binds code hcode t' e (tileAt code j) := by
  simp only [bindingIdx, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `n` marks exactly the non-binders. -/
theorem markAt_eq_n_iff (j : Fin code.tiles.length) :
    markAt code hcode t' e j = Mark.n ↔
      ¬ Binds code hcode t' e (tileAt code j) := by
  unfold markAt
  by_cases h : Binds code hcode t' e (tileAt code j) <;>
    by_cases h2 : LaterBinds code hcode t' e j <;> simp [h, h2]

/-- `f` marks exactly a binder with no later binder. -/
theorem markAt_eq_f_iff (j : Fin code.tiles.length) :
    markAt code hcode t' e j = Mark.f ↔
      Binds code hcode t' e (tileAt code j) ∧ ¬ LaterBinds code hcode t' e j := by
  unfold markAt
  by_cases h : Binds code hcode t' e (tileAt code j) <;>
    by_cases h2 : LaterBinds code hcode t' e j <;> simp [h, h2]

/-- The `f` entry, if any, sits at the last binding index. -/
theorem f_is_last (j : Fin code.tiles.length)
    (hj : markAt code hcode t' e j = Mark.f) (k : Fin code.tiles.length)
    (hk : Binds code hcode t' e (tileAt code k)) : k ≤ j := by
  rw [markAt_eq_f_iff] at hj
  by_contra h
  exact hj.2 ⟨k, not_le.mp h, hk⟩

/-- An `f` is printed on a side exactly when something binds on that side. -/
theorem exists_f_iff :
    (∃ j : Fin code.tiles.length, markAt code hcode t' e j = Mark.f) ↔
      (bindingSet code hcode t' e).Nonempty := by
  constructor
  · rintro ⟨j, hj⟩
    rw [markAt_eq_f_iff] at hj
    exact ⟨tileAt code j,
      (mem_bindingSet code hcode t' e _).mpr ⟨tileAt_mem_tileFinset code j, hj.1⟩⟩
  · rintro ⟨t, ht⟩
    rw [mem_bindingSet] at ht
    obtain ⟨j, rfl⟩ := (mem_tileFinset_iff code t).mp ht.1
    have hne : (bindingIdx code hcode t' e).Nonempty :=
      ⟨j, (mem_bindingIdx code hcode t' e j).mpr ht.2⟩
    refine ⟨(bindingIdx code hcode t' e).max' hne, ?_⟩
    rw [markAt_eq_f_iff]
    refine ⟨(mem_bindingIdx code hcode t' e _).mp
      ((bindingIdx code hcode t' e).max'_mem hne), ?_⟩
    rintro ⟨k, hlt, hk⟩
    exact absurd ((bindingIdx code hcode t' e).le_max' k
      ((mem_bindingIdx code hcode t' e k).mpr hk)) (not_le.mpr hlt)

end Tile.Construction.Encoding.SideEncoder



end

-- source: Tile.Construction.Passes.Out.CarriedWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

end Scan

theorem out_cnts (d : Fin 4) (q : OState) (l : List (Bool × Bool)) :
    scan (outStep d) q (l.map fun x => Sym.cnt x.1 x.2) = (l.map fun x => Sym.cnt x.1 x.2, q) :=
  scan_id _ fun x hx => by
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    rfl

/-- OUT on `CB`: every counter copied, every `S` unstarred, state unchanged. -/
theorem out_cb (d : Fin 4) (q : OState) (ss : Option ℕ) :
    ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
      scan (outStep d) q (cbSyms ss i cb) = (cbSyms none i cb, q)
  | i, [] => by simp [cbSyms]
  | i, x :: cs => by
      simp only [cbSyms]
      exact scan_cons_eq _ (q1 := q) (by simp [outStep])
        (scan_append_eq _ (out_cnts d _ x) (out_cb d q ss (i + 1) cs))

theorem out_flags (d : Fin 4) (K : ℕ) (ins : Bool) (sg : ℕ) (tg : Bool) (L L' : Bool)
    (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark) (ok : Bool),
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (flagSyms L em t i ms) =
        (flagSyms L' none none i ms,
          ⟨K, ins, sg, tg, ok || (tg && ms.any fun x => decide (x ≠ Mark.n))⟩)
  | i, [], ok => by simp [flagSyms]
  | i, x :: ms, ok => by
      simp only [flagSyms]
      have h1 : outStep d ⟨K, ins, sg, tg, ok⟩
          (Sym.flag x (L && decide (em = some i)) (L && decide (t = some i))) =
          (Sym.flag x (L' && decide ((none : Option ℕ) = some i))
            (L' && decide ((none : Option ℕ) = some i)),
            ⟨K, ins, sg, tg, ok || (tg && decide (x ≠ Mark.n))⟩) := by
        simp [outStep]
      rw [scan_cons_eq _ h1 (out_flags d K ins sg tg L L' em t (i + 1) ms _)]
      simp only [List.any_cons, Prod.mk.injEq, OState.mk.injEq, true_and]
      cases ok <;> cases tg <;> simp

theorem out_seg (c : Content) (d : Fin 4) (K a r : ℕ) (live : Option (ℕ × Fin 4))
    (em t : Option ℕ) (s : Fin 4) (i : ℕ) (hi : i = s.val) (tg ok : Bool) :
    scan (outStep d) ⟨K, decide (a = r), i, tg, ok⟩ (segSyms c live em t r s) =
      (segSyms c (some (a, outSide d K)) none none r s,
        ⟨K, decide (a = r), i + 1, decide (some (a, outSide d K) = some (r, s)),
          ok || (decide (some (a, outSide d K) = some (r, s)) &&
            (c.tab r s).any fun x => decide (x ≠ Mark.n))⟩) := by
  have hT : (decide (a = r) && decide (i = turnSeg d K)) =
      decide (some (a, outSide d K) = some (r, s)) := by
    subst hi
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, outSide]
    by_cases h1 : a = r <;> by_cases h2 : s.val = turnSeg d K <;> simp [h1, h2, eq_comm]
  simp only [segSyms]
  refine scan_cons_eq _ ?_ (out_flags d K (decide (a = r)) (i + 1)
    (decide (some (a, outSide d K) = some (r, s))) (decide (live = some (r, s)))
    (decide (some (a, outSide d K) = some (r, s))) em t 0 (c.tab r s) ok)
  simp [outStep, hT]

theorem out_rec (c : Content) (d : Fin 4) (K a r : ℕ) (mk : Marks) (hdag : mk.bdag = some a)
    (ins : Bool) (sg : ℕ) (tg ok : Bool) :
    ∃ q' : OState,
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (recSyms c mk r) =
        (recSyms c (outMarksK d K a) r, q') ∧ q'.dig = K ∧
        q'.ok = (ok || (decide (a = r) && (c.tab a (outSide d K)).any fun x =>
            decide (x ≠ Mark.n))) := by
  have hB : outStep d ⟨K, ins, sg, tg, ok⟩
      (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))) =
      (Sym.B (decide ((none : Option ℕ) = some r)) (decide ((none : Option ℕ) = some r)),
        ⟨K, decide (a = r), 0, false, ok⟩) := by
    simp [outStep, hdag]
  have S0 := out_seg c d K a r mk.live mk.em mk.t 0 0 rfl false ok
  refine ⟨_, scan_cons_eq _ hB (scan_append_eq _ (scan_append_eq _ (scan_append_eq _ S0
    (out_seg c d K a r mk.live mk.em mk.t 1 (0 + 1) rfl _ _))
    (out_seg c d K a r mk.live mk.em mk.t 2 (0 + 1 + 1) rfl _ _))
    (out_seg c d K a r mk.live mk.em mk.t 3 (0 + 1 + 1 + 1) rfl _ _)),
    rfl, ?_⟩
  simp only
  generalize outSide d K = sd
  by_cases har : a = r
  · subst har
    fin_cases sd <;> cases ok <;> simp
  · simp [har]

theorem out_recs (c : Content) (d : Fin 4) (K a : ℕ) (mk : Marks) (hdag : mk.bdag = some a) :
    ∀ (k r : ℕ) (ins : Bool) (sg : ℕ) (tg ok : Bool), ∃ q' : OState,
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (recsFrom c mk r k) =
        (recsFrom c (outMarksK d K a) r k, q') ∧ q'.dig = K ∧
        q'.ok = (ok || (decide (r ≤ a ∧ a < r + k) &&
          (c.tab a (outSide d K)).any fun x => decide (x ≠ Mark.n)))
  | 0, r, ins, sg, tg, ok => by
      refine ⟨⟨K, ins, sg, tg, ok⟩, by simp [recsFrom], rfl, ?_⟩
      rw [decide_eq_false (show ¬ (r ≤ a ∧ a < r + 0) by omega)]
      simp
  | k + 1, r, ins, sg, tg, ok => by
      obtain ⟨q1, h1, hd1, ho1⟩ := out_rec c d K a r mk hdag ins sg tg ok
      obtain ⟨q2, h2, hd2, ho2⟩ := out_recs c d K a mk hdag k (r + 1) q1.insel q1.seg
        q1.tgt q1.ok
      refine ⟨q2, ?_, hd2, ?_⟩
      · have hq1 : q1 = ⟨K, q1.insel, q1.seg, q1.tgt, q1.ok⟩ := by
          cases q1; simp_all
        rw [hq1] at h1
        simp only [recsFrom]
        exact scan_append_eq _ h1 h2
      · rw [ho2, ho1]
        by_cases h1 : a = r
        · subst h1; simp
        · by_cases h2 : r + 1 ≤ a ∧ a < r + 1 + k
          · simp [h1, h2.1, h2.2, show r ≤ a ∧ a < r + (k + 1) from ⟨by omega, by omega⟩]
          · simp only [h1, decide_false, Bool.false_and, Bool.or_false]
            have h3 : ¬ (r ≤ a ∧ a < r + (k + 1)) := by omega
            first
              | (simp only [decide_eq_false h2, decide_eq_false h3, Bool.false_and, Bool.or_false]; done)
              | (rw [decide_eq_false h2, decide_eq_false h3]; done)
              | (simp [h2, h3]; done)

/-- **One OUT_k pass** (ROUND3 6.10 as amended by R4 X-5; `b2.py` `out`).  On
any word whose `B†` is on record `a` (`1 ≤ a ≤ n`), whatever its other marks,
the OUT pass of the driver for winner side `d` produces the word with `LIVE` on
segment `turnSeg d k` of record `a`, `SEG` on every other segment, and no
`S*`, `B*`, `B†`, EM or T; it exposes `LIFT` exactly when that segment has a
takeable flag and `HALT` otherwise.  The star of `CB_k` is placed afterwards by
`LIFT_1` (`lift1_pass`). -/
theorem out_pass (c : Content) (d : Fin 4) (mk : Marks) (a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ c.n)
    (hdag : mk.bdag = some a) :
    outPass d (render c mk) =
      (render c (outMarks d c a),
        if (c.tab a (outSide d (digVal c.dig))).any (fun x => decide (x ≠ Mark.n))
        then Key.LIFT else Key.HALT) := by
  set K := digVal c.dig with hK
  set A := (c.tab a (outSide d K)).any (fun x => decide (x ≠ Mark.n)) with hA
  have hD : scan (outStep d) ⟨0, false, 0, false, false⟩ [Sym.D c.dig.1, Sym.D c.dig.2] =
      ([Sym.D c.dig.1, Sym.D c.dig.2], ⟨K, false, 0, false, false⟩) := by
    simp [scan, outStep, hK, digVal]
  have hcbS := out_cb d ⟨K, false, 0, false, false⟩ mk.sstar 0 c.cb
  have hS1 : scan (outStep d) ⟨K, false, 0, false, false⟩ [Sym.S false] =
      ([Sym.S false], ⟨K, false, 0, false, false⟩) := by
    simp [scan, outStep]
  have hB0 : outStep d ⟨K, false, 0, false, false⟩
      (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))) =
      (Sym.B (decide ((none : Option ℕ) = some 0)) (decide ((none : Option ℕ) = some 0)),
        ⟨K, false, 0, false, false⟩) := by
    simp [outStep, hdag, show a ≠ 0 by omega]
  obtain ⟨q', hrecs, hd', ho'⟩ := out_recs c d K a mk hdag c.n 1 false 0 false false
  have hq' : q' = ⟨K, q'.insel, q'.seg, q'.tgt, A⟩ := by
    cases q'
    simp only at hd' ho'
    simp [hd', ho', hA, show 1 ≤ a ∧ a < 1 + c.n from ⟨ha1, by omega⟩]
  rw [hq'] at hrecs
  have hpost : scan (outStep d) ⟨K, q'.insel, q'.seg, q'.tgt, A⟩ (postSyms c) =
      (postSyms c, ⟨K, q'.insel, q'.seg, q'.tgt, A⟩) :=
    scan_id _ fun x hx => by
      simp only [postSyms, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | ⟨y, _, rfl⟩ | rfl | rfl <;> rfl
  have hall := scan_append_eq _ (scan_append_eq _ (scan_append_eq _ (scan_append_eq _ hD hcbS) hS1)
    (scan_cons_eq _ hB0 hrecs)) hpost
  have hall' : scan (outStep d) ⟨0, false, 0, false, false⟩ (render c mk) =
      (render c (outMarks d c a), ⟨K, q'.insel, q'.seg, q'.tgt, A⟩) := hall
  simp only [outPass, hall', outKey]

theorem count_live_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).count (Sym.SEG true) = 0
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by simp [flagSyms, count_live_flagSyms L em t (i + 1) ms]

theorem count_live_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) :
    (segSyms c live em t r s).count (Sym.SEG true) = if live = some (r, s) then 1 else 0 := by
  simp only [segSyms, List.count_cons, count_live_flagSyms]
  by_cases h : live = some (r, s) <;> simp [h]

theorem count_live_segsOf (c : Content) (a : ℕ) (sd : Fin 4) (em t : Option ℕ) (r : ℕ) :
    (segsOf c (some (a, sd)) em t r).count (Sym.SEG true) = if a = r then 1 else 0 := by
  simp only [segsOf, List.count_append, count_live_segSyms, Option.some.injEq, Prod.mk.injEq]
  by_cases h : a = r
  · subst h; fin_cases sd <;> simp
  · simp [h]

theorem count_live_recsFrom (c : Content) (mk : Marks) (a : ℕ) (sd : Fin 4)
    (hlive : mk.live = some (a, sd)) : ∀ (k r : ℕ),
    (recsFrom c mk r k).count (Sym.SEG true) = if r ≤ a ∧ a < r + k then 1 else 0
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom, recSyms, List.count_append, List.count_cons, hlive,
        count_live_segsOf, count_live_recsFrom c mk a sd hlive k (r + 1)]
      by_cases h1 : a = r
      · subst h1; simp
      · by_cases h2 : r + 1 ≤ a ∧ a < r + 1 + k
        · simp [h1, h2.1, h2.2, show r ≤ a ∧ a < r + (k + 1) from ⟨by omega, by omega⟩]
        · have h3 : ¬ (r ≤ a ∧ a < r + (k + 1)) := by omega
          first
            | (simp only [if_neg h2, if_neg h3]; simp [h1]; done)
            | (rw [if_neg h2, if_neg h3]; simp [h1]; done)
            | (simp [h1, h2, h3]; done)

theorem count_live_plain (l : List Sym) (h : ∀ x ∈ l, Plain x) : l.count (Sym.SEG true) = 0 :=
  List.count_eq_zero.mpr fun hx => by simpa [Plain] using h _ hx

/-- **Exactly one `LIVE`** in any laid-out word whose LIVE mark is on a real
record (ROUND3 D-l). -/
theorem render_count_live (c : Content) (mk : Marks) (a : ℕ) (sd : Fin 4)
    (hlive : mk.live = some (a, sd)) (ha1 : 1 ≤ a) (han : a ≤ c.n) :
    (render c mk).count (Sym.SEG true) = 1 := by
  simp only [render, List.count_append, List.count_cons,
    count_live_plain _ (plain_preSyms c mk), count_live_plain _ (plain_postSyms c),
    count_live_recsFrom c mk a sd hlive c.n 1]
  simp [show 1 ≤ a ∧ a < 1 + c.n from ⟨ha1, by omega⟩]

theorem pfx_cb (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).map pfxSym = cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  | _, [] => rfl
  | i, c :: cs => by
      simp [cbSyms, pfx_cb ss (i + 1) cs, pfxSym, Function.comp_def]

theorem pfx_flags (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).map pfxSym = flagSyms L none none i ms
  | _, [] => rfl
  | i, m :: ms => by simp [flagSyms, pfx_flags L em t (i + 1) ms, pfxSym]

theorem pfx_recs (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).map pfxSym = recsFrom c.restore (pfxMarks mk) r k
  | 0, _ => rfl
  | k + 1, r => by
      simp only [recsFrom, List.map_append, List.map_cons, recSyms, segsOf, segSyms, pfx_flags,
        pfxSym, pfx_recs c mk k (r + 1)]
      rfl

/-- **PFX** (ROUND3 6.3 (a)): the working row is the delivered word with
`a := b` in every counter and every mark except `LIVE` cleared. -/
theorem pfx_pass (c : Content) (mk : Marks) :
    pfxPass (render c mk) = render c.restore (pfxMarks mk) := by
  simp [pfxPass, render, preSyms, postSyms, pfx_cb, pfx_recs, pfxSym, pfxMarks,
    Content.restore, Function.comp_def]

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

end ScanO

end Tile.Construction.Passes.Out.CarriedWord



end

-- source: Tile.Construction.Select.CarriedWordSelection
section

set_option autoImplicit false

namespace Tile.Construction.Select.CarriedWordSelection

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark TargetTile tileAt bindingSet markAt Binds)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Encoding.TileSetEncoder (Side4)

open Tile.Construction.Passes.Out.CarriedWord

/-- A segment's tiles bind across the opposite of the segment's own direction. -/
theorem segDir_eq (s : Fin 4) : segDir s = (side4 s).dir.opposite := by
  rw [segDir, side4_add_two, Tile.Construction.Encoding.TileSetEncoder.Side4.dir_opp]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **The takeable flags are the Tile.Construction.Encoding.SideEncoder candidates.**  In segment
`s` of record `r`, the flag at ordinal `j` is takeable (`≠ n`) exactly when tile `j`
is in the binding set of the record's tile across that side. -/
theorem takeable_iff_mem_bindingSet (r : ℕ) (h : 1 ≤ r ∧ r ≤ code.tiles.length) (s : Fin 4)
    (j : Fin code.tiles.length) :
    (codeTab code hcode r s)[(j : ℕ)]'(by
        rw [codeTab_eq code hcode r h, List.length_ofFn]; exact j.isLt) ≠ Mark.n ↔
      tileAt code j ∈ bindingSet code hcode (recTile code r h) (segDir s) := by
  simp only [codeTab_eq code hcode r h, List.getElem_ofFn, ne_eq,
    Tile.Construction.Encoding.SideEncoder.markAt_eq_n_iff, not_not,
        Tile.Construction.Encoding.SideEncoder.mem_bindingSet,
    Tile.Construction.Encoding.SideEncoder.tileAt_mem_tileFinset, true_and]

end Tile.Construction.Select.CarriedWordSelection



end

-- source: Tile.Construction.Select.Word
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

namespace Data

variable (D : Data)

end Data

namespace Data

variable {D : Data}

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.SiteIndex
section

set_option autoImplicit false

namespace Tile.Construction.Select.SiteIndex

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem recsFrom_split (c : Content) (mk : Marks) :
    ∀ (k a l : ℕ), recsFrom c mk a (k + l) = recsFrom c mk a k ++ recsFrom c mk (a + k) l
  | 0, a, l => by simp [recsFrom]
  | k + 1, a, l => by
      rw [show k + 1 + l = (k + l) + 1 by omega, recsFrom, recsFrom_split c mk k (a + 1) l,
        recsFrom]
      simp [show a + 1 + k = a + (k + 1) by omega]

end Tile.Construction.Select.SiteIndex



end

-- source: Tile.Construction.Select.OutTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem turnSeg_lt (d : Fin 4) (k : ℕ) : turnSeg d k < 4 := Nat.mod_lt _ (by norm_num)

/-- The clamp is a bisimulation of `outStep`: same output symbol. -/
theorem outStep_normO_fst (d : Fin 4) (q : OState) (s : Sym) :
    (outStep d (normO q) s).1 = (outStep d q s).1 := by
  obtain ⟨dig, insel, seg, tgt, ok⟩ := q
  have ht := turnSeg_lt d dig
  cases s with
  | SEG l =>
      rcases Nat.lt_or_ge seg 4 with h | h
      · have hm : min seg 4 = seg := Nat.min_eq_left h.le
        simp only [normO, hm]
      · have hm : min seg 4 = 4 := Nat.min_eq_right h
        have h4 : (4 : ℕ) ≠ turnSeg d dig := by omega
        have hs : seg ≠ turnSeg d dig := by omega
        simp [outStep, normO, hm, h4, hs]
  | _ => simp [outStep, normO]

/-- The clamp is a bisimulation of `outStep`: same clamped state. -/
theorem outStep_normO_snd (d : Fin 4) (q : OState) (s : Sym) :
    normO (outStep d (normO q) s).2 = normO (outStep d q s).2 := by
  obtain ⟨dig, insel, seg, tgt, ok⟩ := q
  have ht := turnSeg_lt d dig
  cases s with
  | SEG l =>
      rcases Nat.lt_or_ge seg 4 with h | h
      · have hm : min seg 4 = seg := Nat.min_eq_left h.le
        simp only [normO, hm]
      · have hm : min seg 4 = 4 := Nat.min_eq_right h
        have h4 : (4 : ℕ) ≠ turnSeg d dig := by omega
        have hs : seg ≠ turnSeg d dig := by omega
        simp only [outStep, normO, hm, h4, hs, OState.mk.injEq, decide_false, Bool.and_false,
          true_and, and_true]
        omega
  | B st dg => simp [outStep, normO]
  | _ => simp only [outStep, normO, OState.mk.injEq, true_and, and_true]; omega

theorem outStepN_eq (d : Fin 4) (n : ℕ) (q : OState) (s : Sym) :
    outStepN d (n, normO q) s =
      ((outStep d q s).1, (n + (if isD s then 1 else 0), normO (outStep d q s).2)) := by
  cases s with
  | E => simp [outStepN, outStep, isD]
  | _ => simp only [outStepN]; rw [outStep_normO_fst, outStep_normO_snd]

/-- **The finite scan computes `outStep`**: output, digit count, and the
clamped state. -/
theorem scan_outStepN (d : Fin 4) : ∀ (w : List Sym) (n : ℕ) (q : OState),
    scan (outStepN d) (n, normO q) w =
      ((scan (outStep d) q w).1, (n + w.countP isD, normO (scan (outStep d) q w).2))
  | [], n, q => by simp [scan]
  | s :: w, n, q => by
      have ih := scan_outStepN d w (n + (if isD s then 1 else 0)) (outStep d q s).2
      rw [scan_cons_eq (outStepN d) (outStepN_eq d n q s) ih]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show n + (if isD s then 1 else 0) + w.countP isD = n + (s :: w).countP isD
      rw [List.countP_cons]
      generalize (if isD s = true then 1 else 0) = k
      omega

theorem normO_oq0 : normO oq0 = oq0 := rfl

/-- **At most two digits make an admissible OUT run.** -/
theorem admRun_out (d : Fin 4) : ∀ (w : List Sym) (g : ℕ × OState),
    g.1 + w.countP isD ≤ 2 → AdmRun (outStepN d) outAdm g w
  | [], _, _ => trivial
  | s :: w, g, h => by
      simp only [List.countP_cons] at h
      cases s with
      | D x =>
          simp only [isD, if_true] at h
          exact ⟨by simp [outAdm]; omega, admRun_out d w _ (by simp [outStepN, isD]; omega)⟩
      | E => exact ⟨rfl, admRun_out d w _ (by simpa [outStepN, isD] using h)⟩
      | _ => exact ⟨rfl, admRun_out d w _ (by simpa [outStepN, isD] using h)⟩

theorem isD_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).countP isD = 0
  | _, [] => by simp [cbSyms]
  | i, c :: cs => by
      simp only [cbSyms, List.countP_cons, List.countP_append, isD_cbSyms ss (i + 1) cs]
      simp [isD, List.countP_map, Function.comp_def]

theorem isD_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ), (recsFrom c mk r k).countP isD = 0
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom, recSyms, List.countP_append, List.countP_cons,
          isD_recsFrom c mk k (r + 1)]
      have : (segsOf c mk.live mk.em mk.t r).countP isD = 0 :=
        List.countP_eq_zero.mpr fun x hx => by
          have := inSeg_segsOf c _ _ _ r x hx
          cases x <;> simp_all [InSeg, isD]
      simp [this, isD]

/-- **A carried word has exactly two digits.** -/
theorem countP_isD_render (c : Content) (mk : Marks) : (rowF c mk).countP isD = 2 := by
  simp only [rowF, preSyms, List.countP_append, List.countP_cons, isD_cbSyms, isD_recsFrom,
    List.countP_nil]
  simp [isD, List.countP_map, Function.comp_def]

/-- **Every carried word is an admissible OUT run.** -/
theorem admRun_rowF_out (d : Fin 4) (c : Content) (mk : Marks) :
    AdmRun (outStepN d) outAdm oq0N (rowF c mk) :=
  admRun_out d _ _ (by rw [countP_isD_render]; rfl)

/-- Every symbol of a carried word without `S*` is in the OUT alphabet. -/
theorem rowF_out (c : Content) (mk : Marks) (hs : mk.sstar = none) :
    ∀ x ∈ rowF c mk, x ∈ outAlphabet := by
  apply rowF_mem outAlphabet c mk hs
  · intro x; cases x <;> simp [outAlphabet]
  · intro x hx; simp [outAlphabet, hx]
  · intro st r; cases st <;> cases decide (mk.bdag = some r) <;> simp [outAlphabet]
  · intro x hx
    cases x with
    | SEG l => cases l <;> simp [outAlphabet]
    | flag m e t => simp [outAlphabet, flag_mem m e t]
    | _ => simp [InSeg] at hx

namespace BFOutTable

variable (T : BFOutTable)

/-- **The table computes `outPass`** on the whole carried word: the written
bits, and the reset key matched against `kidOut`. -/
theorem out_table (c : Content) (hc : Framed c) (mk : Marks) (hs : mk.sstar = none) :
    (T.base.data.tableScan T.outStart ((true, false) :: bitsF (render c mk))).2 =
        true :: (outPass T.side (render c mk)).1.flatMap encF ∧
      T.base.data.keyOK (kidOut T.keyBterm) (outPass T.side (render c mk)).2
        (T.base.data.keyOf (Data.tableRun T.base.data T.outStart
          ((true, false) :: bitsF (render c mk)))) = true := by
  rw [render_eq_rowF]
  obtain ⟨hph, hfin⟩ := render_phRun c hc mk hs
  obtain ⟨hw, hk⟩ := Data.wrapped_pass T.base.data (outStepN T.side) outAdm outAlphabet
    T.out_scan T.out_end T.out_header (fun _ => rfl) (rowF c mk) (rowF_out c mk hs) hph hfin
    (admRun_rowF_out T.side c mk)
  have hsc := scan_outStepN T.side (rowF c mk ++ [Sym.E]) 0 oq0
  rw [normO_oq0] at hsc
  have hsc' : scan (outStepN T.side) oq0N (rowF c mk ++ [Sym.E]) = _ := hsc
  rw [hsc'] at hw hk
  exact ⟨hw, hk⟩

end BFOutTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

variable {D}

end Data

theorem flagSyms_sel (L : Bool) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L none none i ms, x ∈ selAlphabetF
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases m <;> simp [selAlphabetF, alphabet]
      · exact flagSyms_sel L (i + 1) ms x hx

/-- Every symbol of the carried word SELECT reads (only `LIVE` marked) is in
the SELECT alphabet. -/
theorem rowF_sel (c : Content) (lv : ℕ × Fin 4) : ∀ x ∈ rowF c (selInMarks lv), x ∈
    selAlphabetF := by
  have hseg : ∀ r, ∀ x ∈ segsOf c (some lv) none none r, x ∈ selAlphabetF := by
    intro r x hx
    simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    all_goals first
      | (subst h; cases decide (some lv = some (r, _)) <;> simp [selAlphabetF, alphabet])
      | exact flagSyms_sel _ 0 _ x h
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈
      selAlphabetF := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · simp [selAlphabetF, auxAlphabet]
        · cases y.1 <;> cases y.2 <;> simp [selAlphabetF, auxAlphabet]
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c (selInMarks lv) r k, x ∈ selAlphabetF := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [selInMarks, selAlphabetF, alphabet]
        · exact hseg r x hx
        · exact ih (r + 1) x hx
  have hD : ∀ y, Sym.D y ∈ selAlphabetF := by intro y; cases y <;> simp [selAlphabetF, alphabet]
  intro x hx
  simp only [rowF, preSyms, selInMarks, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; cases y <;> simp [selAlphabetF, auxAlphabet])
    | (subst h; first
        | exact hD _
        | simp [selAlphabetF, alphabet, auxAlphabet])

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Prefix.StationHandoffTransition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationHandoffTransition

open Q6serGen Tile.Construction.Prefix.Transition

/-- The typed source adapter commutes with the next-state component of the
numeric generator. The kernel checks each finite control branch once, over the constructor
indices of the generated states (`QState.ofNat`, `QState.ofNat_ctorIdx`); the elaborator never
reduces a branch. -/
theorem sourceState_next (q : QState) (b : Bool) :
    (step (sourceState q) b).2 = sourceState (qdelta q b).2 := by
  have key : ∀ n, n < 447 → ∀ b : Bool,
      (step (sourceState (QState.ofNat n)) b).2 = sourceState (qdelta (QState.ofNat n) b).2 := by
    decide +kernel
  have hlt : q.ctorIdx < 447 := by cases q <;> decide
  have h := key q.ctorIdx hlt b
  rw [QState.ofNat_ctorIdx] at h
  exact h

/-- Full one-step agreement, pairing the existing written-bit theorem with
the next-state bridge required by the inter-station parent bond. -/
theorem sourceState_step (q : QState) (b : Bool) :
    step (sourceState q) b = ((qdelta q b).1, sourceState (qdelta q b).2) := by
  exact Prod.ext (Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit q b)
    (sourceState_next q b)

end Tile.Construction.Prefix.StationHandoffTransition



end

-- source: Tile.Construction.Select.PubSound
section

set_option autoImplicit false

namespace Tile.Construction.Select.PubSound

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

/-- **The R5 side step is the `Side4` direction step**, for every side. -/
theorem sideStep_eq_side4 (s : Side) :
    sideStep s = (Tile.Construction.Select.CarriedWordSelection.side4 s).dir.step := by
  fin_cases s <;> funext k <;> fin_cases k <;> rfl

end Tile.Construction.Select.PubSound



end

-- source: Tile.Construction.Seed.Input
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Input

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Tile3 Edge)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming)

open Tile.Construction.Select.Payload (Encodes rowWord)

open Tile.Construction.Select.Select (Framed)

theorem seed_framed (n : ℕ) :
    Framed (codeContent code hcode (false, false) (seedCB n) (seedProbe n)) := by
  have hw := widths_pos n
  refine ⟨by simp [codeContent, seedCB, seedCounters_length], ?_, ?_⟩
  · intro x hx
    simp only [codeContent, seedCB, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  · intro h
    have h' := congrArg List.length h
    simp [codeContent, seedProbe] at h'
    omega

/-- **The seed word encodes its `LIVE` mark** (A7's `Encodes`, width `(widths n).1`). -/
theorem seedWord_encodes (n r : ℕ) (d : Fin 4) (hr : 1 ≤ r ∧ r ≤ code.tiles.length) :
    Encodes code hcode (Tile.Construction.Model.Scale.widths n).1 (seedWord code hcode n r d) r
        d := by
  refine ⟨hr, (false, false), seedCB n, seedProbe n, seed_framed code hcode n, ?_, rfl⟩
  intro x hx
  simp only [seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



end

-- source: Tile.Construction.Seed.CodeBuilderSeedInput
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeedInput

open Tile.Geometry Tile.Simulation

namespace Input

variable {code : CanonicalTargetCode 2}

/-- Validity of the target code bounds the extracted identifier. -/
theorem tileId_lt (input : Input code) (hcode : code.Valid) :
    input.tileId < code.tiles.length := by
  apply hcode.tileId_lt input.entry
  rw [input.seed_eq]
  exact List.mem_cons_self

end Input

end Tile.Construction.Seed.CodeBuilderSeedInput



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- A live untaken final flag requires the TAKE action, even when its
installed bit edge has only one option. -/
theorem final_flag_requires_take (q : SState) (a : Act) (s' : Sym) (q' : SState)
    (hl : q.live = true) (ht : q.taken = none)
    (h : selectStep (fun _ => a) q (.flag .f false false) = some (s',q')) :
    a = .take ∧ s' = .flag .f q.first true ∧ q'.taken = some q.ord := by
  cases a with
  | skip => simp [selectStep,hl,ht,selMark] at h
  | take =>
    simp only [selectStep,hl,ht,selMark,↓reduceIte,Option.map_some,Option.some.injEq,Prod.mk.injEq]
        at h
    obtain ⟨hs,hq⟩ := h
    exact ⟨rfl,hs.symm,congrArg SState.taken hq.symm⟩

theorem EffectPath.output {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    OutputPath D s input out t := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out events t r hr hs hb hk h ih => exact .cons s b bs out t r hr hs hb hk ih

theorem EffectPath.append {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s u t : Nat} {i₁ i₂ o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : EffectPath D edge s i₁ o₁ e₁ u) (h₂ : EffectPath D edge u i₂ o₂ e₂ t) :
    EffectPath D edge s (i₁ ++ i₂) (o₁ ++ o₂) (e₁ ++ e₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out events u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) (events ++ e₂) t r hr hs hb hk (ih h₂)

end Tile.Construction.Select.PrefixEffect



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

theorem activeRun_append (D : Data) :
    ∀ (l₁ l₂ : List Bool) (s : Nat), ActiveRun D s (l₁ ++ l₂) ↔
      ActiveRun D s l₁ ∧ ActiveRun D (D.tableScan s (lift l₁)).1 l₂
  | [], l₂, s => by simp [ActiveRun, Data.tableScan]
  | b :: l₁, l₂, s => by
    simp only [List.cons_append, ActiveRun, lift_cons, Data.tableScan,
      activeRun_append D l₁ l₂, and_assoc]

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Generic

end Tile.Construction.Passes.Out.PrefixEffect



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.PrefixEffect

/-- Split an actual history by input while preserving both output vectors
and the same actual intermediate table state. -/
theorem effectPath_split {D : Data} {edge : Nat → Bool → Bool → Nat → Bool} :
    ∀ (i₁ i₂ : List Bool) (s t : Nat) (out events : List Bool),
      EffectPath D edge s (i₁ ++ i₂) out events t →
      ∃ u o₁ o₂ e₁ e₂, out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
        EffectPath D edge s i₁ o₁ e₁ u ∧ EffectPath D edge u i₂ o₂ e₂ t := by
  intro i₁
  induction i₁ with
  | nil =>
    intro i₂ s t out events h
    exact ⟨s,[],out,[],events,rfl,rfl,.nil s,h⟩
  | cons b bs ih =>
    intro i₂ s t out events h
    cases h with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ := ih i₂ r.t t out events hrest
      exact ⟨u,r.bp :: o₁,o₂,edge s b r.bp r.t :: e₁,e₂,
        congrArg (List.cons r.bp) ho,congrArg (List.cons (edge s b r.bp r.t)) he,
        .cons s b bs o₁ e₁ u r hr hs hb hk h₁,h₂⟩

/-- SELECT changes marks inside a symbol and preserves its physical width.
The counter-pair constructor keeps its actual twelve-bit encoding. -/
theorem step_encoding_length (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
    (encF s').length = (encF s).length := by
  cases s with
  | flag m em tb =>
    by_cases hl : q.live = true
    · simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hl,↓reduceIte] at h
      obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp h
      have hs := congrArg Prod.fst he
      dsimp only at hs
      rw [← hs]
      rfl
    · have hf : q.live = false := Bool.eq_false_iff.mpr hl
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hf,Bool.false_eq_true,
          ↓reduceIte,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      rfl
  | _ =>
    simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,Prod.mk.injEq]
        at h
    obtain ⟨rfl,_⟩ := h
    rfl

/-- This uses the semantic guard, independently of installed source names. -/
theorem expectedEvents_last_true (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) (k : Nat) :
    (expectedEvents g s a k).getLast? = some true ↔ k = 5 ∧ semanticTake g s a = true := by
  by_cases hk : k = 0
  · subst k
    simp [expectedEvents]
  · simp only [expectedEvents,List.getLast?_map,List.getLast?_range,hk,if_false,
      Option.map_some,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩

end Tile.Construction.Take.PrimeRecognition



end

-- source: Tile.Construction.Select.Take
section

set_option autoImplicit false

namespace Tile.Construction.Select.Take

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark TargetTile tileAt bindingSet)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed)

open Tile.Construction.Select.PrefixEffect (semanticTake)

open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix CanonicalTakePrefix)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_cbSyms len_recsFrom recsFrom_split len_segSyms)

theorem guarded_postSyms (c : Content) : Guarded (postSyms c) := by
  unfold postSyms
  refine .skip _ _ trivial ?_
  induction c.probe with
  | nil => exact .skip _ _ trivial (.skip _ _ trivial .nil)
  | cons b l ih => exact .skip _ _ trivial ih

/-- The LIVE segment of a rendered word, with the bit length of everything before its
`SEG` and a guarded remainder. -/
theorem render_live_split (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (p : ℕ) (hp : 1 ≤ p ∧ p ≤ c.n) (s : Fin 4)
    (hlive : mk.live = some (p, s)) :
    ∃ A R, render c mk = A ++ Sym.SEG true :: (flagSyms true mk.em mk.t 0 (c.tab p s) ++ R) ∧
      (bits A).length + 6 =
        126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) ∧
      Guarded R := by
  have hl : ∀ s', (bits (segSyms c mk.live mk.em mk.t p s')).length = 6 + 6 * c.n := fun s' => by
    rw [len_segSyms, hwf p s' hp.1 hp.2]
  have hsplit : recsFrom c mk 1 c.n =
      recsFrom c mk 1 (p - 1) ++ (recSyms c mk p ++ recsFrom c mk (p + 1) (c.n - p)) := by
    have h1 := recsFrom_split c mk (p - 1) 1 (c.n - p + 1)
    rw [show p - 1 + (c.n - p + 1) = c.n by omega, show 1 + (p - 1) = p by omega] at h1
    rw [h1, recsFrom]
  have hseg : segSyms c mk.live mk.em mk.t p s =
      Sym.SEG true :: flagSyms true mk.em mk.t 0 (c.tab p s) := by
    simp [segSyms, hlive]
  have hrest : Guarded (recsFrom c mk (p + 1) (c.n - p) ++ postSyms c) := by
    cases hk : c.n - p with
    | zero => simpa [recsFrom] using guarded_postSyms c
    | succ k => simp only [recsFrom, recSyms, List.cons_append, List.append_assoc]; exact .kill _ _
                    trivial
  have key : ∀ X Y : List Sym,
      segsOf c mk.live mk.em mk.t p = X ++ segSyms c mk.live mk.em mk.t p s ++ Y →
      (bits X).length = s.val * (6 + 6 * c.n) →
      Guarded (Y ++ recsFrom c mk (p + 1) (c.n - p) ++ postSyms c) →
      ∃ A R, render c mk = A ++ Sym.SEG true :: (flagSyms true mk.em mk.t 0 (c.tab p s) ++ R) ∧
        (bits A).length + 6 =
          126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) ∧
        Guarded R := by
    intro X Y hXY hX hY
    refine ⟨preSyms c mk ++ [Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))] ++
        recsFrom c mk 1 (p - 1) ++ [Sym.B (decide (mk.bstar = some p))
            (decide (mk.bdag = some p))] ++
        X, Y ++ recsFrom c mk (p + 1) (c.n - p) ++ postSyms c, ?_, ?_, hY⟩
    · rw [render, hsplit, recSyms, hXY, hseg]
      simp [List.append_assoc]
    · simp only [bits_append, List.length_append, hX,
        len_recsFrom c hwf mk (p - 1) 1 le_rfl (by omega), preSyms,
        len_cbSyms mk.sstar w 0 c.cb hw, hcb]
      simp [bits, encF, enc]
      ring
  fin_cases s
  · refine key [] (segSyms c mk.live mk.em mk.t p 1 ++ segSyms c mk.live mk.em mk.t p 2 ++
      segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc]) (by simp) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0) (segSyms c mk.live mk.em mk.t p 2 ++
      segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc]) (by simp [hl]) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0 ++ segSyms c mk.live mk.em mk.t p 1)
      (segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc])
      (by simp [bits_append, hl]; ring) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0 ++ segSyms c mk.live mk.em mk.t p 1 ++
      segSyms c mk.live mk.em mk.t p 2) [] (by simp [segsOf, List.append_assoc])
      (by simp [bits_append, hl]; ring) ?_
    simpa using hrest

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Select.Take



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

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

/-- Normalize the seed-state projection at an abstract system first, so
specialization never unfolds the concrete native manifest. -/
theorem seedState_raw (system : System 3 String) : system.seedState.val = system.seed := rfl

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Passes.Out.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.Word

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData OutExit WordVersion SourcePiece)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem outTable_fact (side : Fin 4) (odd : Bool) : OutPrefixEffectFact (outTable side odd) := by
  fin_cases side <;> cases odd
  exacts [Tile.Construction.Passes.Out.PrefixEffectBF.fact_0e,
      Tile.Construction.Passes.Out.PrefixEffectBF.fact_0o,
      Tile.Construction.Passes.Out.PrefixEffectBF.fact_1e,
    Tile.Construction.Passes.Out.PrefixEffectBF.fact_1o,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_2e,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_2o,
    Tile.Construction.Passes.Out.PrefixEffectBF.fact_3e,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_3o]

theorem outTable_side (side : Fin 4) (odd : Bool) : (outTable side odd).side = side := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_start (side : Fin 4) (odd : Bool) : (outTable side odd).outStart = 1 := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_key (side : Fin 4) (odd : Bool) : (outTable side odd).keyBterm = 3 := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_machine (side : Fin 4) (odd : Bool) :
    SameMachine (cbpData side odd) (outTable side odd).base.data := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

theorem split_last (W : List Bool) (col : Nat) (h : col + 1 = W.length) :
    W = W.take col ++ [W[col]'(by omega)] := by
  conv_lhs => rw [← List.take_append_drop col W]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-- **Every installed OUT exit is the deterministic table scan** of its whole word, provided
the scan stays active along the word: final row target and written bits. -/
theorem exit_scan {side : Fin 4} {odd : Bool} {w : WordVersion} (exit : OutExit w side odd)
    (hact : ActiveRun (outTable side odd).base.data 1 w.bits) :
    (outTable side odd).base.data.tableScan 1 (lift w.bits) =
      (exit.trace.row.t, exit.trace.writtenPrefix ++ [exit.trace.row.bp]) := by
  set B := outTable side odd
  have M := outTable_machine side odd
  have hps := (outTable_fact side odd).path_scan
  have hrd := (outTable_fact side odd).row_det
  rw [outTable_start] at hps hrd
  have hcol : exit.column.val + 1 = w.bits.length := exit.final
  have hW := split_last w.bits exit.column.val hcol
  have p := M.outputPath exit.trace.path
  have hscan := hps _ _ _ p
  rw [hW, activeRun_append, hscan] at hact
  have hk : 4 ≤ B.base.data.keyOf exit.trace.state := hact.2.1
  have hr : exit.trace.row ∈ B.base.data.rows := M.rows_eq ▸ exit.trace.row_mem
  have hrow := hrd _ _ _ p hk _ hr exit.trace.source_eq
  have hread : exit.trace.row.b = w.bits[exit.column.val]'exit.column.isLt := exit.trace.read_eq
  have hl : lift w.bits = lift (w.bits.take exit.column.val) ++
      lift [w.bits[exit.column.val]'exit.column.isLt] := by
    rw [← lift_append]; exact congrArg lift hW
  have hrow' : B.base.data.pick exit.trace.state (w.bits[exit.column.val]'exit.column.isLt) false =
      (exit.trace.row.bp, exit.trace.row.t) := by
    rw [← hread]; exact hrow.symm
  rw [hl, Data.tableScan_append, hscan]
  simp only [lift_cons, lift_nil, Data.tableScan, hrow']

/-- The deterministic scan of a carried word is active from `H.out`. -/
theorem word_active (side : Fin 4) (odd : Bool) (c : Content) (hc : Framed c) (mk : Marks)
    (hs : mk.sstar = none) :
    ActiveRun (outTable side odd).base.data 1 (true :: bits (render c mk)) := by
  have h := (outTable_fact side odd).word_active c hc mk hs
  rw [outTable_start] at h
  exact h

/-- The deterministic scan of a carried word: `outPass side` and its key. -/
theorem word_table (side : Fin 4) (odd : Bool) (c : Content) (hc : Framed c) (mk : Marks)
    (hs : mk.sstar = none) :
    ((outTable side odd).base.data.tableScan 1 (lift (true :: bits (render c mk)))).2 =
        true :: (outPass side (render c mk)).1.flatMap encF ∧
      (outTable side odd).base.data.keyOK (kidOut 3) (outPass side (render c mk)).2
        ((outTable side odd).base.data.keyOf
          ((outTable side odd).base.data.tableScan 1 (lift (true :: bits (render c mk)))).1) =
        true := by
  obtain ⟨hw, hk⟩ := (outTable side odd).out_table c hc mk hs
  rw [outTable_start, outTable_side, bitsF_eq_lift] at hw
  rw [outTable_start, outTable_side, outTable_key, bitsF_eq_lift] at hk
  rw [← Data.tableScan_fst] at hk
  exact ⟨hw, hk⟩

/-- **W2-halt.** On a binderless LIVE segment no installed OUT exit exists: `outPass`
exposes `HALT`, whose table state is not a live key, while an exit reaches key `3`. -/
theorem outExit_halt {side : Fin 4} {odd : Bool} (w : WordVersion) (c : Content) (mk : Marks)
    (a : ℕ) (hw : w.bits = true :: bits (render c mk)) (hc : Framed c) (hs : mk.sstar = none)
    (hdag : mk.bdag = some a) (h1 : 1 ≤ a) (han : a ≤ c.n)
    (hseg : (c.tab a (outSide side (digVal c.dig))).any (fun x => decide (x ≠ Mark.n)) = false) :
    IsEmpty (OutExit w side odd) := by
  refine ⟨fun exit => ?_⟩
  have hact := word_active side odd c hc mk hs
  rw [← hw] at hact
  have he := exit_scan exit hact
  have hk := (word_table side odd c hc mk hs).2
  rw [← hw, he, out_pass c side mk a h1 han hdag, hseg] at hk
  have hlive : (cbpData side odd).keyOf exit.trace.row.t = 3 := exit.live
  rw [(outTable_machine side odd).keyOf_eq] at hlive
  have hmem : 3 ∈ (outTable side odd).base.data.liveKeys := by
    have := (outTable side odd).live
    rwa [outTable_key] at this
  simp [Data.keyOK, kidOut, hlive, hmem] at hk

end Tile.Construction.Passes.Out.Word



end

-- source: Tile.Construction.Transport.BayWord
section

set_option autoImplicit false

namespace Tile.Construction.Transport.BayWord

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage cursorMarks)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Fan.StructuralWord (fanRun fanInit bayBit chainDigits fan_word)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **The marks of the bay word**: the stage marks after the last ALIGN/PACE phase. -/
theorem stage_fan (lv : ℕ × Fin 4) {j n : ℕ} (hj : j < n) :
    stage lv j n (n + 1) = ⟨none, none, some (j + 1), some lv, none, some j⟩ := by
  unfold stage cursorMarks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stage_fan_sstar (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).sstar = none := by rw [stage_fan lv hj]

theorem stage_fan_bdag (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).bdag = some (j + 1) := by rw [stage_fan lv hj]

end Tile.Construction.Transport.BayWord



end

-- source: Tile.Construction.Transport.WitnessTransport
section

set_option autoImplicit false

namespace Tile.Construction.Transport.WitnessTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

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
  {block : Position 2} {target : TileType 2 (GluePort code.Label)}

/-- **ReprDecode.** A witness in a state is the exact represented value of its block. -/
theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.represented_eq
    {st : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        block = some target := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  exact w.decode

end

end Tile.Construction.Transport.WitnessTransport



end

-- source: Tile.Construction.Prefix.Source
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Source

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Prefix.DecoderWitness

universe u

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

namespace SelectStationRole

end SelectStationRole

namespace SelectReturnRole

end SelectReturnRole

/-- The arbitrary-word structural run agrees with the existing Q6 driver,
using the checked one-step bridge and list induction, without enumerating words. -/
theorem q6Run_sourceState (state : Q6serGen.QState) (word : List Bool) :
    q6Run (Q6serGen.sourceState state) word =
      ((Tile.Construction.Prefix.ReaderWord.qrun state word).1,
          Q6serGen.sourceState (Tile.Construction.Prefix.ReaderWord.qrun state word).2) := by
  induction word generalizing state with
  | nil => rfl
  | cons bit rest ih =>
    simp only [q6Run,Tile.Construction.Prefix.ReaderWord.qrun,
        Tile.Construction.Prefix.StationHandoffTransition.sourceState_step,ih]

namespace ReceiverContext

variable {code : CanonicalTargetCode 2}

end ReceiverContext

namespace AuthSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end AuthSource

namespace SourceTransport

open Tile.Construction.Passes.Out.OutgoingSource

end SourceTransport

end

end Tile.Construction.Prefix.Source



end

-- source: Tile.Construction.Prefix.Encoding
section

set_option autoImplicit false

namespace Tile.Construction.Prefix

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Q6serGen

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

theorem restoreCounter_ne_nil
    {c : List (Bool × Bool)} (h : c ≠ []) : q6RestoreCounter c ≠ [] := by
  cases c with
  | nil => exact (h rfl).elim
  | cons x xs => simp [q6RestoreCounter]

theorem counterFields_length
    (ss : Option Nat) (i : Nat)
    (cs : List (List (Bool × Bool))) :
    (counterFields ss i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [counterFields, ih]

theorem pairsIn_restoreCounter
    (c : List (Bool × Bool)) :
    pairsIn (q6RestoreCounter c) = pairsOut c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
      change
        (bitSym x.1 ++ bitSym x.1) ++ pairsIn (q6RestoreCounter xs) =
          (bitSym x.1 ++ bitSym x.1) ++ pairsOut xs
      rw [ih]

theorem fieldsOut_counterFields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      fieldsOut (counterFields ss i cs) =
        fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
  | _, [] => rfl
  | i, c :: cs => by
      change
        (sepSym false ++ pairsOut c) ++
            fieldsOut (counterFields ss (i + 1) cs) =
          (sepSym false ++ pairsIn (q6RestoreCounter c)) ++
            fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
      rw [pairsIn_restoreCounter c,
        fieldsOut_counterFields ss (i + 1) cs]

theorem bits_cbSyms_fields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      bits (cbSyms ss i cs) = fieldsIn (counterFields ss i cs)
  | _, [] => rfl
  | i, c :: cs => by
      rw [cbSyms, bits_cons, bits_append, Tile.Construction.Seed.Input.bits_cnts,
        bits_cbSyms_fields ss (i + 1) cs]
      simp [counterFields, fieldsIn, Tile.Construction.Select.Select.encF, sepSym]

theorem pfx_cb_restore
    (ss : Option Nat) (i : Nat)
    (cb : List (List (Bool × Bool))) :
    (cbSyms ss i cb).map pfxSym = cbSyms none i (q6RestoreCB cb) := by
  change
    (cbSyms ss i cb).map pfxSym =
      cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  exact pfx_cb ss i cb

theorem qrun_append_eq
    {s s₁ s₂ : QState} {u v u' v' : List Bool}
    (hu : qrun s u = (u', s₁))
    (hv : qrun s₁ v = (v', s₂)) :
    qrun s (u ++ v) = (u' ++ v', s₂) := by
  rw [qrun_append, hu, hv]

theorem counter_input_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]) =
      sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
        fieldsIn (counterFields ss 1 cs) ++ sepSym false := by
  rw [bits_append, bits_cbSyms_fields ss 0 (c₀ :: cs)]
  simp [counterFields, fieldsIn, bits_cons, bits_nil,
    Tile.Construction.Select.Select.encF, sepSym, List.append_assoc]

theorem counter_output_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    sepSym false ++ pairsOut c₀ ++
        fieldsOut (counterFields ss 1 cs) ++ sepSym false =
      bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym) := by
  rw [fieldsOut_counterFields ss 1 cs]
  rw [List.map_append, pfx_cb_restore ss 0 (c₀ :: cs),
    bits_append, Tile.Construction.Seed.Input.bits_cbSyms_none]
  simp [q6RestoreCB, fieldsIn, pairsIn_restoreCounter,
    bits_cons, bits_nil, Tile.Construction.Select.Select.encF, sepSym, pfxSym,
    List.append_assoc]

theorem counter_bits_output
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) (hcs : cs.length = 14) :
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
      (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
       qBody) := by
  have hfields : (counterFields ss 1 cs).length = 14 := by
    calc
      (counterFields ss 1 cs).length = cs.length :=
        counterFields_length ss 1 cs
      _ = 14 := hcs
  calc
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
        qrun qMark
          (sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
            fieldsIn (counterFields ss 1 cs) ++ sepSym false) := by
      rw [counter_input_bits ss c₀ cs]
    _ = (sepSym false ++ pairsOut c₀ ++
          fieldsOut (counterFields ss 1 cs) ++ sepSym false,
         qBody) :=
      counterBlock_restore (decide (ss = some 0)) c₀
        (counterFields ss 1 cs) hfields
    _ = (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
         qBody) := by
      rw [counter_output_bits ss c₀ cs]

theorem header_output : ∀ d₀ d₁ : Bool,
    qrun qInitial (true :: bits [Sym.D d₀, Sym.D d₁]) =
      (true :: bits ([Sym.D d₀, Sym.D d₁].map pfxSym), qMark) := by
  decide +kernel

theorem body_symbol_output
    (x : Sym) (hx : Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (Tile.Construction.Select.Select.encF x) =
      (Tile.Construction.Select.Select.encF (pfxSym x), qBody) := by
  cases x with
  | D b =>
      cases b <;> decide +kernel
  | cnt b a =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | S mark =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | B star dagger =>
      cases star <;> cases dagger <;> decide +kernel
  | SEG live =>
      cases live <;> decide +kernel
  | flag mark em t =>
      cases mark <;> cases em <;> cases t <;> decide +kernel
  | P b =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | E =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx

theorem body_output
    (l : List Sym) (h : ∀ x ∈ l, Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (bits l) = (bits (l.map pfxSym), qBody) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      calc
        qrun qBody (bits (x :: l)) =
            qrun qBody (Tile.Construction.Select.Select.encF x ++ bits l) := by
          rw [bits_cons]
        _ = (Tile.Construction.Select.Select.encF (pfxSym x) ++ bits (l.map pfxSym),
             qBody) := by
          rw [qrun_append,
            body_symbol_output x (h x List.mem_cons_self),
            ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
        _ = (bits ((x :: l).map pfxSym), qBody) := by
          rw [List.map_cons, bits_cons]

theorem bodySyms_ok (c : Content) (mk : Marks) :
    ∀ x ∈ bodySyms c mk, Tile.Construction.Seed.Input.BodyOK x := by
  intro x hx
  simp only [bodySyms, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
      Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc, bodySymbolBits]
  · exact Tile.Construction.Seed.Input.recsFrom_body c mk 1 c.n x hx

theorem body_separator_output :
    qrun qBody (sepSym false) =
      (sepSym false, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_bit_output : ∀ b : Bool,
    qrun QState.q_P_15_0_p (bitSym b) =
      (bitSym b, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_separator_output :
    qrun QState.q_P_15_0_p (sepSym false) =
      (sepSym false, QState.q_E_15_0_p) := by
  decide +kernel

theorem end_output :
    qrun QState.q_E_15_0_p endSym =
      (endSym, QState.q_DONE_15_0_p) := by
  decide +kernel

theorem probeBits_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeBits ds) =
      (probeBits ds, QState.q_P_15_0_p) := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change qrun QState.q_P_15_0_p (bitSym b ++ probeBits ds) =
        (bitSym b ++ probeBits ds, QState.q_P_15_0_p)
      rw [qrun_append, probe_bit_output b, ih]

theorem probeTail_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeTail ds) =
      (probeTail ds, QState.q_DONE_15_0_p) := by
  unfold probeTail
  rw [qrun_append, qrun_append, probeBits_output,
    probe_separator_output, end_output]

theorem bits_probe (ds : List Bool) :
    bits (ds.map Sym.P) = probeBits ds := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      rw [List.map_cons, bits_cons, ih]
      simp [probeBits, Tile.Construction.Select.Select.encF, bitSym]

theorem post_bits (c : Content) :
    bits (postSyms c) = sepSym false ++ probeTail c.probe := by
  simp [postSyms, bits_cons, bits_append, bits_probe,
    Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
    probeTail, sepSym, endSym, List.append_assoc]

theorem post_map (c : Content) :
    (postSyms c).map pfxSym = postSyms c := by
  simp [postSyms, pfxSym]

theorem post_output (c : Content) :
    qrun qBody (bits (postSyms c)) =
      (bits ((postSyms c).map pfxSym), QState.q_DONE_15_0_p) := by
  calc
    qrun qBody (bits (postSyms c)) =
        qrun qBody (sepSym false ++ probeTail c.probe) := by
      rw [post_bits c]
    _ = (sepSym false ++ probeTail c.probe,
         QState.q_DONE_15_0_p) := by
      rw [qrun_append, body_separator_output, probeTail_output]
    _ = (bits ((postSyms c).map pfxSym),
         QState.q_DONE_15_0_p) := by
      rw [post_map c, post_bits c]

theorem render_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    true :: bits (render c mk) =
      (((true :: bits [Sym.D c.dig.1, Sym.D c.dig.2]) ++
          bits (cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false])) ++
        bits (bodySyms c mk)) ++
      bits (postSyms c) := by
  simp [render, preSyms, bodySyms, hcb, bits_append,
    bits_cons, bits_nil, List.append_assoc]

theorem pfx_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    (((true :: bits ([Sym.D c.dig.1, Sym.D c.dig.2].map pfxSym)) ++
          bits ((cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym)) ++
        bits ((bodySyms c mk).map pfxSym)) ++
      bits ((postSyms c).map pfxSym) =
        true :: bits (render c.restore (pfxMarks mk)) := by
  rw [← pfx_pass c mk]
  simp [pfxPass, render, preSyms, bodySyms, hcb,
    List.map_append, bits_append, bits_cons, bits_nil,
    List.append_assoc]

theorem qrun_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    qrun qInitial (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       QState.q_DONE_15_0_p) := by
  cases hcb : c.cb with
  | nil =>
      simp [hcb] at h15
  | cons c₀ cs =>
      have hcs : cs.length = 14 := by
        rw [hcb] at h15
        simp only [List.length_cons] at h15
        omega
      have hhc :=
        qrun_append_eq
          (header_output c.dig.1 c.dig.2)
          (counter_bits_output mk.sstar c₀ cs hcs)
      have hhcb :=
        qrun_append_eq hhc
          (body_output (bodySyms c mk) (bodySyms_ok c mk))
      have hfull := qrun_append_eq hhcb (post_output c)
      rw [render_bits_split c mk c₀ cs hcb]
      rw [hfull]
      exact congrArg
        (fun w : List Bool => (w, QState.q_DONE_15_0_p))
        (pfx_bits_split c mk c₀ cs hcb)

theorem q6Run_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       Tile.Construction.Prefix.State.State.done) := by
  calc
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      Tile.Construction.Prefix.Source.q6Run
        (Q6serGen.sourceState Q6serGen.qInitial)
        (true :: bits (render c mk)) := by
      rfl
    _ = ((Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
          (true :: bits (render c mk))).1,
         Q6serGen.sourceState
          (Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
            (true :: bits (render c mk))).2) :=
      Tile.Construction.Prefix.Source.q6Run_sourceState Q6serGen.qInitial _
    _ = (true :: bits (render c.restore (pfxMarks mk)),
         Tile.Construction.Prefix.State.State.done) := by
      rw [qrun_render_pfx c mk h15]
      rfl

theorem codeContent_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) :
    (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe).restore =
      Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig (q6RestoreCB cb)
          probe := by
  rfl

theorem pfxMarks_selInMarks (p : Nat) (seg : Fin 4) :
    pfxMarks (selInMarks (p, seg)) = selInMarks (p, seg) := by
  rfl

theorem q6Run_rowWord
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : Nat) (seg : Fin 4)
    (h15 : cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p seg) =
      (Tile.Construction.Select.Payload.rowWord code hcode dig (q6RestoreCB cb)
         probe p seg,
       Tile.Construction.Prefix.State.State.done) := by
  simpa [Tile.Construction.Select.Payload.rowWord, codeContent_restore,
    pfxMarks_selInMarks] using
    q6Run_render_pfx
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
      (selInMarks (p, seg)) h15

theorem framed_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool)
    (h : Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)) :
    Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (q6RestoreCB cb) probe) := by
  change cb.length = 15 ∧ (∀ x ∈ cb, x ≠ []) ∧ probe ≠ [] at h
  change (q6RestoreCB cb).length = 15 ∧
    (∀ x ∈ q6RestoreCB cb, x ≠ []) ∧ probe ≠ []
  rcases h with ⟨hlen, hnonempty, hprobe⟩
  refine ⟨?_, ?_, hprobe⟩
  · simpa [q6RestoreCB] using hlen
  · intro x hx
    change x ∈ cb.map q6RestoreCounter at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact restoreCounter_ne_nil (hnonempty y hy)

theorem width_restore
    (W : Nat) (cb : List (List (Bool × Bool)))
    (h : ∀ x ∈ cb, x.length = W) :
    ∀ x ∈ q6RestoreCB cb, x.length = W := by
  intro x hx
  change x ∈ cb.map q6RestoreCounter at hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  calc
    (q6RestoreCounter y).length = y.length := by
      simp [q6RestoreCounter]
    _ = W := h y hy

/-- Q6 restores every working counter digit, clears the non-LIVE marks, and
therefore preserves the SELECT encoding represented by its restored counter
witness. -/
theorem q6Run_head_encodes
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (W : Nat) (v : List Bool) (p : Nat) (seg : Fin 4)
    (h : Tile.Construction.Select.Payload.Encodes code hcode W v p seg) :
    Tile.Construction.Select.Payload.Encodes code hcode W
      (Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head v).1 p
          seg := by
  rcases h with
    ⟨hp, dig, cb, probe, hframed, hwidth, rfl⟩
  have h15 : cb.length = 15 := hframed.1
  refine ⟨hp, dig, q6RestoreCB cb, probe, ?_, ?_, ?_⟩
  · exact framed_restore code hcode dig cb probe hframed
  · exact width_restore W cb hwidth
  · simpa using
      congrArg Prod.fst
        (q6Run_rowWord code hcode dig cb probe p seg h15)

end Tile.Construction.Prefix



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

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
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Seed.Receiver
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Receiver

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput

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

/-- The sender of an edge is one `segDir` step from its destination. -/
theorem parent_of_destination (e : R5Service.Edge) :
    Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir e.2).step
      (Tile.Construction.Model.ServiceInstallLayout.destination e) = e.1 := by
  obtain ⟨b, s⟩ := e
  simp only [Tile.Construction.Model.ServiceInstallLayout.destination,
      Tile.Construction.Select.CarriedWordSelection.segDir_eq,
    Direction.step_opposite, Tile.Construction.Select.PubSound.sideStep_eq_side4,
        Position.translate]
  change -(Tile.Construction.Select.CarriedWordSelection.side4 s).dir.step +
      ((Tile.Construction.Select.CarriedWordSelection.side4 s).dir.step + b) = b
  abel

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

include hcode hseed

/-- The seed tile identifier is in range. -/
theorem seed_tileId_lt : (nativeSeedInput code hseed).tileId < code.tiles.length :=
  (nativeSeedInput code hseed).tileId_lt hcode

/-- **The anchored seed word encodes the seed record's SELECT row.** -/
theorem seed_word_encodes (branch : Fin 4) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      (seedQ6Word code hcode hseed branch).bits
      ((nativeSeedInput code hseed).tileId + 1) (Tile.Construction.Seed.MacroSeedLane.sideIdx
          branch) :=
  Tile.Construction.Seed.Input.seedWord_encodes code hcode code.tiles.length _ _
    ⟨by omega, by have := seed_tileId_lt code hcode hseed; omega⟩

/-- The record of the seed tile identifier is the decoded seed tile. -/
theorem seed_recTile (h : 1 ≤ (nativeSeedInput code hseed).tileId + 1 ∧
      (nativeSeedInput code hseed).tileId + 1 ≤ code.tiles.length) :
    Tile.Construction.Select.CarriedWordSelection.recTile code
        ((nativeSeedInput code hseed).tileId + 1) h =
      code.tileOfId (nativeSeedInput code hseed).tileId := by
  have hlt := seed_tileId_lt code hcode hseed
  unfold Tile.Construction.Select.CarriedWordSelection.recTile
      Tile.Construction.Encoding.SideEncoder.tileAt
    CanonicalTargetCode.tileOfId
  simp only [Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ hlt]

/-- The decoded target seed shows the seed tile at the seed origin. -/
theorem target_seed_origin :
    (code.system hcode).seed (nativeSeedInput code hseed).origin =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  rw [CanonicalTargetCode.system_seed]
  unfold CanonicalTargetCode.decodeSeed
  rw [(nativeSeedInput code hseed).seed_eq]
  simp [Tile.Construction.Seed.CodeBuilderSeedInput.Input.origin,
      Tile.Construction.Seed.CodeBuilderSeedInput.Input.tileId]

/-- **The seed source is represented in every producible state**, one
`segDir (sideIdx branch)` step from the branch's receiving block. -/
theorem seed_source_represented (branch : Fin 4) (before : (simulator code hcode hseed).State)
    (hbefore : (simulator code hcode hseed).Producible before) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1
        (Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir
            (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)).step
          (seedQ6Receiver code hseed branch)) =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  have hpos := parent_of_destination
    ((nativeSeedInput code hseed).origin, Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
  change Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)).step
      (seedQ6Receiver code hseed branch) = (nativeSeedInput code hseed).origin at hpos
  rw [hpos]
  have hsub := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore
  have hmono := Representation.represented_mono (representation code hcode hseed)
    Tile.Construction.Encoding.GridLayout.slice hsub
  apply hmono
  have hseedrep := Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed).seed = (code.system hcode).seed at hseedrep
  rw [Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw, hseedrep]
  exact target_seed_origin code hcode hseed

end

end Tile.Construction.Seed.Receiver



end

-- source: Tile.Construction.Take.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Take.Sites

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed)

open Tile.Construction.Select.PrefixEffect (semanticTake)

open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix CanonicalTakePrefix)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_flagSyms)

open Tile.Construction.Prefix.Source

theorem flagSyms_append (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms₁ ms₂ : List Mark),
      flagSyms L em t i (ms₁ ++ ms₂) = flagSyms L em t i ms₁ ++ flagSyms L em t (i + ms₁.length) ms₂
  | _, [], _ => by simp [flagSyms]
  | i, m :: ms₁, ms₂ => by
      simp only [List.cons_append, flagSyms, List.length_cons]
      rw [flagSyms_append L em t (i + 1) ms₁ ms₂,
        show i + 1 + ms₁.length = i + (ms₁.length + 1) by omega]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Take.Sites



end

-- source: Tile.Construction.Select.PrefixStations
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixStations

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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

/-- An even read-zero row has a slot 8. -/
theorem slot_eight_lt (side : Fin 4) (odd b bp : Bool) (hodd : odd = false) (hb : b = false) :
    8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).length := by
  subst hodd; subst hb
  exact (List.getElem?_eq_some_iff.mp (Tile.Construction.Native.SelectClassifier.even_commit_getElem
      side bp)).1

end

end Tile.Construction.Select.PrefixStations



end

-- source: Tile.Construction.Select.TakeRealized
section

set_option autoImplicit false

namespace Tile.Construction.Select.TakeRealized

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark bindingSet tileAt)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

theorem phRun_prefix : ∀ (p : Ph) (u v : List Sym), PhRun p (u ++ v) → PhRun p u
  | _, [], _, _ => trivial
  | p, s :: u, v, h => ⟨h.1, phRun_prefix _ u v h.2⟩

theorem FRun.append {q₁ q₂ q₃ : SState} {l₁ l₂ : List Sym} {o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : FRun q₁ l₁ o₁ e₁ q₂) (h₂ : FRun q₂ l₂ o₂ e₂ q₃) :
    FRun q₁ (l₁ ++ l₂) (o₁ ++ o₂) (e₁ ++ e₂) q₃ := by
  induction h₁ with
  | nil => exact h₂
  | cons q s rest a s' q₁ out events q₂ step tail ih =>
    simp only [List.cons_append, List.append_assoc]
    exact .cons q s (rest ++ l₂) a s' q₁ (out ++ o₂) (events ++ e₂) q₃ step (ih h₂)

/-- One actual step is also a step of the signature representative. -/
theorem canon_step_of {q : SState} {s : Sym} {a : Act} {s' : Sym} {q₁ : SState}
    (h : selectStep (fun _ => a) q s = some (s', q₁)) :
    ∃ r, selectStep (fun _ => a) (canon (sig q)) s = some (s', r) ∧ sig r = sig q₁ := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z, r⟩, hr, he⟩ := Option.map_eq_some_iff.mp hh.symm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hsig⟩ := he
  exact ⟨r, hr, hsig⟩

/-- **Forward realization of a semantic run** by the installed option table. -/
theorem effect_of_frun (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ {q : SState} {l : List Sym} {out events : List Bool} {q' : SState},
      FRun q l out events q' →
      ∀ (p : Ph) (c : Nat), (∀ x ∈ l, x ∈ selAlphabetF) → PhRun p l →
        lookupCode ct (p, sig q) = some c →
        ∃ t, EffectPath D namedTakeB c (l.flatMap encF) out events t ∧
          lookupCode ct (l.foldl phStep p, sig q') = some t := by
  intro q l out events q' h
  induction h with
  | nil q =>
    intro p c _ _ hc
    exact ⟨c, .nil c, hc⟩
  | cons q s rest a s' q₁ out events q₂ step tail ih =>
    intro p c halpha hph hc
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    obtain ⟨r, hr, hsig⟩ := canon_step_of step
    obtain ⟨u, hpath, hcode⟩ := hFact.forward ((p, sig q), c) (mem_of_lookupCode hc) s hs hph.1
      (encF s).length le_rfl a s' r hr
    have hlen := Tile.Construction.Take.PrimeRecognition.step_encoding_length q s s' a q₁ step
    have hout : (encF s').take (encF s).length = encF s' := by rw [← hlen, List.take_length]
    rw [List.take_length, hout] at hpath
    have hnext : lookupCode ct (phStep p s, sig q₁) = some u := by
      rw [← hsig]; exact hcode rfl
    obtain ⟨t, hpath₂, hcode₂⟩ := ih (phStep p s) u
      (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hnext
    refine ⟨t, ?_, ?_⟩
    · rw [List.flatMap_cons]
      exact hpath.append hpath₂
    · simpa only [List.foldl_cons] using hcode₂

/-- **Forward realization of a TAKE cut** at the fifth bit of a symbol. -/
theorem effect_of_cut (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) {q : SState} {s : Sym} {a : Act} {s' : Sym}
    {q₁ : SState} (step : selectStep (fun _ => a) q s = some (s', q₁)) (p : Ph) (c : Nat)
    (hs : s ∈ selAlphabetF) (hph : phStep p s ≠ phBad) (h5 : 5 ≤ (encF s).length)
    (hc : lookupCode ct (p, sig q) = some c) :
    ∃ t, EffectPath D namedTakeB c ((encF s).take 5) ((encF s').take 5)
      (expectedEvents (sig q) s a 5) t := by
  obtain ⟨r, hr, -⟩ := canon_step_of step
  obtain ⟨u, hpath, -⟩ := hFact.forward ((p, sig q), c) (mem_of_lookupCode hc) s hs hph
    5 h5 a s' r hr
  exact ⟨u, hpath⟩

/-- Before the LIVE segment SELECT is not live: every symbol passes unchanged under SKIP,
and the taken register is kept. -/
theorem frun_dead : ∀ (A : List Sym), (∀ x ∈ A, x ≠ Sym.SEG true) →
    ∀ q : SState, q.live = false →
      ∃ out events q', FRun q A out events q' ∧ q'.live = false ∧ q'.taken = q.taken
  | [], _, q, hq => ⟨[], [], q, .nil q, hq, rfl⟩
  | x :: A, hA, q, hq => by
    have hx : x ≠ Sym.SEG true := hA x List.mem_cons_self
    have hA' : ∀ y ∈ A, y ≠ Sym.SEG true := fun y hy => hA y (List.mem_cons_of_mem x hy)
    have key : ∃ x' q₁, selectStep (fun _ => Act.skip) q x = some (x', q₁) ∧
        q₁.live = false ∧ q₁.taken = q.taken := by
      cases x with
      | B star dag => exact ⟨_, _, rfl, rfl, rfl⟩
      | SEG l =>
        cases l with
        | false => exact ⟨_, _, rfl, rfl, rfl⟩
        | true => exact absurd rfl hx
      | flag m e t => exact ⟨Sym.flag m e t, q, by simp [selectStep, hq], hq, rfl⟩
      | D b => exact ⟨_, _, rfl, hq, rfl⟩
      | cnt b a => exact ⟨_, _, rfl, hq, rfl⟩
      | S b => exact ⟨_, _, rfl, hq, rfl⟩
      | P b => exact ⟨_, _, rfl, hq, rfl⟩
      | E => exact ⟨_, _, rfl, hq, rfl⟩
    obtain ⟨x', q₁, hstep, hl, ht⟩ := key
    obtain ⟨out, events, q', hrun, hl', ht'⟩ := frun_dead A hA' q₁ hl
    exact ⟨_, _, q', .cons q x A Act.skip x' q₁ out events q' hstep hrun, hl', ht'.trans ht⟩

/-- Inside the LIVE segment, before any TAKE, the flags of the non-forced marks are
skipped. -/
theorem frun_skip_flags : ∀ (ms : List Mark) (i : Nat), (∀ m ∈ ms, m ≠ Mark.f) →
    ∀ q : SState, q.live = true → q.taken = none → q.ord = i →
      ∃ out events q', FRun q (flagSyms true none none i ms) out events q' ∧
        q'.live = true ∧ q'.taken = none ∧ q'.ord = i + ms.length
  | [], i, _, q, hl, ht, ho => ⟨[], [], q, .nil q, hl, ht, by simpa using ho⟩
  | m :: ms, i, hms, q, hl, ht, ho => by
    have hm : m ≠ Mark.f := hms m List.mem_cons_self
    have hms' : ∀ m' ∈ ms, m' ≠ Mark.f := fun m' h => hms m' (List.mem_cons_of_mem m h)
    have hstep : selectStep (fun _ => Act.skip) q (Sym.flag m (true && decide (none = some i))
        (true && decide (none = some i))) =
        some (Sym.flag m q.first false, ⟨q.b0, q.live, false, q.ord + 1, none⟩) := by
      cases m with
      | y => simp [selectStep, hl, ht, selMark]
      | f => exact absurd rfl hm
      | n => simp [selectStep, hl, ht, selMark]
    obtain ⟨out, events, q', hrun, hl', ht', ho'⟩ := frun_skip_flags ms (i + 1) hms'
      ⟨q.b0, q.live, false, q.ord + 1, none⟩ hl rfl (by simp [ho])
    refine ⟨_, _, q', .cons q _ _ Act.skip _ _ out events q' hstep hrun, hl', ht', ?_⟩
    rw [ho']; simp only [List.length_cons]; omega

/-- A live untaken binder flag is taken. -/
theorem take_step (q : SState) (m : Mark) (hm : m = Mark.y ∨ m = Mark.f) (hl : q.live = true)
    (ht : q.taken = none) :
    selectStep (fun _ => Act.take) q (Sym.flag m false false) =
        some (Sym.flag m q.first true, ⟨q.b0, q.live, false, q.ord + 1, some q.ord⟩) ∧
      semanticTake (sig q) (Sym.flag m false false) Act.take = true := by
  rcases hm with rfl | rfl <;>
    simp [selectStep, hl, ht, selMark, semanticTake, sig, isTake]

theorem phRun_last : ∀ (p : Ph) (u : List Sym) (x : Sym), PhRun p (u ++ [x]) →
    phStep (u.foldl phStep p) x ≠ phBad
  | p, [], x, h => h.1
  | p, y :: u, x, h => phRun_last (phStep p y) u x h.2

/-- A list ending in a symbol other than `E`, inside a word followed by `E`, is a prefix of
the word itself. -/
theorem prefix_of_ne_E {l rowW rest : List Sym} {x : Sym} (hx : x ≠ Sym.E)
    (h : rowW ++ [Sym.E] = (l ++ [x]) ++ rest) : l ++ [x] <+: rowW := by
  rcases List.eq_nil_or_concat rest with hr | ⟨r₀, z, hr⟩
  · subst hr
    rw [List.append_nil] at h
    have := (List.append_inj' h rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact absurd this.symm hx
  · subst hr
    rw [List.concat_eq_append, ← List.append_assoc] at h
    have := (List.append_inj' h rfl).1
    exact ⟨r₀, this.symm⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem cbpFrame_sideIdx (d : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex (Tile.Construction.Seed.MacroSeedLane.sideIdx
        d) = d := by
  fin_cases d <;> rfl

end

end Tile.Construction.Select.TakeRealized



end

-- source: Tile.Construction.Select.TakeRealizedForced
section

set_option autoImplicit false

namespace Tile.Construction.Select.TakeRealizedForced

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark bindingSet tileAt)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.TakeRealized

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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

/-- Every installed fifth-bit option after the same final-flag prefix is TAKE. -/
theorem forced_f_fifth_all_options (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start)
    (x : (Ph × (Bool × Bool × Bool × Bool)) × Nat) (hx : x ∈ ct)
    (hphase : phStep x.1.1 (Sym.flag Mark.f false false) ≠ phBad)
    (hlive : x.1.2.2.1 = true) (hno : x.1.2.2.2.2 = false)
    {u : Nat} {o4 e4 : List Bool}
    (h4 : EffectPath D namedTakeB x.2
      ((encF (Sym.flag Mark.f false false)).take 4) o4 e4 u)
    (hu : 4 ≤ D.keyOf u) :
    ∀ r ∈ D.rows, r.s = u → r.b = false → namedTakeB r.s r.b r.bp r.t = true := by
  intro r hr hs hb
  have hOne : EffectPath D namedTakeB u [false] [r.bp]
      [namedTakeB u false r.bp r.t] r.t :=
    .cons u false [] [] [] r.t r hr hs hb hu (.nil r.t)
  have hFive : EffectPath D namedTakeB x.2
      ((encF (Sym.flag Mark.f false false)).take 5)
      (o4 ++ [r.bp]) (e4 ++ [namedTakeB u false r.bp r.t]) r.t := by
    simpa [encF, enc] using h4.append hOne
  have hfAlphabet : Sym.flag Mark.f false false ∈ selAlphabetF := by decide
  obtain ⟨a,s',q',hstep,-,hevents,-⟩ := hFact.reverse x hx
    (Sym.flag Mark.f false false) hfAlphabet hphase 5 (by decide) r.t
      (o4 ++ [r.bp]) (e4 ++ [namedTakeB u false r.bp r.t]) hFive
  have hact : a = Act.take :=
    (final_flag_requires_take (canon x.1.2) a s' q'
      (by simpa [canon] using hlive) (by simp [canon,hno]) hstep).1
  have hsemantic : semanticTake x.1.2 (Sym.flag Mark.f false false) a = true := by
    simp [semanticTake,isTake,hact,hlive,hno]
  have hlast : (expectedEvents x.1.2 (Sym.flag Mark.f false false) a 5).getLast? = some true :=
    (Tile.Construction.Take.PrimeRecognition.expectedEvents_last_true x.1.2
      (Sym.flag Mark.f false false) a 5).2 ⟨rfl,hsemantic⟩
  rw [← hevents] at hlast
  have hnamed : namedTakeB u false r.bp r.t = true := by
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] using
        hlast
  simpa only [hs,hb] using hnamed

/-- The retained final-flag prefix constructs a TAKE and forces every option there. -/
theorem takeRoleF_of_hbind (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s)
    (j : Fin code.tiles.length)
    (hbind : tileAt code j ∈
        bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
      (Tile.Construction.Select.CarriedWordSelection.segDir s))
    (hf : Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) j = Mark.f) :
    ∃ take : SelectStationRole, Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed context
        take ∧
      take.IsTake ∧ take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
        (Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length p s j.val) ∧
      ∀ r ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).rows,
        r.s = take.trace.state → r.b = false → namedTakeB r.s r.b r.bp r.t = true := by
  classical
  have hEnc' : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.selectWord.bits p s :=
    Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  obtain ⟨hp, dig, cb, probe, hfr, hw, hv⟩ := hEnc'
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with
      hcc
  set mk := Tile.Construction.Passes.Out.CarriedWord.selInMarks (p, s) with hmk
  have hwf := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe
  have hccn : cc.n = code.tiles.length := rfl
  obtain ⟨A, R, hAR, hA, -⟩ :=
    Tile.Construction.Select.Take.render_live_split cc hwf _ hfr.1 hw mk p (by rw [hccn]; exact hp)
        s rfl
  -- the marks of the LIVE segment
  set ms := cc.tab p s with hms
  have hmsEq : ms = List.ofFn (Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s)) :=
    Tile.Construction.Select.CarriedWordSelection.codeTab_eq code hcode p hp s
  have hmslen : ms.length = code.tiles.length := by rw [hmsEq, List.length_ofFn]
  have hjlt : j.val < ms.length := by rw [hmslen]; exact j.isLt
  have hbinds := ((Tile.Construction.Encoding.SideEncoder.mem_bindingSet code hcode _ _ _).mp
      hbind).2
  have hget : ∀ (i : Nat) (hi : i < ms.length), ms[i] =
      Tile.Construction.Encoding.SideEncoder.markAt
      code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s)
      ⟨i, by rw [← hmslen]; exact hi⟩ := by
    intro i hi
    simp only [hmsEq, List.getElem_ofFn]
  have hmjF : ms[j.val] = Mark.f := by
    rw [hget j.val hjlt]
    simpa using hf
  have hmj : ms[j.val] = Mark.y ∨ ms[j.val] = Mark.f := by
    rw [hget]
    have hne : Tile.Construction.Encoding.SideEncoder.markAt code hcode
        (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
            (Tile.Construction.Select.CarriedWordSelection.segDir s) j ≠ Mark.n :=
      fun h => ((Tile.Construction.Encoding.SideEncoder.markAt_eq_n_iff code hcode _ _ j).mp h)
          hbinds
    revert hne
    cases Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) j <;> simp
  have hnotf : ∀ m ∈ ms.take j.val, m ≠ Mark.f := by
    intro m hm hmf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [List.length_take] at hi
    have hi' : i < j.val := lt_of_lt_of_le hi (min_le_left _ _)
    rw [List.getElem_take, hget i (by omega)] at hmf
    have := Tile.Construction.Encoding.SideEncoder.f_is_last code hcode _ _ _ hmf j hbinds
    exact absurd (show j.val ≤ i from this) (by omega)
  have hsplit : ms = ms.take j.val ++ (ms[j.val] :: ms.drop (j.val + 1)) := by
    rw [← List.drop_eq_getElem_cons hjlt, List.take_append_drop]
  have hflags : Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0 ms =
      Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0 (ms.take j.val) ++
        (Sym.flag ms[j.val] false false ::
          Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none (j.val + 1)
              (ms.drop (j.val + 1))) := by
    conv_lhs => rw [hsplit]
    rw [Tile.Construction.Take.Sites.flagSyms_append, List.length_take,
        Nat.min_eq_left (le_of_lt hjlt),
      zero_add]
    simp [Tile.Construction.Passes.Out.CarriedWord.flagSyms]
  set fj := Sym.flag ms[j.val] false false with hfj
  have hfjF : fj = Sym.flag Mark.f false false := by
    simp only [hfj,hmjF]
  set pre := A ++ Sym.SEG true :: Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0
      (ms.take j.val)
    with hpre
  set rest' := Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none (j.val + 1)
      (ms.drop (j.val + 1)) ++ R
    with hrest'
  have hrender : Tile.Construction.Passes.Out.CarriedWord.render cc mk = (pre ++ [fj]) ++
      rest' := by
    rw [hAR]
    have hem : mk.em = none := rfl
    have ht : mk.t = none := rfl
    rw [hem, ht, hflags]
    simp [hpre, hrest', List.append_assoc]
  -- phases and alphabet of the prefix through flag `j`
  obtain ⟨hph, -⟩ := render_phRun cc hfr mk rfl
  have hfjE : fj ≠ Sym.E := by simp [hfj]
  have hpfx : pre ++ [fj] <+: rowF cc mk :=
    prefix_of_ne_E hfjE (by rw [← render_eq_rowF]; exact hrender)
  obtain ⟨tl, htl⟩ := hpfx
  have hph' : PhRun ph0 (pre ++ [fj]) := phRun_prefix _ _ tl (by rw [htl]; exact hph)
  have hphPre : PhRun ph0 pre := phRun_prefix _ _ _ hph'
  have hphJ := phRun_last ph0 pre fj hph'
  have halpha : ∀ x ∈ pre ++ [fj], x ∈ selAlphabetF := fun x hx =>
    rowF_sel cc (p, s) x (by rw [← htl]; exact List.mem_append_left _ hx)
  -- the semantic run
  have hcount := Tile.Construction.Passes.Out.CarriedWord.render_count_live cc mk p s rfl hp.1 hp.2
  rw [hAR] at hcount
  simp only
      [List.count_append, List.count_cons,
      Tile.Construction.Passes.Out.CarriedWord.count_live_flagSyms,
    beq_self_eq_true, if_true] at hcount
  have hA0 : ∀ x ∈ A, x ≠ Sym.SEG true := fun x hx hxe =>
    by subst hxe; have := List.count_pos_iff.mpr hx; omega
  obtain ⟨oA, eA, qA, runA, -, htA⟩ := frun_dead A hA0 Data.q0 rfl
  have htA' : qA.taken = none := htA
  have hseg : selectStep (fun _ => Act.skip) qA (Sym.SEG true) =
      some (Sym.SEG true, ⟨qA.b0, true, true, 0, qA.taken⟩) := rfl
  obtain ⟨oF, eF, qF, runF, hlF, htF, -⟩ := frun_skip_flags (ms.take j.val) 0 hnotf
    ⟨qA.b0, true, true, 0, qA.taken⟩ rfl htA' rfl
  have runPre := runA.append (.cons qA _ _ Act.skip _ _ oF eF qF hseg runF)
  obtain ⟨hstepT, hsem⟩ := take_step qF ms[j.val] hmj hlF htF
  -- the installed option path
  have hFact := Tile.Construction.Take.PrimeRecognition.prefixEffectFact_even
    (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
  obtain ⟨t0, hH, hc0⟩ := hFact.header_forward
  obtain ⟨t1, hP, hc1⟩ := effect_of_frun _ _ _ hFact runPre ph0 t0
    (fun x hx => halpha x (List.mem_append_left _ hx)) hphPre hc0
  obtain ⟨t2, hT⟩ := effect_of_cut _ _ _ hFact hstepT _ t1
    (halpha fj (List.mem_append_right _ (List.mem_singleton_self _))) hphJ
    (by simp [hfj, encF, enc]) hc1
  -- Split this exact symbol path after its first four bits.
  have hF45 : (encF fj).take 5 = (encF fj).take 4 ++ [false] := by
    rw [hfjF]
    rfl
  rw [hF45] at hT
  obtain ⟨u,o4,o5,e4,e5,ho4,he4,h4,h5⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split ((encF fj).take 4) [false] t1 t2 _ _ hT
  cases h5 with
  | cons _ _ _ out' events' _ r hr hs hb hk hnil =>
  cases hnil
  set I₀ : List Bool := [true] ++ (pre.flatMap encF ++ (encF fj).take 4) with hI₀
  obtain ⟨o₁,e₁,P₁⟩ : ∃ o₁ e₁, EffectPath
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData
          (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false)
      namedTakeB 3 I₀ o₁ e₁ u := by
    have hAll4 := hH.append (hP.append h4)
    change EffectPath _ namedTakeB 3 I₀ _ _ u at hAll4
    exact ⟨_,_,hAll4⟩
  have h4f : EffectPath
      (Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          (2 + context.side)))
      namedTakeB t1 ((encF (Sym.flag Mark.f false false)).take 4) o4 e4 u := by
    rw [← hfjF]
    exact h4
  have hphaseF : phStep (pre.foldl phStep ph0) (Sym.flag Mark.f false false) ≠ phBad := by
    rw [← hfjF]
    exact hphJ
  have hX : ((pre.foldl phStep ph0,sig qF),t1) ∈
      Tile.Construction.Take.PrimeRecognition.evenCode (Tile.Construction.Seed.MacroSeedLane.sideIdx
          (2 + context.side)) :=
    mem_of_lookupCode hc1
  have hallOpts : ∀ r' ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false).rows,
      r'.s = u → r'.b = false → namedTakeB r'.s r'.b r'.bp r'.t = true := by
    exact forced_f_fifth_all_options
      (Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          (2 + context.side)))
      (Tile.Construction.Take.PrimeRecognition.evenCode
          (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))) 3
      hFact _ hX hphaseF (by simpa only [sig] using hlF)
      (by simp only [sig,htF,Option.isSome_none]) h4f hk
  have hev : namedTakeB u false r.bp r.t = true := by
    simpa only [hs,hb] using hallOpts r hr hs hb
  -- the word read by the receiver's SELECT
  have hword : context.selectWord.bits =
      I₀ ++ (false :: (false :: rest'.flatMap encF)) := by
    rw [hv]
    unfold Tile.Construction.Select.Payload.rowWord
    rw [hrender]
    simp [hI₀, hfj, encF, enc, Tile.Construction.Select.SiteIndex.bits, List.flatMap_append]
  have hcollt : I₀.length < context.selectWord.bits.length := by
    have hl := congrArg List.length hword
    simp only [List.length_append, List.length_cons] at hl
    omega
  have htake : context.selectWord.bits.take I₀.length = I₀ := by
    rw [hword, List.take_left' rfl]
  have hgetcol : context.selectWord.bits[I₀.length]'hcollt = false := by
    simp only [hword, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  let colF : Fin context.selectWord.bits.length := ⟨I₀.length, hcollt⟩
  have hpath : Tile.Construction.Select.PrefixEffect.OutputPath
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData
          (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false) 3
      (context.selectWord.bits.take colF.val) o₁ u := by
    change Tile.Construction.Select.PrefixEffect.OutputPath _ 3
        (context.selectWord.bits.take I₀.length) o₁ u
    rw [htake]; exact P₁.output
  have hread : r.b = context.selectWord.bits[colF.val]'colF.isLt := hb.trans hgetcol.symm
  let tr : SelectColumn (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false
      context.selectWord.bits colF := ⟨o₁, u, hpath, r, hr, hs, hread⟩
  have h8 := Tile.Construction.Select.PrefixStations.slot_eight_lt
      (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
    false r.b r.bp rfl hb
  let take : SelectStationRole :=
    ⟨context.selectWord, Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side), false,
        colF, tr, ⟨8, h8⟩,
      context.selectFrame hcode hseed, (cbpFrame_sideIdx (2 + context.side)).symm⟩
  refine ⟨take, ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have key : ∀ b : Bool, b = false →
        ∀ h8 : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData
            (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
          false).slots b r.bp).length,
        (((Tile.Construction.Passes.Out.OutgoingSource.cbpData
            (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
          false).slots b r.bp).get ⟨8, h8⟩).2.2 = Tile.Construction.Select.Select.Mode.choice := by
      intro b hb' h8'
      subst hb'
      have hc := Tile.Construction.Native.SelectClassifier.even_commit_getElem
        (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) r.bp
      rw [List.get_eq_getElem, (List.getElem_eq_iff h8').mpr hc]
    exact key r.b hb h8
  · change namedTakeB r.s r.b r.bp r.t = true
    rw [hs, hb]; exact hev
  · change I₀.length = _
    have hlenF := Tile.Construction.Select.SiteIndex.len_flagSyms true none none 0 (ms.take j.val)
    rw [List.length_take, Nat.min_eq_left (le_of_lt hjlt)] at hlenF
    have hpreLen : (pre.flatMap encF).length = (Tile.Construction.Select.SiteIndex.bits A).length +
        6 + 6 * j.val := by
      rw [hpre, List.flatMap_append, List.length_append, List.flatMap_cons, List.length_append]
      change (Tile.Construction.Select.SiteIndex.bits A).length + ((encF (Sym.SEG true)).length +
        (Tile.Construction.Select.SiteIndex.bits (Tile.Construction.Passes.Out.CarriedWord.flagSyms
            true none none 0 (ms.take j.val))).length) = _
      rw [hlenF]; simp [encF, enc]; ring
    have h4 : ((encF fj).take 4).length = 4 := by simp [hfj, encF, enc]
    rw [hI₀, List.length_append, List.length_append, hpreLen, h4, List.length_singleton]
    rw [hccn] at hA
    have hpos : 0 < code.tiles.length := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hjn := j.isLt
    have hs4 := s.isLt
    unfold Tile.Construction.Select.Sites.siteBit
        Tile.Construction.Select.PrefixStations.bindingSite
    have hk1 : (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val) /
        code.tiles.length = 4 * (p - 1) + s.val := by
      rw [show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val =
          j.val + code.tiles.length * (4 * (p - 1) + s.val) by ring,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hjn, zero_add]
    have hk2 : (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val) /
        (4 * code.tiles.length) = p - 1 := by
      rw [show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val =
          (code.tiles.length * s.val + j.val) + 4 * code.tiles.length * (p - 1) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
    rw [hk1, hk2]
    have hp1 : 1 ≤ p := hp.1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hA ⊢
    nlinarith
  · intro r' hr' hs' hb'
    change r'.s = u at hs'
    exact hallOpts r' hr' hs' hb'

/-- An encoded receiver input's final binder supplies an all-options forced TAKE. -/
theorem takeRoleF_allOptions_exists (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s) (j : Fin code.tiles.length)
    (hf : Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) j = Mark.f) :
    ∃ take : SelectStationRole, Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed context
        take ∧
      take.IsTake ∧ take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
        (Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length p s j.val) ∧
      ∀ r ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).rows,
        r.s = take.trace.state → r.b = false → namedTakeB r.s r.b r.bp r.t = true := by
  have hb := ((Tile.Construction.Encoding.SideEncoder.markAt_eq_f_iff code hcode _ _ j).mp hf).1
  have hbind : tileAt code j ∈ bindingSet code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) :=
    (Tile.Construction.Encoding.SideEncoder.mem_bindingSet code hcode _ _ _).mpr
      ⟨Tile.Construction.Encoding.SideEncoder.tileAt_mem_tileFinset code j,hb⟩
  exact takeRoleF_of_hbind context hEnc j hbind hf

end

end Tile.Construction.Select.TakeRealizedForced



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem canonical_n {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) :
    ρ.content.n = code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.1

theorem framed_cK (ρ : Root) (bay : Fin 3) : Framed (cK ρ bay) := ρ.framed

theorem cK_n (ρ : Root) (bay : Fin 3) : (cK ρ bay).n = ρ.content.n := rfl

theorem digVal_cK (ρ : Root) (bay : Fin 3) : digVal (cK ρ bay).dig = chainId bay :=
  Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits bay

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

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

/-- The pristine counters have the native width. -/
theorem seedCB_widths (n : ℕ) :
    ∀ x ∈ Tile.Construction.Seed.MacroSeedWord.seedCB n, x.length =
        (Tile.Construction.Model.Scale.widths n).1 := by
  intro x hx
  simp only [Tile.Construction.Seed.MacroSeedWord.seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

/-- `Framed` does not read the digits. -/
theorem framed_seed (dig : Bool × Bool) :
    Tile.Construction.Select.Select.Framed
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) := by
  have h := Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- Spending keeps the counter widths. -/
theorem spend_widths {W : ℕ} (lo hi : ℕ) {cb : List (List (Bool × Bool))}
    (h : ∀ x ∈ cb, x.length = W) : ∀ x ∈ Tile.Construction.Chain.Word.spend lo hi cb, x.length =
        W := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hi' : i < cb.length := by simpa [Tile.Construction.Chain.Word.spend] using hi
  have hlen : (cb[i]'hi').length = W := h _ (List.getElem_mem _)
  simp only [Tile.Construction.Chain.Word.spend, List.getElem_mapIdx]
  split
  · simp [Tile.Construction.Chain.Word.zeroW, hlen]
  · exact hlen

/-- The spent content of a pristine content is framed. -/
theorem framed_spent (k : ℕ) (dig : Bool × Bool) :
    Tile.Construction.Select.Select.Framed (Tile.Construction.Chain.Word.spentContent k
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
        (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))) := by
  have h := framed_seed (code := code) (hcode := hcode) dig
  have hW := Tile.Construction.Model.PayloadScale.widths_pos code.tiles.length
  refine ⟨?_, ?_, h.2.2⟩
  · simp only [Tile.Construction.Chain.Word.spentContent,
      Tile.Construction.Select.CarriedWordSelection.codeContent,
      Tile.Construction.Chain.Word.length_spend]
    exact h.1
  · intro x hx
    have := spend_widths (sTarget k) (Tile.Construction.Chain.Word.chainLast k)
      (seedCB_widths code.tiles.length) x hx
    exact List.ne_nil_of_length_pos (by omega)

/-- Spending a `codeContent` spends its counters. -/
theorem spentContent_codeContent (k : ℕ) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) :
    Tile.Construction.Chain.Word.spentContent k
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe) =
      Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Chain.Word.spend (sTarget k) (Tile.Construction.Chain.Word.chainLast k)
            cb) probe := rfl

/-- The OUT marks of a `codeContent` are the SELECT input marks of `(a, outSide d (digVal dig))`. -/
theorem outMarks_codeContent (d : Fin 4) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (a : ℕ) :
    outMarks d (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
        a =
      selInMarks (a, outSide d (digVal dig)) := rfl

/-- **The delivered word encodes its row.** The TDN.12 word `true :: bits (render (spentContent k c)
(outMarks d c a))` of the pristine content `c` with digits `dig` is a SELECT row `(a, outSide d
(digVal dig))` at the native counter width. -/
theorem encodes_delivered (dig : Bool × Bool) (k a : ℕ) (d : Fin 4)
    (ha : 1 ≤ a ∧ a ≤ code.tiles.length) {v : List Bool}
    (hv : v = true :: bits (render (Tile.Construction.Chain.Word.spentContent k
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
        (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)))
      (outMarks d (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        a))) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 v a
      (outSide d (digVal dig)) := by
  refine ⟨ha, dig, Tile.Construction.Chain.Word.spend (sTarget k)
      (Tile.Construction.Chain.Word.chainLast k)
    (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length),
        Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length,
    framed_spent k dig, spend_widths _ _ (seedCB_widths code.tiles.length), ?_⟩
  rw [hv, Tile.Construction.Select.Payload.rowWord, spentContent_codeContent, outMarks_codeContent]

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem BackedBelow.trans {o o' : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    {w : ExactDecoderWitness code hcode hseed finish block target}
    (h : BackedBelow raw o w) (hanc : Anc raw o o') : BackedBelow raw o' w := by
  intro cell hcell
  rcases h cell hcell with hs | ⟨x, hpos, hx, hlt⟩
  · exact Or.inl hs
  · exact Or.inr ⟨x, hpos, hx.trans hanc, lt_of_lt_of_le hlt (anc_rank_le hanc)⟩

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Chain.FactsOfEnvelope
section

set_option autoImplicit false

namespace Tile.Construction.Chain.FactsOfEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Transport.SenderPrime Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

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

/-- The chain facts carry `O_at` and `OutExited`. -/
theorem O_of_chainFacts (hgeo : ReceiverGeometry code hcode hseed) {ρ : Root} {bay : ℕ}
    {x : Occurrence}
    (h : (chainFacts hgeo).O ρ bay x) :
    ∃ b : Fin 3, b.val = bay ∧ O_at code hcode hseed ρ b x ∧ OutExited ρ b x := h

end

end Tile.Construction.Chain.FactsOfEnvelope



end

-- source: Tile.Construction.Head.Binder
section

set_option autoImplicit false

namespace Tile.Construction.Head.Binder

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet markAt Mark)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks outSide digVal)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderPrime Tile.Construction.Tower.DecoratedCommit Tile.Construction.Chain.FactsOfEnvelope Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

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

/-- An active segment of a real record has an `f` mark. -/
theorem f_of_active (r : ℕ) (hr : 1 ≤ r ∧ r ≤ code.tiles.length) (s : Fin 4)
    (h : (Tile.Construction.Select.CarriedWordSelection.codeTab code hcode r s).any
        (fun x => decide (x ≠ Mark.n)) =
      true) :
    ∃ j : Fin code.tiles.length,
      markAt code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code r hr)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) j =
        Mark.f := by
  rw [List.any_eq_true] at h
  obtain ⟨m, hm, hne⟩ := h
  rw [List.mem_iff_getElem] at hm
  obtain ⟨j, hj, rfl⟩ := hm
  have hlen : (Tile.Construction.Select.CarriedWordSelection.codeTab code hcode r s).length =
      code.tiles.length := by
    rw [Tile.Construction.Select.CarriedWordSelection.codeTab_eq code hcode r hr s,
        List.length_ofFn]
  have hjn : j < code.tiles.length := hlen ▸ hj
  have hmem := (Tile.Construction.Select.CarriedWordSelection.takeable_iff_mem_bindingSet code hcode
      r hr s ⟨j, hjn⟩).mp
    (by simpa using hne)
  exact (Tile.Construction.Encoding.SideEncoder.exists_f_iff code hcode _ _).mpr ⟨_, hmem⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **ActualHeadHasBinder.** -/
theorem actualHeadHasBinder (hgeo : ReceiverGeometry code hcode hseed)
    (ancestry : AuthenticatedAncestry raw) (head : history.NonseedOccurrence)
    (c : ReceiverContext code) (col : Fin c.original.bits.length) (idx : Fin (c.q6Moves col).length)
    (hreg : (ancestry.registration head).source = .receiver c (.q6 col idx))
    (hcol : col.val = 0) (hidx : idx.val = 0) :
    ∃ (p : ℕ) (s : Fin 4)
      (h : Tile.Construction.Select.Payload.Encodes code hcode
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 c.original.bits p s),
      (∃ j : Fin code.tiles.length,
        markAt code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p h.1)
            (Tile.Construction.Select.CarriedWordSelection.segDir s) j =
          Mark.f) ∧
      ∃ past : history.FinitePast head,
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
            past.state.1
          (Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir s).step
              c.receiver) =
          some (Tile.Construction.Select.CarriedWordSelection.recTile code p h.1) := by
  obtain ⟨past⟩ := history.finitePast_nonempty head
  rcases ancestry.source_edge head with hinit | ⟨parent, href, hedge⟩
  · -- the seed HEAD
    rw [hreg] at hinit
    obtain ⟨anchor, hword, hrecv, -, -, -, -, -, -, -⟩ := hinit
    have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
        c.original.bits ((nativeSeedInput code hseed).tileId + 1)
        (Tile.Construction.Seed.MacroSeedLane.sideIdx anchor.branch) := by
      rw [hword]; exact Tile.Construction.Seed.Receiver.seed_word_encodes code hcode hseed
          anchor.branch
    refine ⟨_, _, hEnc, ?_, past, ?_⟩
    · apply f_of_active
      have hact := anchor.active
      change Tile.Construction.Seed.Input.r5Mask code hcode (nativeSeedInput code hseed).tileId
          anchor.branch = true
        at hact
      unfold Tile.Construction.Seed.Input.r5Mask at hact
      simpa [bne_iff_ne] using hact
    · rw [hrecv, Tile.Construction.Seed.Receiver.seed_recTile code hcode hseed hEnc.1]
      exact Tile.Construction.Seed.Receiver.seed_source_represented code hcode hseed anchor.branch
          past.state
        (Or.inl (past.run.toFiniteProduces (simulator code hcode hseed)))
  · have hpc : ParentOf raw parent head := href
    have hedge0 := hedge
    rw [hreg] at hedge hedge0
    generalize hps : (ancestry.registration parent).source = ps at hedge hedge0
    cases hedge with
    | receiver _ before _ edge =>
      exfalso
      cases edge <;> omega
    | outgoingReceiver θo _ _ _ target _ _ _ _ =>
      -- the chain feeding the HEAD
      have hinvθ := inv_all (chainFacts hgeo) ancestry parent
      rw [hps] at hinvθ
      obtain ⟨ρ, bay, φ, φd, hφ, hroot, hancφ, hO⟩ := hinvθ
      obtain ⟨b, -, hOat, hex⟩ := O_of_chainFacts hgeo hO
      have hbits := original_of_handoff hOat target
      have hgeo' := hgeo ρ b θo c hOat target
      -- the sender Commit of the root
      have hinvφ := inv_all (chainFacts hgeo) ancestry φ
      rw [hφ] at hinvφ
      change DispatchInv raw φ φd.source.root at hinvφ
      rw [hroot] at hinvφ
      obtain ⟨-, hC, a, ha, haeq, b', hb', w, hback⟩ := hinvφ
      rw [← haeq] at hbits
      have hEnc := encodes_delivered (chainDigits b) (chainId b) a ρ.side ha hbits
      rw [Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits] at hEnc
      refine ⟨a, outSide ρ.side (chainId b), hEnc, ?_, past, ?_⟩
      · -- the binder, from the OUT exit of the bay word
        rcases hex with ⟨side, odd, hk⟩ | ⟨wd, hwd, ⟨exit⟩⟩
        · exfalso
          obtain ⟨w', pass, p, hsrc, -⟩ := Tile.Construction.Invariant.ReceiverInput.handoff_q6
              target
          rw [hsrc] at hk
          simp [Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.context] at hk
        · have hn : (cK ρ b).n = code.tiles.length := canonical_n (code := code) (hcode := hcode)
            hOat.2.1
          have hlt : ρ.chosen.val < ρ.content.n := ρ.chosen.isLt
          have hseg : ((cK ρ b).tab (ρ.chosen.val + 1) (outSide ρ.side (digVal (cK ρ b).dig))).any
              (fun x => decide (x ≠ Mark.n)) = true := by
            by_contra hfalse
            have hfalse' : ((cK ρ b).tab (ρ.chosen.val + 1)
                (outSide ρ.side (digVal (cK ρ b).dig))).any
                  (fun x => decide (x ≠ Mark.n)) = false := by
              cases h : ((cK ρ b).tab (ρ.chosen.val + 1) (outSide ρ.side (digVal (cK ρ b).dig))).any
                (fun x => decide (x ≠ Mark.n))
              · rfl
              · exact absurd h hfalse
            have hempty := Tile.Construction.Passes.Out.Word.outExit_halt (side := ρ.side)
                (odd := !ρ.fanParity) wd (cK ρ b)
              (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1)) (ρ.chosen.val + 1) hwd
              (framed_cK ρ b) (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ hlt)
              (Tile.Construction.Transport.BayWord.stage_fan_bdag _ _ _ hlt) (Nat.succ_pos _)
                  (by rw [cK_n]; exact hlt)
              hfalse'
            exact hempty.false exit
          -- the segment of the root content is the code's segment
          rw [digVal_cK] at hseg
          obtain ⟨dig, hRE⟩ := hOat.2.1
          have htab : (cK ρ b).tab (ρ.chosen.val + 1) (outSide ρ.side (chainId b)) =
              Tile.Construction.Select.CarriedWordSelection.codeTab code hcode (ρ.chosen.val + 1)
                  (outSide ρ.side (chainId b)) :=
            hRE.2.2.2.2 (ρ.chosen.val + 1) (outSide ρ.side (chainId b)) (Nat.succ_pos _) hlt
          rw [htab, ← haeq] at hseg
          exact f_of_active a ha _ hseg
      · -- the represented source: the root's Commit in the HEAD's past
        have hback' : BackedBelow raw head w := hback.trans (hancφ.tail hpc)
        have hsub : Configuration.IsSubconfiguration past.state.1 finish.1 := past_sub head past
        have hw := (w.of_present past.state hsub (present_past hback' past)).represented_eq
        rw [hgeo', ← hb']
        exact hw

end

end Tile.Construction.Head.Binder



end

-- source: Tile.Construction.Progress.CaseEntrySf
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySf

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The installed even SELECT realizes the final binder's TAKE from the encoded input. -/
theorem SfPlan.nonempty_of_input_f (c : ReceiverContext code)
    (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode (sfW (code := code)) c.original.bits
        p s)
    (jf : Fin code.tiles.length)
    (hf : markAt code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
      (Tile.Construction.Select.CarriedWordSelection.segDir s) jf = Mark.f) :
    Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c) := by
  obtain ⟨take,hrole,htake,hcol,hall⟩ :=
    Tile.Construction.Select.TakeRealizedForced.takeRoleF_allOptions_exists
      (hcode := hcode) (hseed := hseed) c hEnc jf hf
  exact ⟨⟨p,s,hEnc,jf,hf,take,hrole,htake,hcol,hall⟩⟩

end

end Tile.Construction.Progress.CaseEntrySf



end

-- source: Tile.Construction.Intake.PreEntryScript
section

set_option autoImplicit false

namespace Tile.Construction.Intake.PreEntryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseClaimNoEntry

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- An authenticated claim already has the encoded final-binder input. -/
theorem claim_plan_proof : Setting3 code hcode hseed fun _ _ _ _ _ c =>
    Nonempty (Tile.Construction.Progress.CaseEntrySf.SfPlan (hcode := hcode) (hseed := hseed)
        c) := by
  intro st placements run raw ancestry materials child c hclaim hnosel hund
  obtain ⟨head, -, ⟨col, idx, hreg, hcol, hidx⟩, -⟩ :=
    Tile.Construction.Progress.ReceiverIdentity.receiver_head_root ancestry hclaim
  obtain ⟨p, s, hEnc, ⟨jf, hf⟩, -⟩ := Tile.Construction.Head.Binder.actualHeadHasBinder
    (Tile.Construction.Transport.ReceiverGeometry.receiverGeometry code hcode hseed)
    ancestry head c col idx hreg hcol hidx
  exact Tile.Construction.Progress.CaseEntrySf.SfPlan.nonempty_of_input_f c p s hEnc jf hf

end

end Tile.Construction.Intake.PreEntryScript



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.PreEntryScript in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Progress.CaseClaimNoEntry in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1},
    Setting3 code hcode hseed fun _ _ _ _ _ c =>
    Nonempty (Tile.Construction.Progress.CaseEntrySf.SfPlan (hcode := hcode) (hseed := hseed)
        c) :=
  @Tile.Construction.Intake.PreEntryScript.claim_plan_proof
end
