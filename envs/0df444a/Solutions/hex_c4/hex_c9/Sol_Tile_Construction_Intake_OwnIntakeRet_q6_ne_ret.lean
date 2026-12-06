-- Prove2me | solution 1 for Tile.Construction.Intake.OwnIntakeRet.q6_ne_ret
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:17:38.723615+00:00
-- url     : https://prove2.me/submissions/0e5817c6-acfb-464f-9a1a-a49cd6f9eb1c

import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Definitions.hex_32.hex_6f.Def_Tile_Construction_Prefix_ReaderRetMiss
import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Theorems.hex_3b.hex_ae.Thm_Tile_Construction_Intake_OwnIntakeRet_q6_hit
import Definitions.hex_ce.hex_26.Def_Tile_Construction_Native_ProbeTailLawU
import Theorems.hex_02.hex_73.Thm_Tile_Construction_Prefix_PrefixReader_stationSides_parts
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Aesop.Search.Queue
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Init.Data.Bool
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Finset.SDiff
import Init.Data.Nat.Lemmas
import Batteries.Data.Fin.Lemmas
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Option.Lemmas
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
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Ext
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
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
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.ToString
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto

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

-- source: Tile.Construction.Prefix.ReaderTriggerWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord

/-- State-only form of `qrun_append`, used to compose symbol and block facts
without imposing any claim about the driver's rewritten output. -/
theorem qrun_append_state (s : QState) (u v : List Bool) :
    (qrun s (u ++ v)).2 = (qrun (qrun s u).2 v).2 := by
  simp only [qrun_append]

/-- The header reaches MARK for either choice of each direction bit. -/
theorem header_state : ∀ d0 d1 : Bool, (qrun qInitial (header d0 d1)).2 = qMark := by
  decide +kernel

/-- Every allowed BODY symbol returns to BODY.  The cases are finite checks
against the emitted Q6SER transition table. -/
theorem bodySymbol_state (s : BodySymbol) :
    (qrun qBody (bodySymbolBits s)).2 = qBody := by
  cases s with
  | boundary mark dagger => cases mark <;> cases dagger <;> decide +kernel
  | segment bit => cases bit <;> decide +kernel
  | direction bit => cases bit <;> decide +kernel
  | flag a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- Reading the tail-opening unmarked separator leaves BODY for the probe
digit state; its third input bit is the station used by the trigger theorem. -/
theorem body_separator_state :
    (qrun qBody (sepSym false)).2 = QState.q_P_15_0_p := by
  decide +kernel

/-- A single probe digit preserves the probe digit state, for either bit. -/
theorem probe_bit_state : ∀ b : Bool,
    (qrun QState.q_P_15_0_p (bitSym b)).2 = QState.q_P_15_0_p := by
  decide +kernel

/-- The separator closing the probe digits moves to the end-symbol state. -/
theorem probe_separator_state :
    (qrun QState.q_P_15_0_p (sepSym false)).2 = QState.q_E_15_0_p := by
  decide +kernel

/-- The end symbol reaches the emitted driver's DONE state. -/
theorem end_state :
    (qrun QState.q_E_15_0_p endSym).2 = QState.q_DONE_15_0_p := by
  decide +kernel

/-- Arbitrary finite BODY lists preserve BODY, by concatenating the
single-symbol state facts. -/
theorem bodyBits_state (body : List BodySymbol) :
    (qrun qBody (bodyBits body)).2 = qBody := by
  induction body with
  | nil => rfl
  | cons s body ih =>
      change (qrun qBody (bodySymbolBits s ++ bodyBits body)).2 = qBody
      rw [qrun_append_state, bodySymbol_state, ih]

/-- The fifteen-counter block reaches BODY, inheriting arbitrary widths,
marks and digit values from the existing restoration theorem. -/
theorem counterBlock_state (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    (qrun qMark (counterBlock m c fs)).2 = qBody := by
  exact congrArg Prod.snd (counterBlock_restore m c fs hfs)

/-- Every delivered prefix reaches BODY immediately before its tail-opening
separator.  Exactly fifteen counters are required; their widths and contents,
the two direction bits and all BODY symbols are arbitrary. -/
theorem prefix_state (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) :
    (qrun qInitial (wordPrefix d0 d1 m c fs body)).2 = qBody := by
  unfold wordPrefix
  rw [qrun_append_state, qrun_append_state, header_state,
    counterBlock_state m c fs hfs, bodyBits_state]

/-- Arbitrary probe digit lists preserve the probe digit state. -/
theorem probeBits_state (ds : List Bool) :
    (qrun QState.q_P_15_0_p (probeBits ds)).2 = QState.q_P_15_0_p := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change (qrun QState.q_P_15_0_p (bitSym b ++ probeBits ds)).2 = QState.q_P_15_0_p
      rw [qrun_append_state, probe_bit_state, ih]

/-- Probe digits followed by their separator and end symbol reach DONE. -/
theorem probeTail_state (ds : List Bool) :
    (qrun QState.q_P_15_0_p (probeTail ds)).2 = QState.q_DONE_15_0_p := by
  unfold probeTail
  rw [qrun_append_state, qrun_append_state, probeBits_state,
    probe_separator_state, end_state]

/-- Split the delivered input immediately before its tail-opening separator.
This associates the row producer's leading-bit format with the prefix theorem. -/
theorem deliveredWord_split (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol)
    (ds : List Bool) :
    deliveredWord d0 d1 m c fs body ds =
      wordPrefix d0 d1 m c fs body ++ sepSym false ++ probeTail ds := by
  simp [deliveredWord, deliveredTail, wordPrefix, header, List.append_assoc]

/-- Every delivered word in the stated grammar completes the real Q6SER
driver.  This supplies the row-completion premise to the physical producer
without restricting any counter width, digit value, BODY list or probe list. -/
theorem deliveredWord_done (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) (ds : List Bool) :
    qdone (qrun qInitial (deliveredWord d0 d1 m c fs body ds)).2 = true := by
  rw [deliveredWord_split, qrun_append_state, qrun_append_state,
    prefix_state d0 d1 m c fs hfs body, body_separator_state, probeTail_state]
  rfl

/-- The explicit trigger suffix has three remaining separator bits, six bits
per probe digit, and twelve final separator/end bits. -/
theorem triggerSuffix_length (ds : List Bool) :
    (triggerSuffix ds).length = 15 + 6 * ds.length := by
  simp only [triggerSuffix, probeTail, List.length_append, probeBits_length,
    sepSym, endSym, List.length_cons, List.length_nil]
  omega

end Tile.Construction.Prefix.ReaderTriggerWord



end

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

/-- Every generation keeps the initial probe word's station count. -/
@[simp] theorem probeRow_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 19 + 6 * ds.length := by
  simp only [probeWord_length, rowWord_length]

end Tile.Construction.Probe.Word



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem atE_cell (v : Cell) (e : Entry) : (atE v e).cell = addCell v e.cell := (rfl)

theorem atL_cells (v : Cell) (L : List Entry) :
    (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
  simp [atL, List.map_map, Function.comp_def, atE_cell]

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

open Tile.Geometry.Segments (polyline)

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem startT_cells : startT.map Entry.cell = polyline startCorners := templates_rule.1

theorem ainFork_cells : ainFork.map Entry.cell = polyline ainCorners := templates_rule.2.2.1

theorem acontT_cells : acontT.map Entry.cell = polyline acontCorners := templates_rule.2.2.2.1

theorem astopT_cells : astopT.map Entry.cell = polyline astopCorners :=
  templates_rule.2.2.2.2.1

theorem binFork_cells : binFork.map Entry.cell = polyline binCorners :=
  templates_rule.2.2.2.2.2.1

theorem bcontT_cells : bcontT.map Entry.cell = polyline bcontCorners :=
  templates_rule.2.2.2.2.2.2.1

theorem mem_famA (m : ℕ) (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famA m T k ↔ ∃ i : ℕ, i < k ∧ ∃ t ∈ T, c = addCell (aAnchor m i) t
  | 0 => by simp [famA]
  | k + 1 => by
      rw [famA, List.mem_append, mem_famA m T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem mem_famB (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famB T k ↔ ∃ g : ℕ, g < k ∧ ∃ t ∈ T, c = addCell (bAnchor g) t
  | 0 => by simp [famB]
  | k + 1 => by
      rw [famB, List.mem_append, mem_famB T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem aTail_cells (m : ℕ) :
    ∀ k, (aTail m k).map Entry.cell = famA m (aPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [aTail, List.map_append, atL_cells, aTail_cells m k]; rfl

theorem bTail_cells : ∀ k, (bTail k).map Entry.cell = famB (bPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [bTail, List.map_append, atL_cells, bTail_cells k]; rfl

theorem inA_single {m : ℕ} {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (aAnchor m a))) : InA m T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inB_single {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (bAnchor a))) : InB T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inA_fam {m : ℕ} {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famA m T k) :
    InA m T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem inB_fam {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famB T k) :
    InB T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famB T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem hCells_eq : hCells = hCellsR := by
  rw [hCells, hCellsR, List.map_append, startT_cells, ainFork_cells]

theorem aPCells_eq : aPCells = aPCellsR := by
  rw [aPCells, aPCellsR, aPeriod, List.map_append, acontT_cells, ainFork_cells]

theorem astopCells_eq : astopCells = astopCellsR := astopT_cells

theorem binCells_eq : binCells = binCellsR := binFork_cells

theorem bPCells_eq : bPCells = bPCellsR := by
  rw [bPCells, bPCellsR, bPeriod, List.map_append, bcontT_cells, binFork_cells]

theorem walk_cells (n m : ℕ) :
    (walk n m ++ [cprimeIn]).map Entry.cell = cellsWA n m ++ cellsWB m := by
  have hb : addCell (bAnchor (m : ℤ)) = addCell (aAnchor m 0) := by rw [bAnchor_eq_aAnchor]
  simp only [walk, cellsWA, cellsWB, List.map_append, atL_cells, aTail_cells, bTail_cells,
    List.map_cons, List.map_nil, hCells, aPCells, astopCells, binCells,
    bPCells, bstopCells, List.append_assoc]
  rw [hb]

theorem mem_cellsWA {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m) :
    InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m astopCells (· = 0) c := by
  simp only [cellsWA, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (inA_single h)
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr (inA_single h))

theorem inB_zero {T : List Cell} {c : Cell} (h : c ∈ T) : InB T (· = 0) c :=
  ⟨0, rfl, c, h, by simp [addCell, bAnchor]⟩

theorem mem_cellsWB {m : ℕ} {c : Cell} (h : c ∈ cellsWB m) :
    InB binCells (· = m) c ∨ InB bPCells (fun a => 0 ≤ a ∧ a < m) c ∨
      InB bstopCells (· = 0) c ∨ InB [cprimeIn.cell] (· = 0) c := by
  simp only [cellsWB, List.mem_append, List.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (inB_single h)
  · exact Or.inr (Or.inl (inB_fam h))
  · exact Or.inr (Or.inr (Or.inl (inB_zero h)))
  · exact Or.inr (Or.inr (Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))))

theorem band_all {L : List Cell} {P : Cell → Prop} [DecidablePred P]
    (h : L.all (fun c => decide (P c)) = true) : ∀ x ∈ L, P x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

theorem stations_length_lt (s : D.State) (w : List Bool) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s b) t ht
        simp only [List.length_cons]
        omega

/-- Every station of a row reads one symbol of the word at its own suffix. -/
theorem mem_stations (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) : ∃ pre, w = pre ++ t.2.1 :: t.2.2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨[], rfl⟩
      · obtain ⟨pre, hpre⟩ := ih (D.step s b) ht
        exact ⟨b :: pre, by rw [hpre]; rfl⟩

@[simp] theorem lastStation_nil (s : D.State) (b : Bool) : D.lastStation s b [] = (s, b) := rfl

/-- Every placement of a row is a template entry of one of its stations at
that station's origin. -/
theorem mem_passSchedule (S : System d Label) (s : D.State) (w : List Bool)
    (pl : S.Placement) :
    pl ∈ D.passSchedule S s w ↔
      ∃ t ∈ D.stations s w, ∃ q ∈ D.template t.1 t.2.1,
        pl = Move.toPlacement S (translateMove (D.origin t.2.2.length) q) := by
  induction w generalizing s with
  | nil => simp [passSchedule]
  | cons b w ih =>
      rw [passSchedule_cons, List.mem_append, ih, stations_cons]
      constructor
      · rintro (h | ⟨t, ht, q, hq, rfl⟩)
        · simp only [stationSchedule, placed, List.mem_map] at h
          obtain ⟨m, ⟨q, hq, rfl⟩, rfl⟩ := h
          exact ⟨(s, b, w), List.mem_cons_self, q, hq, rfl⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, q, hq, rfl⟩
      · rintro ⟨t, ht, q, hq, rfl⟩
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · left
          simp only [stationSchedule, placed, List.mem_map]
          exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · right
          exact ⟨t, ht, q, hq, rfl⟩

end Driver

end Tile.Construction.Passes.Driver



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

end Tile.Construction.Prefix.Backwrite



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- The eight original BACKWRITE pieces meet at shared source waypoints. Their
concatenation is the single seventy-eight-segment source path, not a cell table. -/
theorem backwrite_source_segments :
    Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
  unfold Tile.Construction.Prefix.Backwrite.backwritePoints
  simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
    Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
    Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
    Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
    Tile.Construction.Prefix.Backwrite.part, polyline_drop_one_eq_pairSegments]
  simp only [← List.flatMap_append]
  congr 1

/-- Every BACKWRITE cell lies at height at most 25, by its seventy-eight source corners. -/
theorem backwrite_y_le (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    q.2.1 ≤ 25 := by
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact le_trans hr.2.2.2.1 (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).2.2.1

end Tile.Construction.Prefix.PathGeometry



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

-- source: Tile.Construction.Prefix.StationGeometryCells
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationGeometryCells

open Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.PrefixStructuralReader (Role readerPos)

open Tile.Construction.Passes.Lift.SemanticGeometry (positions store returning double marker backwrite guide)

/-- **The seven numeric Q6SER geometries are source station paths**: a property of every
station path holds for every numeric geometry. Only geometry `4`, the trigger, has the
BACKWRITE link. -/
theorem qgeom_cases (P : List (Position 3) → Prop) (g : Fin 7)
    (h : ∀ b w tail trigger : Bool, (trigger = true → (g : ℕ) = 4) →
      P (positions b w tail trigger)) :
    P (Q6serGen.qgeom g) := by
  fin_cases g
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry false false
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 0)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry true true
    simp only [↓reduceIte] at e
    change P (Q6serGen.qgeom 1)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry true false
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 2)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry false true
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 3)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · change P (Q6serGen.qgeom 4)
    rw [← Tile.Construction.Passes.Lift.SemanticGeometry.trigger_geometry]
    exact h _ _ _ _ (fun _ => Eq.refl 4)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry false
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 5)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry true
    simp only [↓reduceIte] at e
    change P (Q6serGen.qgeom 6)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)

/-- A Boolean property of every cell of a station path, link by link. -/
theorem positions_all (P : Position 3 → Bool) (b w tail trigger : Bool)
    (hr : (([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
      (readerPos b)).all P = true)
    (hs : (store b w).all P = true)
    (hd : tail = true → (double w).all P = true)
    (hret : (returning w).all P = true)
    (hlo : P (Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w)
      (pos 7 1 0)) = true)
    (hm : tail = true → marker.all P = true)
    (hbw : trigger = true → backwrite.all P = true)
    (hg : guide.all P = true)
    (hf : P (pos 31 1 0) = true) :
    (positions b w tail trigger).all P = true := by
  unfold positions
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hr, hs⟩, ?_⟩, hret⟩, hlo⟩, ?_⟩, ?_⟩, hg⟩, hf⟩
  · cases tail
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_nil]
    · simpa only [↓reduceIte] using hd (Eq.refl true)
  · cases tail
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_nil]
    · simpa only [↓reduceIte] using hm (Eq.refl true)
  · cases trigger
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_nil]
    · simpa only [↓reduceIte] using hbw (Eq.refl true)

/-- The BACKWRITE link is its source path, read in order. -/
theorem backwrite_eq_map :
    backwrite = Tile.Construction.Prefix.Backwrite.backwritePoints.map fun q =>
        pos q.1 q.2.1 q.2.2 := by
  apply List.ext_getElem
  · simp [backwrite, Tile.Construction.Prefix.Backwrite.backwrite_length]
  · intro i h1 h2
    simp [backwrite, Tile.Construction.Prefix.Backwrite.backwritePoint]

/-- Every BACKWRITE cell is a cell of its source path. -/
theorem mem_backwrite {q : Position 3} (hq : q ∈ backwrite) :
    ∃ p ∈ Tile.Construction.Prefix.Backwrite.backwritePoints, q = pos p.1 p.2.1 p.2.2 := by
  rw [backwrite_eq_map] at hq
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hq
  exact ⟨p, hp, he.symm⟩

end Tile.Construction.Prefix.StationGeometryCells



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Prefix.ReaderTriggerRead
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderTriggerRead

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord Tile.Construction.Prefix.ReaderBackwriteProducer

/-- A station reached after reading a prefix is also a station of the complete
word, with exactly the same remaining suffix. Induction advances the entry state
through the prefix using the actual Q6SER transition table. -/
theorem station_after_prefix (pre rest : List Bool) (s : QState)
    (t : QState × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations (qrun s pre).2 rest) :
    t ∈ q6serDriver.stations s (pre ++ rest) := by
  induction pre generalizing s with
  | nil => exact ht
  | cons b pre ih =>
      exact List.mem_cons_of_mem _ (ih (qdelta s b).2 ht)

/-- The third bit of an unmarked separator read in BODY is the trigger bit.
The suffix is the separator's remaining `100`, followed by the untouched tail. -/
theorem tail_separator_trigger (rest : List Bool) :
    ((.q_BODY_15_0_p00 : QState), false, [true, false, false] ++ rest) ∈
      q6serDriver.stations qBody (sepSym false ++ rest) := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Every delivered word in the ABI reads the BACKWRITE trigger, with the
explicit suffix `triggerSuffix ds`. The only shape constraint is that the first
counter is followed by fourteen further counters; widths and digits are free. -/
theorem delivered_trigger_read (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) (ds : List Bool) :
    ((.q_BODY_15_0_p00 : QState), false, triggerSuffix ds) ∈
      q6serDriver.stations qInitial (deliveredWord d0 d1 m c fs body ds) := by
  rw [deliveredWord_split, List.append_assoc]
  apply station_after_prefix
  rw [prefix_state d0 d1 m c fs hfs body]
  exact tail_separator_trigger (probeTail ds)

end Tile.Construction.Prefix.ReaderTriggerRead



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The chain parameter is fixed by the value-field length on the intended
machine domain; it is not an independent row-width parameter. -/
theorem coupling_iff (m : ℕ) (ds : List Bool) :
    (probeWord (rowWord ds 0)).length = m + 2 ↔ m = 6 * ds.length + 17 := by
  rw [probeRow_length]
  omega

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Probe.RowTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM.TranslationDynamics

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-- Every state of the shifted prefix is the corresponding translated state. -/
@[simp] theorem shiftPrefix_state {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) (i : Fin (N + 1)) :
    (shiftPrefix v F).state i = shiftState S v (F.state i) := rfl

/-- Translating a pass's schedule is the schedule of the offset driver. -/
theorem offset_passSchedule (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (shiftPlacement S v) := by
  set_option backward.isDefEq.respectTransparency false in
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
        rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons,
            Tile.Construction.Passes.Driver.Driver.passSchedule_cons, List.map_append]
        have htail := ih (D.step s b)
        change (D.offset v).stationSchedule S s b w.length ++
            (D.offset v).passSchedule S (D.step s b) w = _
        rw [htail]
        congr 1
        simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.offset_placed, List.map_map]
        rfl

end Tile.Construction.Probe.RowTransport



end

-- source: Tile.Construction.Prefix.ReaderRetFrame
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRetFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderTriggerWord Tile.Construction.Prefix.ReaderTriggerRead

open Tile.Construction.Prefix.ReaderBackwriteProducer

open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowTransport

/-- The delivered trigger leaves two fewer unread bits than the chain width.
The suffix is the separator's remaining 100 plus the delivered probe tail. -/
theorem triggerSuffix_length_add_two (M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    (triggerSuffix ds).length + 2 = M := by
  have hM := (coupling_iff M ds).mp hlen
  rw [triggerSuffix_length]
  omega

end Tile.Construction.Prefix.ReaderRetFrame



end

-- source: Tile.Construction.Prefix.ReaderChainMaterial
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainMaterial

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver localMoves localMoves_fst order_parts)

open Tile.Construction.Chain.Chain

open Tile.Construction.Prefix.ReaderWord (qrun bitSym sepSym)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderTriggerRead (delivered_trigger_read)

open Tile.Construction.Prefix.ReaderBackwriteProducer (backwriteCell)

open Tile.Construction.Prefix.ReaderRetFrame

open Tile.Construction.Probe.RowTransport (shiftPlacement offset_passSchedule)

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity)

open Tile.Construction.Probe.Word (probeWord rowWord)

open Tile.Construction.Probe.RowReset (posCell pgCells)

open Tile.Construction.Probe.LedgerChainSeparation (initialReadCells frameCell)

open Tile.Construction.Probe.RowsAllCuts (resetHeadGuard initialVacantReserve)

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

/-- The station template's positions are its shared geometry. -/
theorem qgeom_eq (s : QState) (b : Bool) :
    (localMoves s b).map Prod.fst = qgeom (qgeoOf s b) := by
  have hlen := (Tile.Construction.Prefix.PrefixReader.stationSides_parts s b).2.2.2.2.2.1
  rw [localMoves_fst]
  unfold qtemplate
  rw [List.map_fst_zip (le_of_eq hlen)]

/-- Station `j` of the Q6SER row sits at column `C+1-j` of the chain frame. -/
theorem q_station_frame (C j : ℕ) (p : Position 3) :
    Position.translate (qFrame C) (Position.translate (q6serDriver.origin j) p) =
      cp ((C : ℤ) + 1 - j) (posCell p) := by
  funext i
  fin_cases i <;>
    simp [qFrame, Position.translate_apply, Tile.Construction.Passes.Driver.Driver.origin_apply,
        q6serDriver, cp,
      cellPos, addCell, col, posCell, pos] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- Every Q6SER placement is a geometry cell of one of its stations, at the
station's column. -/
theorem qSchedule_geometry {S : System 3 Label} {C : ℕ} {w : List Bool}
    {pl : S.Placement} (h : pl ∈ qSchedule S C w) :
    ∃ t ∈ q6serDriver.stations qInitial w, ∃ c ∈ qgCells (qgeoOf t.1 t.2.1),
      pl.position = cp ((C : ℤ) + 1 - t.2.2.length) c := by
  unfold qSchedule qDriver at h
  rw [offset_passSchedule] at h
  obtain ⟨pl0, h0, rfl⟩ := List.mem_map.mp h
  obtain ⟨t, ht, q, hq, rfl⟩ := (q6serDriver.mem_passSchedule S qInitial w pl0).mp h0
  refine ⟨t, ht, posCell q.1, ?_, ?_⟩
  · have hmem : q.1 ∈ qgeom (qgeoOf t.1 t.2.1) := by
      rw [← qgeom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · change Position.translate (qFrame C)
      (Position.translate (q6serDriver.origin t.2.2.length) q.1) = _
    exact q_station_frame C _ _

section Stations

variable {d : ℕ} {L : Type*} [DecidableEq L] (D : Driver d L)

/-- A station's symbol and unread suffix form a suffix of the row. -/
theorem stations_suffix (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) : (t.2.1 :: t.2.2) <:+ w := by
  obtain ⟨pre, h⟩ := D.mem_stations s w t ht
  exact ⟨pre, h.symm⟩

/-- Two stations of a row with the same unread length are equal. -/
theorem stations_unique (s : D.State) (w : List Bool) (t t' : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) (ht' : t' ∈ D.stations s w)
    (hlen : t.2.2.length = t'.2.2.length) : t = t' := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht ht'
      rcases ht with rfl | ht <;> rcases ht' with rfl | ht'
      · rfl
      · have := D.stations_length_lt _ _ _ ht'
        simp only at hlen
        omega
      · have := D.stations_length_lt _ _ _ ht
        simp only at hlen
        omega
      · exact ih _ ht ht'

/-- A station with a shorter unread suffix is read after `t`. -/
theorem stations_later (s : D.State) (w : List Bool) (t t' : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) (ht' : t' ∈ D.stations s w)
    (hlt : t'.2.2.length < t.2.2.length) : t' ∈ D.stations (D.step t.1 t.2.1) t.2.2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht ht'
      rcases ht with rfl | ht
      · rcases ht' with rfl | ht'
        · simp at hlt
        · exact ht'
      · rcases ht' with rfl | ht'
        · have := D.stations_length_lt _ _ _ ht
          simp only at hlt
          omega
        · exact ih _ ht ht'

end Stations

theorem qgeoClassB_all (s : QState) : ∀ b, qgeoClassB s b = true := by
  cases s <;> intro b <;> cases b <;> decide

theorem qgeo_class (s : QState) (b : Bool) :
    qgeoOf s b < 7 ∧ (qgeoOf s b ≤ 3 → qcls s b = 0) ∧
      (qgeoOf s b = 4 → qcls s b = 2) ∧ (5 ≤ qgeoOf s b → qcls s b = 1) := by
  have h := qgeoClassB_all s b
  simp only [qgeoClassB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro hg; rcases h2 with h2 | h2
    · exact absurd hg h2
    · exact h2
  · intro hg; rcases h3 with h3 | h3
    · exact absurd hg h3
    · exact h3
  · intro hg; rcases h4 with h4 | h4
    · exact absurd hg h4
    · exact h4

theorem qtailB_all (s : QState) : ∀ b, qtailB s b = true := by
  cases s <;> intro b <;> cases b <;> decide

theorem qtail_fact (s : QState) (b : Bool) (hp : qpost s = true) (hbad : s ≠ .q_BAD) :
    qcls s b = 1 ∧ (qdelta s b).1 = b ∧ qgeoOf s b = if b then 6 else 5 := by
  have h := qtailB_all s b
  simp only [qtailB, hp, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h hbad
  · exact ⟨h.1.1, h.1.2, h.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- `qpost` persists along a row. -/
theorem qpost_stations (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (hs : qpost s = true) (ht : t ∈ q6serDriver.stations s w) : qpost t.1 = true := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hs
      · exact ih (qdelta s b).2 ((order_parts s b).1 hs) ht

set_option backward.isDefEq.respectTransparency false in
/-- The final state of a row is the final state of the run from any station. -/
theorem qrun_station (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations s w) :
    (qrun s w).2 = (qrun t.1 (t.2.1 :: t.2.2)).2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact ih (qdelta s b).2 ht

/-- `BAD` is absorbing. -/
theorem qrun_bad (w : List Bool) : (qrun .q_BAD w).2 = .q_BAD := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      change (qrun (qdelta .q_BAD b).2 w).2 = _
      cases b <;> exact ih

/-- A row whose run ends in a `DONE` state never enters `BAD`. -/
theorem stations_not_bad (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (hdone : qdone (qrun s w).2 = true) (ht : t ∈ q6serDriver.stations s w) :
    t.1 ≠ QState.q_BAD := by
  intro hbad
  rw [qrun_station s w t ht, hbad, qrun_bad] at hdone
  exact absurd hdone (by decide)

section Delivered

variable (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

/-- The trigger suffix is a suffix of the delivered word. -/
theorem triggerSuffix_suffix :
    triggerSuffix ds <:+ deliveredWord d0 d1 mark c fs body ds := by
  refine ⟨wordPrefix d0 d1 mark c fs body ++ [false, false, false], ?_⟩
  rw [deliveredWord_split]
  simp [triggerSuffix, sepSym, List.append_assoc]

/-- **Station classification.** On the delivered grammar, the station with
the trigger suffix is the trigger; every earlier station is ordinary (class
0); every later station is a copying tail station in a non-`BAD` state. -/
theorem station_class (hfs : fs.length = 14) (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial (deliveredWord d0 d1 mark c fs body ds)) :
    (t.2.2.length = (triggerSuffix ds).length → t = trig ds) ∧
    (t.2.2.length < (triggerSuffix ds).length →
      qpost t.1 = true ∧ t.1 ≠ QState.q_BAD) ∧
    ((triggerSuffix ds).length < t.2.2.length → qcls t.1 t.2.1 = 0) := by
  have htr := delivered_trigger_read d0 d1 mark c fs hfs body ds
  refine ⟨fun h => stations_unique q6serDriver _ _ t _ ht htr h, ?_, ?_⟩
  · intro hlt
    have hlater := stations_later q6serDriver _ _ _ t htr ht hlt
    have hpost : qpost (qdelta .q_BODY_15_0_p00 false).2 = true := by decide
    refine ⟨qpost_stations _ _ t hpost hlater, ?_⟩
    exact stations_not_bad _ _ t (deliveredWord_done d0 d1 mark c fs hfs body ds) ht
  · intro hlt
    by_contra hcls
    have hlater := stations_later q6serDriver _ _ t _ ht htr hlt
    have hp := qpost_stations _ _ _ ((order_parts t.1 t.2.1).2.1 hcls) hlater
    change qpost QState.q_BODY_15_0_p00 = true at hp
    exact absurd hp (by decide)

/-- Geometry locates the station relative to the trigger. -/
theorem station_geometry_region (hfs : fs.length = 14)
    (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial (deliveredWord d0 d1 mark c fs body ds)) :
    qgeoOf t.1 t.2.1 < 7 ∧
    (qgeoOf t.1 t.2.1 ≤ 3 → (triggerSuffix ds).length < t.2.2.length) ∧
    (qgeoOf t.1 t.2.1 = 4 → t.2.2.length = (triggerSuffix ds).length) ∧
    (5 ≤ qgeoOf t.1 t.2.1 → t.2.2.length < (triggerSuffix ds).length ∧
      (t.2.1 = true ↔ qgeoOf t.1 t.2.1 = 6) ∧ (t.2.1 :: t.2.2) <:+ triggerSuffix ds) := by
  obtain ⟨hlt7, h03, h4, h56⟩ := qgeo_class t.1 t.2.1
  obtain ⟨hEq, hLt, hGt⟩ := station_class d0 d1 mark c fs body ds hfs t ht
  have htrig_cls : qcls (.q_BODY_15_0_p00 : QState) false = 2 := by decide
  have hlt_cls : t.2.2.length < (triggerSuffix ds).length → qcls t.1 t.2.1 = 1 ∧
      qgeoOf t.1 t.2.1 = if t.2.1 then 6 else 5 := by
    intro h
    obtain ⟨hp, hb⟩ := hLt h
    obtain ⟨h1, -, h3⟩ := qtail_fact t.1 t.2.1 hp hb
    exact ⟨h1, h3⟩
  refine ⟨hlt7, ?_, ?_, ?_⟩
  · intro hg
    have h0 := h03 hg
    rcases lt_trichotomy t.2.2.length (triggerSuffix ds).length with h | h | h
    · rw [(hlt_cls h).1] at h0; exact absurd h0 (by decide)
    · rw [hEq h] at h0; rw [htrig_cls] at h0; exact absurd h0 (by decide)
    · exact h
  · intro hg
    have h2 := h4 hg
    rcases lt_trichotomy t.2.2.length (triggerSuffix ds).length with h | h | h
    · rw [(hlt_cls h).1] at h2; exact absurd h2 (by decide)
    · exact h
    · rw [hGt h] at h2; exact absurd h2 (by decide)
  · intro hg
    have h1 := h56 hg
    have hlt : t.2.2.length < (triggerSuffix ds).length := by
      rcases lt_trichotomy t.2.2.length (triggerSuffix ds).length with h | h | h
      · exact h
      · rw [hEq h] at h1; rw [htrig_cls] at h1; exact absurd h1 (by decide)
      · rw [hGt h] at h1; exact absurd h1 (by decide)
    refine ⟨hlt, ?_, ?_⟩
    · have hg' := (hlt_cls hlt).2
      cases hb : t.2.1 <;> simp [hb] at hg' ⊢ <;> omega
    · have hsw := stations_suffix q6serDriver _ _ t ht
      exact List.suffix_of_suffix_length_le hsw
        (triggerSuffix_suffix d0 d1 mark c fs body ds)
        (by simp only [List.length_cons]; omega)

end Delivered

section Coverage

variable (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

end Coverage

theorem posCell_pos (x y z : ℤ) : posCell (pos x y z) = (x, y, z) := rfl

/-- **A Boolean property of every cell of a Q6SER geometry**, from the links of the station
paths (reader, store, double, return, LO, marker, guide, fork) and, for the trigger geometry `4`,
BACKWRITE. -/
theorem all_qgCells (Q : Cell → Bool) (g : Fin 7)
    (hr : ∀ b : Bool, ((readerCells b).map posCell).all Q = true)
    (hs : ∀ b w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.store b w).map posCell).all
        Q = true)
    (hd : ∀ w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.double w).map posCell).all
        Q = true)
    (hret : ∀ w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.returning w).map
        posCell).all Q = true)
    (hlo : ∀ w : Bool, Q (posCell (loCell w)) = true)
    (hm : (Tile.Construction.Passes.Lift.SemanticGeometry.marker.map posCell).all Q = true)
    (hg : (Tile.Construction.Passes.Lift.SemanticGeometry.guide.map posCell).all Q = true)
    (hf : Q (posCell (pos 31 1 0)) = true)
    (hbw : (g : ℕ) = 4 → (Tile.Construction.Passes.Lift.SemanticGeometry.backwrite.map posCell).all
        Q = true) :
    (qgCells g).all Q = true := by
  refine Tile.Construction.Prefix.StationGeometryCells.qgeom_cases
      (fun L => (L.map posCell).all Q = true) g
    (fun b w tail trigger htg => ?_)
  simp only [List.all_map]
  have conv : ∀ L : List (Position 3), (L.map posCell).all Q = true → L.all (Q ∘ posCell) = true :=
    fun L h => by rwa [List.all_map] at h
  exact Tile.Construction.Prefix.StationGeometryCells.positions_all _ b w tail trigger
      (conv _ (hr b)) (conv _ (hs b w))
    (fun _ => conv _ (hd w)) (conv _ (hret w)) (hlo w) (fun _ => conv _ hm)
    (fun ht => conv _ (hbw (htg ht))) (conv _ hg) hf

end

end Tile.Construction.Prefix.ReaderChainMaterial



end

-- source: Tile.Construction.Prefix.ReaderChainVacancyData
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainVacancy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver)

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity)

open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt)

open Tile.Construction.Probe.Word (probeWord rowWord val)

open Tile.Construction.Probe.RowReset (posCell pgCells)

open Tile.Construction.Probe.LedgerChainSeparation (frameCell)

open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve)

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

open Tile.Construction.Prefix.ReaderChainMaterial

theorem y_reader : ∀ b : Bool, ((readerCells b).map posCell).all yLow = true := by
  decide +kernel

theorem y_store : ∀ b w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.store b w).map
    posCell).all yLow = true := by
  decide +kernel

theorem y_double : ∀ w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.double w).map
    posCell).all yLow = true := by
  decide +kernel

theorem y_returning : ∀ w : Bool,
    ((Tile.Construction.Passes.Lift.SemanticGeometry.returning w).map posCell).all yLow = true := by
  intro w
  cases w <;> decide

theorem y_lo : ∀ w : Bool, yLow (posCell (loCell w)) = true := by
  decide +kernel

theorem y_marker : (Tile.Construction.Passes.Lift.SemanticGeometry.marker.map posCell).all yLow =
    true := by
  decide +kernel

theorem y_guide : (Tile.Construction.Passes.Lift.SemanticGeometry.guide.map posCell).all yLow =
    true := by
  decide +kernel

theorem y_fork : yLow (posCell (pos 31 1 0)) = true := by
  decide

/-- Every BACKWRITE cell is at height at most 25 (`backwrite_y_le`). -/
theorem y_backwrite : (Tile.Construction.Passes.Lift.SemanticGeometry.backwrite.map posCell).all
    yLow = true := by
  rw [List.all_map, List.all_eq_true]
  intro q hq
  obtain ⟨p, hp, he⟩ := Tile.Construction.Prefix.StationGeometryCells.mem_backwrite hq
  subst he
  have hy := Tile.Construction.Prefix.PathGeometry.backwrite_y_le p hp
  simp only [Function.comp_apply, posCell_pos, decide_eq_true_eq]
  exact hy

/-- Every Q6SER cell is at most at height 25. -/
theorem q_y_checked (g : Fin 7) : (qgCells g).all (fun c => decide (c.2.1 ≤ 25)) = true :=
  all_qgCells yLow g y_reader y_store y_double y_returning y_lo y_marker y_guide y_fork
    (fun _ => y_backwrite)

end Tile.Construction.Prefix.ReaderChainVacancy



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

-- source: Tile.Construction.Prefix.ReaderRetMiss
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRetMiss

open Tile.ATAM Tile.Geometry

open Tile.Construction.Return.Generated Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderChainMaterial (qSchedule qgCells qSchedule_geometry station_geometry_region)

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Prefix.Q6serGen (qgeoOf)

/-- Every cell of the rule-built RET templates (corner polylines) has height at least `-4`. -/
theorem ret_rule_y_low :
    (hCellsR ++ aPCellsR ++ astopCellsR ++ binCellsR ++ bPCellsR).all
      (fun c => decide (-4 ≤ c.2.1)) = true := by
  decide +kernel

/-- Every RET template cell has height at least `-4`: the templates are the rule-built
corner polylines (`Tile.Construction.Return.WinnerReturnForced.hCells_eq` …). -/
theorem ret_y_low :
    (hCells ++ aPCells ++ astopCells ++ binCells ++ bPCells).all
      (fun c => decide (-4 ≤ c.2.1)) = true := by
  rw [hCells_eq, aPCells_eq, astopCells_eq, binCells_eq, bPCells_eq]
  exact ret_rule_y_low

/-- **Kernel check**: no Q6SER geometry meets a low RET cell at an allowed
column offset. -/
theorem qRetSep_all (g : Fin 7) : qRetSep g = true := by
  fin_cases g <;> decide +kernel

/-- A RET cell is high (its template sits at an anchor of height `17 k`,
`k ≥ 1`) or a low cell. -/
theorem ret_high_or_low {n m : ℕ} (hm : 1 ≤ m) {c : Cell}
    (h : c ∈ cellsWA n m ++ cellsWB m) : 13 ≤ c.2.1 ∨ c ∈ lowCells := by
  have hb := band_all ret_y_low
  have hy : ∀ x ∈ hCells ++ aPCells ++ astopCells ++ binCells ++ bPCells, -4 ≤ x.2.1 := hb
  rcases List.mem_append.mp h with h | h
  · left
    rcases mem_cellsWA h with ⟨a, -, x, hx, rfl⟩ | ⟨a, -, x, hx, rfl⟩ | ⟨a, -, x, hx, rfl⟩
    · have := hy x (by simp [hx])
      simp only [addCell, aAnchor]
      omega
    · have := hy x (by simp [hx])
      simp only [addCell, aAnchor]
      omega
    · have := hy x (by simp [hx])
      simp only [addCell, aAnchor]
      omega
  · rcases mem_cellsWB h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ |
        ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · left
      have := hy x (by simp [hx])
      simp only [addCell, bAnchor]
      omega
    · by_cases ha0 : a = 0
      · subst ha0
        right
        have hx' : addCell (bAnchor 0) x = x := by simp [addCell, bAnchor]
        rw [hx']
        simp [lowCells, hx]
      · left
        have := hy x (by simp [hx])
        simp only [addCell, bAnchor]
        omega
    · subst ha
      right
      have hx' : addCell (bAnchor 0) x = x := by simp [addCell, bAnchor]
      rw [hx']
      simp [lowCells, hx]
    · subst ha
      right
      have hx' : addCell (bAnchor 0) x = x := by simp [addCell, bAnchor]
      rw [hx']
      simp only [List.mem_singleton] at hx
      subst hx
      simp [lowCells]

end Tile.Construction.Prefix.ReaderRetMiss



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

-- source: Tile.Construction.Native.ApexGeometryReduction
section

set_option autoImplicit false

namespace Tile.Construction.Native.ApexGeometryReduction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.IntakeSeparation (apexLocal)

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Native.ProbeTailLawU (refP5)

/-- Existing scale arithmetic supplies this bound uniformly, including n=0. -/
theorem native_height_lower (n : ℕ) : 16 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have h := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  change Tile.Construction.Model.Scale.passRows n + 16 ≤
      Tile.Construction.Model.Scale.heightR5 n at h
  omega

end Tile.Construction.Native.ApexGeometryReduction



end

-- source: Tile.Construction.Intake.PrefixRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.PrefixRet

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Prefix.ReaderChainMaterial (qSchedule qgCells qSchedule_geometry station_geometry_region)

open Tile.Construction.Prefix.Q6serGen (qgeoOf)

open Tile.Construction.Prefix.ReaderRetMiss

/-- The delivered Q6 row misses every RET walk of positive height at the
same C/M base. The RET height is independent of the payload's probe value. -/
theorem delivered_q6_ne_ret_cell
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ)
    (I : DeliveredInput C M) (hm : 1 ≤ m)
    (pl : S.Placement) (hpl : pl ∈ qSchedule S C I.word)
    (c : Tile.Construction.Return.Generated.Cell)
    (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  intro he
  have hts : (Tile.Construction.Prefix.ReaderTriggerWord.triggerSuffix I.ds).length + 2 = M :=
    Tile.Construction.Prefix.ReaderRetFrame.triggerSuffix_length_add_two M I.ds I.probe_length
  obtain ⟨t, ht, u, hu, hpu⟩ := qSchedule_geometry hpl
  obtain ⟨hg7, hg03, hg4, hg56⟩ :=
    station_geometry_region I.d0 I.d1 I.mark I.counter0 I.fields I.body I.ds I.fields_length t ht
  have heq := hpu.symm.trans he
  have h0 := congrArg (fun q : Position 3 => q 0) heq
  have h1 := congrArg (fun q : Position 3 => q 1) heq
  have h2 := congrArg (fun q : Position 3 => q 2) heq
  simp only [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.cellPos_zero,
      Tile.Construction.Chain.Chain.cellPos_one,
    Tile.Construction.Chain.Chain.cellPos_two, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col,
    Position.translate_apply, Tile.Construction.Prefix.ReaderRetFrame.retBase, cellPos_zero,
        cellPos_one, cellPos_two,
    Tile.Checker.TreeStock.pos]
    at h0 h1 h2
  try simp at h0
  try simp at h1
  try simp at h2
  have huy : u.2.1 ≤ 25 := by
    have := List.all_eq_true.mp (Tile.Construction.Prefix.ReaderChainVacancy.q_y_checked ⟨_, hg7⟩) u
        hu
    simpa using this
  rcases ret_high_or_low hm hc with hhigh | hlow
  · omega
  · have hsep := List.all_eq_true.mp
      (List.all_eq_true.mp (qRetSep_all ⟨_, hg7⟩) u hu) c hlow
    have hbad : ¬ QRetBad (qgeoOf t.1 t.2.1) u c := fun hb => by
      rw [decide_eq_true hb] at hsep
      exact absurd hsep (by decide)
    apply hbad
    have hd : c.1 - u.1 = 32 * ((M : ℤ) + 1 - t.2.2.length) := by omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hd]
    rcases (by omega : qgeoOf t.1 t.2.1 ≤ 3 ∨ qgeoOf t.1 t.2.1 = 4 ∨
        5 ≤ qgeoOf t.1 t.2.1) with hg | hg | hg
    · have := hg03 hg
      left
      exact ⟨hg, by omega⟩
    · have := hg4 hg
      right; left
      exact ⟨hg, by omega⟩
    · have := (hg56 hg).1
      right; right
      exact ⟨hg, by omega⟩

/-- The entry form includes the literal C-prime entry required by RetIdle. -/
theorem delivered_q6_ne_ret_entry
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ)
    (I : DeliveredInput C M) (hm : 1 ≤ m)
    (pl : S.Placement) (hpl : pl ∈ qSchedule S C I.word)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (M + 1) m ++ [cprimeIn]) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M)
          (cellPos en.cell) := by
  apply delivered_q6_ne_ret_cell S C M m I hm pl hpl en.cell
  rw [← walk_cells]
  exact List.mem_map_of_mem hen

end Tile.Construction.Intake.PrefixRet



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

theorem height_pos (n : ℕ) : 1 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have := Tile.Construction.Native.ApexGeometryReduction.native_height_lower n
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

/-- Q6 misses every RET site (actual delivered input of the context). -/
theorem q6_ne_ret_proof (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.q6 column index)).1 ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show ((context.q6Moves column).get index).1 ≠ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.q6Moves column, m = (context.q6Moves column).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨pl, hpl, hplpos⟩ := q6_hit Tile.Construction.Native.ProbeTailLawU.refP5
      (receiverC code.tiles.length)
    context.original.bits context.word_eq context.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
  have hlen : context.original.bits.length = receiverC code.tiles.length + 2 := by
    rw [context.word_eq]
    exact context.fields.full_length
  have hcol := column.isLt
  rw [context.word_eq] at hpl
  have hne := Tile.Construction.Intake.PrefixRet.delivered_q6_ne_ret_entry
      Tile.Construction.Native.ProbeTailLawU.refP5
    (receiverC code.tiles.length) (receiverM code.tiles.length)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)
    context.fields (height_pos code.tiles.length) pl hpl en
    (by rw [receiverM_eq]; exact List.mem_append_left _ hen)
  intro h
  have hq := place_inj context h
  apply hne
  rw [receiverC_eq, receiverM_eq, ← hq, hplpos]
  have hsub : ((context.original.bits.length - (column.val + 1) : ℕ) : ℤ) =
      (receiverC code.tiles.length : ℤ) + 1 - column.val := by
    rw [Nat.cast_sub (by omega)]; push_cast; omega
  have e0 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((context.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 0 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        context.original.bits.length column.val) mv.1 0 := by
    rw [c0, hsub]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
    ring
  have e1 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((context.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 1 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        context.original.bits.length column.val) mv.1 1 := by
    rw [c1]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
  have e2 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((context.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 2 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        context.original.bits.length column.val) mv.1 2 := by
    rw [c2]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.OwnIntakeRet in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY) in
open Tile.Construction.Chain.RetentionCommit (at_) in
open Tile.Construction.Chain.RetentionHome (Lz hz) in
open Tile.Construction.Prefix.ReaderRetFrame (retBase) in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Return.RetNativeJ in
open Tile.Construction.Return.Generated in
open Tile.Construction.Return.WinnerReturnForced in
open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState) in
open Tile.Construction.Return.Generated in
open Tile.Construction.Return.WinnerReturnForced in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)),
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.q6 column index)).1 ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) :=
  @Tile.Construction.Intake.OwnIntakeRet.q6_ne_ret_proof
end
