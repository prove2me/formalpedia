-- Prove2me | solution 1 for Tile.Construction.Family.OwnedPresent.oddPresents
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:57:17.622297+00:00
-- url     : https://prove2.me/submissions/2c33048d-211c-4ea2-9643-43af2b87409c

import Theorems.hex_a1.hex_25.Thm_Tile_Construction_Family_OwnedSplit_fine_split
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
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
import Init.Data.Option.Basic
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Definitions.hex_1e.hex_e7.Def_Tile_Construction_Passes_Lift_TypedDriver

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.OwnedSplit (macro-body dependencies)
section

namespace Tile.Construction.Family.OwnedSplit

theorem toString_zero : toString (0 : Nat) = "0" := rfl

theorem toString_one : toString (1 : Nat) = "1" := rfl

end Tile.Construction.Family.OwnedSplit

end

-- source: Tile.Construction.Prefix.NorthStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NorthStationHeads

/-- The character list of a head of `H` is in `HL`. -/
theorem mem_of_map {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {s : String} (hs : s ∈ H) : s.toList ∈ HL := by
  rw [← hH]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

end Tile.Construction.Prefix.NorthStationHeads



end

-- source: Tile.Construction.Family.OwnedFrame
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

section Step

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

theorem symbolStep_ne_head
    (words : Finset Word) (options : List Word) (p : Prefix words)
    (b : Bool) (output : Word → Word)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hc : ∀ q, continueState q ≠ .head)
    (hf : ∀ w, finishState w ≠ .head) :
    (symbolStep words options p b output continueState finishState).2 ≠ .head := by
  cases hh : (options.filter (fun w => p.1 ++ [b] <+: w)).head? with
  | none =>
    simp [symbolStep, hh]
  | some w =>
    by_cases hp : p.1 ++ [b] ∈ prefixes words
    · simpa [symbolStep, hh, hp] using hc ⟨p.1 ++ [b], hp⟩
    · simpa [symbolStep, hh, hp] using hf w

/-- **`head` has no predecessor** under the typed Q6SER transition. -/
theorem step_ne_head (s : State) (b : Bool) : (step s b).2 ≠ .head := by
  cases s
  case head => cases b <;> simp [step]
  case bad => simp [step]
  case done => simp [step]
  all_goals
    simp only [step]
    apply symbolStep_ne_head
    · intro q
      simp
    · intro w
      (try dsimp only)
      (try split_ifs) <;> simp

end Step

section Frames

open Tile.Construction.Frames.Frozen

end Frames

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A smaller head set has a smaller namespace. -/
theorem headIn_mono {H H' : List String} {ℓ : String} (h : HeadIn H ℓ) (hs : ∀ p ∈ H, p ∈ H') :
    HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFamOddHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

end Tile.Construction.Family.OwnedFamOddHeads



end

-- source: Tile.Construction.Family.OwnedStation
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Backwrite (backwritePiece backwriteTile)

open Tile.Construction.Prefix.Station

open Tile.Construction.Family.OwnedFamOddHeads (NorthOdd)

theorem tame_odd {g : NorthPort} (h : Tame g) : NorthOdd g := by
  cases g <;> first | exact h | exact h.1

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : Tame g1) (h2 : Tame g2) :
    PureN (tile2 d1 (.north g1) d2 (.north g2)) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h
  · cases h; exact ⟨_, rfl, h1⟩
  · cases h; exact ⟨_, rfl, h2⟩

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- The double `downlabel` wrapper of a raw north cell is tame. -/
theorem allTame_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureN t) :
    AllTame (wrapNative s t) := by
  intro e l h
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := ht e x hx
    exact tame_odd hg
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, hg⟩ := ht e l h
    exact hg

theorem raw_spec (s : State) (b : Bool) (role : Role) (e : Direction 3) (l : Label)
    (h : rawTile true s b role e = some l) :
    ∃ g, l = .north g ∧ NorthOdd g ∧ RdrPos s (readerPos b role) e g := by
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl, by simp [RdrPos, readerPos, *]⟩

theorem reader_spec (s : State) (b : Bool) (m : Position 3 × PhysicalTile 3 Label)
    (hm : m ∈ readerPiece true s b) (e : Direction 3) (l : Label) (h : m.2 e = some l) :
    (∃ g, l = .downDown (.north g) ∧ NorthOdd g) ∨
      ∃ g, l = .north g ∧ NorthOdd g ∧ RdrPos s m.1 e g := by
  obtain ⟨role, -, rfl⟩ := List.mem_map.mp hm
  replace h : readerTile true s b role e = some l := h
  simp only [readerTile, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg, -⟩ := raw_spec s b role e x hx
    exact Or.inl ⟨g, rfl, hg⟩
  · exact Or.inr (raw_spec s b role e l h)

theorem rawStore_pure (s : State) (b : Bool) : ∀ m ∈ rawStorePiece true s b, PureN m.2 := by
  simp only [rawStorePiece, oddTerminal, startTile, startSecondTile, bridgeStartTile,
    northCornerTile, northRunTile, ↓reduceIte, List.forall_mem_append,
    List.forall_mem_cons, List.forall_mem_map, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  repeat' apply And.intro
  all_goals first
    | exact pure_tile2 (by exact rfl) (by exact rfl)
    | (intro i _; exact pure_tile2 (by exact rfl) (by exact rfl))

theorem storeBridge_pure (s : State) (b : Bool) : PureN (storeBridge true s b).2 := by
  unfold storeBridge
  exact pure_tile2 (by exact rfl) (by exact rfl)

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureN t) : PureN (shiftedStoreTile true s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | ((
          (cases h <;>
              exact ⟨_, rfl, by first
                | exact rfl
                | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩⟩)))

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece true s b, PureN m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureN t0 := rawStore_pure s b _ h0
  dsimp only at hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact storeBridge_pure s b
    · rw [List.mem_singleton] at hm
      subst hm
      exact shiftedStoreTile_pure s b q0 ht0
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedStoreTile_pure s b q0 ht0

theorem nativeStore_tame (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : AllTame (nativeStoreTile true s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact allTame_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial
              | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩)))

theorem doubleIncoming_tame (s : State) (b : Bool) (i : Fin 30) :
    TameL (doubleIncoming true s b i) := by
  unfold doubleIncoming
  split_ifs <;> exact rfl

theorem doubleOutgoing_tame (s : State) (b : Bool) (i : Fin 30) :
    TameL (doubleOutgoing true s b i) := by
  unfold doubleOutgoing
  split_ifs <;> exact rfl

theorem double_tame (s : State) (b : Bool) : ∀ m ∈ doublePiece true s b, AllTame m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : doubleTile true s b i e = some l := h
  simp only [doubleTile] at h
  split_ifs at h
  · cases h; exact doubleIncoming_tame s b i
  · cases h; exact doubleOutgoing_tame s b i

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) : PureN (returnTile true s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> ((
                         (cases h <;>
                             exact ⟨_, rfl, by first
                               | exact rfl
                               | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩⟩)))

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    PureN (shiftedReturnTile true s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | ((
          (cases h <;>
              exact ⟨_, rfl, by first
                | exact rfl
                | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩⟩)))

theorem returnBridge_pure (s : State) (b : Bool) : PureN (returnBridge true s b).2 := by
  unfold returnBridge
  exact pure_tile2 (by exact rfl) (by exact rfl)

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece true s b, PureN m.2 := by
  intro m hm
  simp only [shiftedReturnPiece, List.mem_flatMap] at hm
  obtain ⟨i, -, hm⟩ := hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact shiftedReturnTile_pure s b i
    · rw [List.mem_singleton] at hm
      subst hm
      exact returnBridge_pure s b
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedReturnTile_pure s b i

theorem nativeReturn_tame (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : AllTame (nativeReturnTile true s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact allTame_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial
              | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩)))

theorem loTail_pure (s : State) (b : Bool) : ∀ m ∈ shiftedLoTail true s b, PureN m.2 := by
  intro m hm
  obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp hm
  replace h0 : (q0, t0) ∈ oddLoTail true s b := h0
  rw [oddLoTail, List.mem_singleton] at h0
  cases h0
  exact pure_tile2 (by exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head s b⟩)
    (by exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head s b⟩)

theorem nativeLo_tame (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : AllTame (nativeLoTile true s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact allTame_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial
              | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩)))

theorem marker_tame (next : State) : ∀ m ∈ markerPiece true next, AllTame m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile true next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial
                             | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩)))

theorem backwrite_tame : ∀ m ∈ backwritePiece, AllTame m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : backwriteTile i e = some l := h
  simp only [backwriteTile, Tile.Construction.Prefix.Backwrite.incoming,
      Tile.Construction.Prefix.Backwrite.outgoing] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial
                             | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩)))

theorem guide_tame (next : State) : ∀ m ∈ guidePiece true next, AllTame m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile true next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial
                             | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩)))

theorem firstGuide_tame (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : AllTame t) : AllTame (firstGuideTile true s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial
              | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩)))

theorem fork_tame (s : State) (b : Bool) : AllTame (forkTile true s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial
                             | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩)))

/-- **Every face label of an odd station tile is tame or a positioned reader port.** -/
theorem station_spec (s : State) (b : Bool) (m : Position 3 × PhysicalTile 3 Label)
    (hm : m ∈ stationPiece true s b) (e : Direction 3) (l : Label) (h : m.2 e = some l) :
    Spec s m.1 e l := by
  simp only [stationPiece, nativePiece, List.mem_append] at hm
  rcases hm with ((((((((h1 | h2) | h3) | h4) | h5) | hA) | hB) | hC) | hF)
  · rcases reader_spec s b m h1 e l h with ⟨g, rfl, hg⟩ | h'
    · exact Or.inl hg
    · exact Or.inr h'
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h2
    exact Or.inl (nativeStore_tame s b q0 (shiftedStore_pure s b _ h0) e l h)
  · exact Or.inl (double_tame s b m (mem_ite_nil h3) e l h)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h4
    exact Or.inl (nativeReturn_tame s b q0 (shiftedReturn_pure s b _ h0) e l h)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h5
    exact Or.inl (nativeLo_tame s b q0 (loTail_pure s b _ h0) e l h)
  · exact Or.inl (marker_tame _ m (mem_ite_nil hA) e l h)
  · exact Or.inl (backwrite_tame m (mem_ite_nil hB) e l h)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp hC
    exact Or.inl (firstGuide_tame s b q0 (guide_tame _ _ h0) e l h)
  · rw [List.mem_singleton] at hF
    subst hF
    exact Or.inl (fork_tame s b e l h)

theorem station_fine {s : State} {b : Bool} {q : Position 3} {a : PhysicalTile 3 Label}
    (hm : (q, a) ∈ stationPiece true s b) {e : Direction 3} {l : Label} (h : a e = some l) :
    FineL l := by
  rcases station_spec s b (q, a) hm e l h with h' | ⟨g, hg, ho, -⟩
  · exact Or.inl h'
  · exact Or.inr ⟨g, hg, ho⟩

end Tile.Construction.Family.OwnedStation



end

-- source: Tile.Construction.Family.OwnedSplit
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedStation

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- `Hrest` is the grammar list `Tile.Construction.Prefix.NorthStationHeads.HrestL`: the one
comparison of the literal list with its grammar. -/
theorem Hrest_toList : Hrest.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.HrestL := by
  decide +kernel

/-- The spelling of the launch port begins with `loH`. -/
theorem lo_headIn (n : Nat) : HeadIn [loH] (labelSpell (.north (.lo true .head n))) := by
  unfold loH
  ((
      (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          sourceName]
       simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend]
       (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
           repeat (first
               | (exact headIn_of_any (by decide +kernel))
               | apply HeadIn.append))))))

/-- The spelling of the reader port `ln o head 0` begins with `ln0H`. -/
theorem ln0_headIn : HeadIn [ln0H] (labelSpell (.north (.ln true .head ⟨0, by decide⟩))) := by
  unfold ln0H
  ((
      (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          sourceName]
       simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend]
       (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
           repeat (first
               | (exact headIn_of_any (by decide +kernel))
               | apply HeadIn.append))))))

end Tile.Construction.Family.OwnedSplit



end

-- source: Tile.Construction.Family.OwnedFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrameZero

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- The fine heads are the grammar heads `Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`: the
one comparison of the literal list with its grammar. -/
theorem oddHeads_toList : oddHeads.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.oddHeadsL := by
  decide +kernel

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedFrameZero



end

-- source: Tile.Construction.Family.OwnedPresent
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedPresent

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp zm)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads (headIn_of_any)

open Tile.Construction.Family.OwnedStation

open Tile.Construction.Family.OwnedSplit

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

/-- A head list each of whose heads extends a head of `H'` has the smaller namespace. -/
theorem headIn_of_cover {H H' : List String}
    (hc : ∀ h ∈ H, (H'.any fun p => p.toList.isPrefixOf h.toList) = true) {ℓ : String}
    (h : HeadIn H ℓ) : HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  obtain ⟨q, hq, hqp⟩ := List.any_eq_true.mp (hc p hp)
  exact ⟨q, hq, (List.isPrefixOf_iff_prefix.mp hqp).trans hpre⟩

theorem cover_rest_oddL :
    ∀ c ∈ loH.toList :: ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
      (Tile.Construction.Prefix.NorthStationHeads.oddHeadsL.any fun q => q.isPrefixOf c) =
          true := by
  decide +kernel

theorem cover_rest_odd :
    ∀ h ∈ loH :: ln0H :: Hrest,
      (oddHeads.any fun p => p.toList.isPrefixOf h.toList) = true := by
  intro h hh
  have hm : (loH :: ln0H :: Hrest).map String.toList =
      loH.toList :: ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL := by
    rw [List.map_cons, List.map_cons, Hrest_toList]
  obtain ⟨q, hq, hpre⟩ :=
    List.any_eq_true.mp
        (cover_rest_oddL h.toList (Tile.Construction.Prefix.NorthStationHeads.mem_of_map hm hh))
  rw [← oddHeads_toList] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact List.any_eq_true.mpr ⟨p, hp, hpre⟩

/-- **`loH`, `ln0H`, `Hrest` refine `oddHeads`.** -/
theorem headIn_odd_of_rest {ℓ : String} (h : HeadIn (loH :: ln0H :: Hrest) ℓ) :
    HeadIn oddHeads ℓ :=
  headIn_of_cover cover_rest_odd h

theorem fineL_headIn_odd (l : Label) (h : FineL l) : HeadIn oddHeads (labelSpell l) := by
  apply headIn_odd_of_rest
  rcases fine_split l h with ⟨n, rfl⟩ | rfl | h3
  · exact headIn_mono (lo_headIn n) (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact List.mem_cons_self)
  · exact headIn_mono ln0_headIn (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact headIn_mono h3 (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))

/-- **The namespace fact of the odd stations**
(`Tile.Construction.Family.OwnedFrameZero.OddPresents`). -/
theorem oddPresents_proof : OddPresents :=
  fun _ _ _ _ ha _ l hl => fineL_headIn_odd l (station_fine ha hl)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Family.OwnedPresent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OwnedPresent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos xm xp zm) in
open Tile.ATAM.R5Service (Macro Side) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.Owned in
open Tile.Construction.Family.OwnedFrame in
open Tile.Construction.Family.OwnedFrameZero in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedSplit in
open Tile.Construction.Prefix.State (State) in
open Tile.Construction.Prefix.PrefixStructuralReader (Label) in
open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell) in
open Tile.Construction.Prefix.Station (stationPiece) in
open Tile.Construction.Passes.Lift.TypedDriver (typedDriver) in
open Tile.Construction.Model.ServiceInstallLayout (opp) in
theorem solution :
    OddPresents :=
  @Tile.Construction.Family.OwnedPresent.oddPresents_proof
end
