-- Prove2me | solution 1 for Tile.Construction.Orientation.Closure.tile_mem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T06:02:40.669182+00:00
-- url     : https://prove2.me/submissions/9574d1bc-d2dc-4566-91e2-de0507cb2660

import Definitions.hex_f9.hex_83.Def_Tile_Construction_Prefix_PrefixeTypedEven
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_fa.hex_61.Thm_Tile_Construction_Orientation_Prefixe_segment_input_nonblank
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_7b.hex_89.Thm_Tile_Construction_Select_StoreSpelling_spell_bf_of_some
import Theorems.hex_90.hex_c4.Thm_Tile_Construction_Odd_SlotReceiver_stock_valid
import Definitions.hex_e3.hex_0b.Def_Tile_Construction_Orientation_Launch_grp
import Theorems.hex_42.hex_db.Thm_Tile_Construction_Orientation_OrientationCertificate_hin
import Theorems.hex_db.hex_29.Thm_Tile_Construction_Orientation_OrientationCertificate_tile_mem
import Init.Core
import Init.Data.Option.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean.Elab.Tactic.Omega
import Mathlib.Data.String.Basic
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
import Mathlib.Data.List.Basic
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
import Lean
import Mathlib.Data.List.Infix
import Mathlib.Tactic
import Mathlib.Computability.Primrec.List
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Lean.Elab.Tactic
import Init.Control.Id
import Init.Data.Array.Basic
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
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
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Vector.Basic
import Init.Ext
import Init.WFExtrinsicFix
import Mathlib
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.CoeSort
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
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
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Size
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
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Init.Control.StateRef
import Init.Data.Ord.UInt
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.ST
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.TreeMap.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.Nth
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
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

end PortIndex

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

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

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

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : NorthEven g1)
    (h2 : NorthEven g2) : PureE (tile2 d1 (.north g1) d2 (.north g2)) := by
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

/-- A pure tile is even. -/
theorem allEven_of_pure {t : PhysicalTile 3 Label} (ht : PureE t) : AllEven t := by
  intro e l h
  obtain ⟨g, rfl, hg⟩ := ht e l h
  exact hg

/-- The double `downlabel` wrapper of a raw north cell is even. -/
theorem allEven_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureE t) :
    AllEven (wrapNative s t) := by
  intro e l h
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := ht e x hx
    exact hg
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, hg⟩ := ht e l h
    exact hg

theorem raw_pure (s : State) (b : Bool) (role : Role) : PureE (rawTile false s b role) := by
  intro e l h
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl⟩

/-- The patched even reader away from the initial LU cell: no entry route. -/
theorem patched_even (s : State) (b : Bool) (role : Role)
    (hc : ¬ (s = State.head ∧ role = Role.lu)) : AllEven (readerTile false s b role) := by
  intro e l h
  unfold Tile.Construction.Prefix.PrefixStructuralReader.readerTile at h
  split_ifs at h with h1 h2 h3
  · exfalso
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h2
    exact hc h2.1
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := raw_pure s b role e x hx
    exact hg
  · obtain ⟨g, rfl, hg⟩ := raw_pure s b role e l h
    exact hg

/-- The direct even reader (native initial LU, patched elsewhere). -/
theorem reader_even (s : State) (b : Bool) (role : Role) :
    AllEven (Tile.Construction.Prefix.EvenStation.reader s b role) := by
  by_cases hc : s = State.head ∧ role = Role.lu
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_pos hc]
    exact allEven_of_pure (raw_pure s b role)
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_neg hc]
    exact patched_even s b role hc

theorem northRun_pure (s : State) (b : Bool) (i : Fin (northRunCount b (step s b).1)) :
    PureE (northRunTile false s b i) := by
  intro e l h
  simp only [northRunTile, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem rawStore_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ rawStorePiece false s b) : PureE t := by
  have hh : ∀ a ∈ rawStorePiece false s b, PureE a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | exact fun _ he => absurd he List.not_mem_nil
      | (intro i hi; exact northRun_pure s b i)
      | (intro e l hl
         try simp only [startTile, bridgeStartTile, northCornerTile,
           Bool.false_eq_true, ↓reduceIte, tile2] at hl
         split_ifs at hl <;> (((cases hl <;> exact ⟨_, rfl, rfl⟩))))
  exact hh (q, t) hm

theorem storeBridge_pure (s : State) (b : Bool) : PureE (storeBridge false s b).2 := by
  intro e l h
  simp only [storeBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureE t) : PureE (shiftedStoreTile false s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureE t0 := rawStore_pure s b q0 t0 h0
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

theorem nativeStore_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeStoreTile false s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem double_even (s : State) (b : Bool) :
    ∀ m ∈ Tile.Construction.Prefix.EvenStation.doublePiece s b, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : Tile.Construction.Prefix.EvenStation.doubleTile s b i e = some l := h
  unfold Tile.Construction.Prefix.EvenStation.doubleTile at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) : PureE (returnTile false s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    PureE (shiftedReturnTile false s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem returnBridge_pure (s : State) (b : Bool) : PureE (returnBridge false s b).2 := by
  intro e l h
  simp only [returnBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece false s b, PureE m.2 := by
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

theorem nativeReturn_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeReturnTile false s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem loTail_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail false s b) : PureE t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals exact pure_tile2 (by exact rfl) (by exact rfl)

theorem nativeLo_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeLoTile false s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem marker_even (next : State) : ∀ m ∈ markerPiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile false next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem guide_even (next : State) : ∀ m ∈ guidePiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile false next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem firstGuide_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : AllEven t) : AllEven (firstGuideTile false s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem fork_even (s : State) (b : Bool) : AllEven (forkTile false s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem native_even (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b) : AllEven t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r, -, he⟩ := List.mem_map.mp h
    cases he
    exact reader_even s b r
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeStore_even s b q0 (shiftedStore_pure s b _ hm)
  · exact double_even s b _ (mem_ite_nil h)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeReturn_even s b q0 (shiftedReturn_pure s b _ hm)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeLo_even s b q0 (loTail_pure s b q0 t0 hm)

/-- The three label shapes of the repaired even BACKWRITE detour.  The predicate is a variable,
so that the case dispatch compares label terms only and never unfolds a spelling. -/
theorem detour_cases (P : String → Prop) (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : P ℓ := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (have he := Option.some.inj h
       subst he
       first
         | exact hin
         | exact hres
         | exact hedge _)

end Tile.Construction.Prefix.PrefixeTypedEven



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

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem stock_cbpFamily (De Do : Data) :
    (cbpFamily De Do).stock =
      De.stock.image (GlueLift.liftTile fun l => (false, l)) ∪
        Do.elbow.stock.image (GlueLift.liftTile fun l => (true, l)) := by
  simp only [cbpFamily, Tile.Construction.Family.Family.stock_union,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_ofFinset]

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

attribute [local irreducible] stockG

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Family.Select
section

set_option autoImplicit false

namespace Tile.Construction.Family.Select

open Tile.ATAM Tile.Construction.Select.Select

theorem cbp_data (d : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbp d = Tile.Construction.Passes.Cbp.Elbow.cbpFamily
        (evenData d) (oddData d) := by
  fin_cases d <;> rfl

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock ↔
      t ∈ Tile.Construction.Prefix.EvenStation.family.stock ∨
      t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Prefix.PrefixeTypedFamily



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem stemmed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : StemC pc) :
    Stemmed p := by
  subst hp
  unfold Stemmed
  rw [String.toList_ofList]
  exact h

/-- `Stemmed` is stable under appending. -/
theorem Stemmed.append {ℓ : String} (h : Stemmed ℓ) (x : String) : Stemmed (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  refine ⟨p, hp, hpre.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem closed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : ClosedC pc) :
    Closed p := by
  subst hp
  unfold Closed
  rw [String.toList_ofList]
  exact h

/-- A closed right factor closes the concatenation. -/
theorem Closed.of_append (a : String) {b : String} (h : Closed b) : Closed (a ++ b) := by
  unfold Closed at h ⊢
  have hb : b.toList ≠ [] := by
    intro h0
    rw [h0] at h
    cases h
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]
  exact h

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- **Every Q6SER state name begins with `Q6SER.`** (one case per state constructor). -/
theorem q6ser_name_stem (s : Tile.Construction.Prefix.State.State) :
    ∃ r, Tile.Construction.Prefix.State.sourceName s = "Q6SER." ++ r := by
  have key : ("Q6SER." : String).toList <+: (Tile.Construction.Prefix.State.sourceName
      s).toList := by
    cases s <;>
      simp only [Tile.Construction.Prefix.State.sourceName, ← String.append_assoc,
          String.reduceAppend] <;>
      repeat (first
        | (decide)
        | apply prefix_append_str)
  obtain ⟨t, ht⟩ := key
  refine ⟨String.ofList t, ?_⟩
  calc Tile.Construction.Prefix.State.sourceName s
        = String.ofList (Tile.Construction.Prefix.State.sourceName s).toList :=
            (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

/-- **Every Q6SER typed label of the even station grammar is shaped.**  The parity hypothesis
`EvenL` is used at the LO role only, whose stem runs to the state-name root. -/
theorem labelSpell_shaped (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (h : Tile.Construction.Prefix.PrefixeTypedEven.EvenL l) :
    Shaped (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north g =>
    cases g with
    | lo p s n =>
      replace h : p = false := h
      subst h
      obtain ⟨r, hr⟩ := q6ser_name_stem s
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase, Tile.Construction.Prefix.Spelling.stateSpell,
        Tile.Construction.Prefix.Spelling.paritySpell]
      simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
        String.reduceAppend]
      ((
          (try simp only [← String.append_assoc, String.reduceAppend]
           refine ⟨?_, ?_⟩
           · repeat (first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | apply Stemmed.append)
           · first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                              exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                  (by decide +kernel)))))))
    | _ =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.northPortSpell,
          Tile.Construction.Prefix.Spelling.northBase]
      ((
          (try simp only [← String.append_assoc, String.reduceAppend]
           refine ⟨?_, ?_⟩
           · repeat (first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | apply Stemmed.append)
           · first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                              exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                  (by decide +kernel)))))))
  | guide p s port =>
    cases port <;>
      (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.guidePortSpell]
       ((
           (try simp only [← String.append_assoc, String.reduceAppend]
            refine ⟨?_, ?_⟩
            · repeat (first
                | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                      exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                          (by decide +kernel)))
                | apply Stemmed.append)
            · first
                | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                      exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                          (by decide +kernel)))
                | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                               exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                   (by decide +kernel))))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))

/-- The even spelling differs from `labelSpell` at the two private BACKWRITE ports only. -/
theorem evenSpell_shaped (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (h : Tile.Construction.Prefix.PrefixeTypedEven.EvenL l) :
    Shaped (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn =>
    show Shaped "c43-r1-Q6SER[backwrite,e,in]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  case backwriteResume =>
    show Shaped "c43-r1-Q6SER[backwrite,e,resume]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  all_goals exact labelSpell_shaped _ h

theorem backwriteEdge_shaped (i : Nat) : Shaped (Tile.Construction.Prefix.EvenStation.backwriteEdge
    i) := by
  show Shaped ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  ((
      (try simp only [← String.append_assoc, String.reduceAppend]
       refine ⟨?_, ?_⟩
       · repeat (first
           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                 exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                     (by decide +kernel)))
           | apply Stemmed.append)
       · first
           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                 exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                     (by decide +kernel)))
           | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                          exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                              (by decide +kernel)))))))

/-- The spelled faces of an even typed tile are shaped. -/
theorem spellTile_shaped {t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label}
    (ht : Tile.Construction.Prefix.PrefixeTypedEven.AllEven t) (e : Direction 3) (ℓ : String)
    (h : Tile.Construction.Prefix.EvenStation.spellTile t e = some ℓ) : Shaped ℓ := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_shaped l (ht e l hl)

/-- **Every face label of an even station piece is shaped.**  The station spells its typed
tiles by `evenSpell` (all of them even, by the generator walk of
`Tile.Construction.Prefix.PrefixeTypedEven`), and the repaired BACKWRITE detour by three direct
literals. -/
theorem stationPiece_shaped (s : Tile.Construction.Prefix.State.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s
        b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : Shaped ℓ := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_shaped ?_ e ℓ h
    rcases List.mem_append.mp hsource with hn | hn
    · exact Tile.Construction.Prefix.PrefixeTypedEven.native_even s b q0 t0 hn
    · exact Tile.Construction.Prefix.PrefixeTypedEven.marker_even _ _
        (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hn)
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases Shaped
        (evenSpell_shaped .backwriteIn trivial)
      (evenSpell_shaped .backwriteResume trivial) backwriteEdge_shaped i e ℓ h
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_shaped ?_ e ℓ h
    rcases List.mem_append.mp hsource with hg | hf
    · unfold Tile.Construction.Prefix.Station.patchedGuidePiece at hg
      obtain ⟨⟨q1, t1⟩, hm1, he⟩ := List.mem_map.mp hg
      cases he
      exact Tile.Construction.Prefix.PrefixeTypedEven.firstGuide_even s b _
          (Tile.Construction.Prefix.PrefixeTypedEven.guide_even _ _ hm1)
    · rw [List.mem_singleton] at hf
      cases hf
      exact Tile.Construction.Prefix.PrefixeTypedEven.fork_even s b

/-- **Every face label of the typed even station family is shaped.** -/
theorem station_shaped (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) : Shaped ℓ := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_shaped i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_ne_rbracket {j : Fin 4} (hj : j ≠ 0) : digit j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_ne_zero {j : Fin 4} (hj : j ≠ 0) : digit j ≠ '0' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

/-- **A closed source label framed in any frame never equals a non-closed source label framed
in a nonzero frame.** -/
theorem label_ne_of_closed {j j' : Fin 4} (hj' : j' ≠ 0) {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' ≠ some ']') : label j ℓ ≠ label j' ℓ' := by
  intro h
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj : j = 0
  · subst hj
    rw [Tile.Construction.Frames.Frozen.label_zero] at h
    have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
    exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
  · have h1 : some (digit j) = some (digit j') := by
      rw [← lastChar_label hj, ← lastChar_label hj', h]
    have hjj := digit_injective hj hj' (Option.some.inj h1)
    subst hjj
    have hℓℓ := Tile.Construction.Frames.Frozen.label_injective j h
    subst hℓℓ
    exact hℓ' hℓ0

/-- A closed source label framed in any frame never equals a `0`-terminated source label framed
in any frame. -/
theorem label_ne_of_closed_zero {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' = some '0') : label j ℓ ≠ label j' ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero]
    intro h
    by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      subst h
      exact absurd (hℓ0.symm.trans hℓ') (by decide)
    · have h1 : lastChar (label j ℓ) = some '0' := by rw [h, hℓ']
      rw [lastChar_label hj] at h1
      exact digit_ne_zero hj (Option.some.inj h1)
  · exact label_ne_of_closed hj' hℓ (by rw [hℓ']; decide)

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (oldFork seamLabel outputDir Delete6)

open Tile.Construction.FrameZero.ApexSeamRepair (seamFork seamRepairAll)

open Tile.Construction.Frames.Frozen (label suffix tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

theorem tile_turn (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turn j e) = (t e).map (label j) := by
  change (t ((turn j).symm (turn j e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem mem_installed_iff (F : Tile.Construction.Family.Family String) (x : PhysicalTile 3 String) :
    x ∈ (installed F).stock ↔ ∃ y ∈ F.stock, seamRepairAll y = x := by
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- The output face of an old fork carries the framed side-zero reset-terminal label. -/
theorem oldFork_output (j : Fin 4) (p : Bool) :
    oldFork j p (outputDir j) = some (label j (sideZeroLabel p)) := by
  unfold oldFork outputDir
  rw [tile_turn]
  rfl

theorem lastChar_sideZero (p : Bool) : lastChar (sideZeroLabel p) = some '0' := by
  rw [lastChar_append _ (by decide)]
  rfl

end Tile.Construction.FrameZero.ProbeTailOwnFibre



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

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ entsT p b w, inOK p b en = true ∧ ∀ e, FaceF (entsT p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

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

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

theorem not_cover_of_three {α : Type} (t : PhysicalTile 3 α)
    (h3 : ThreePorts t) : ¬ PortCover t := by
  rintro ⟨u,v,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h3
  rcases h a ha with hau | hav <;>
    rcases h b hb with hbu | hbv <;>
    rcases h c hc with hcu | hcv <;> simp_all

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

theorem three_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : ThreePorts t) : ThreePorts (GlueLift.liftTile f t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,(map_ne_none f _).mpr ha,
    (map_ne_none f _).mpr hb,(map_ne_none f _).mpr hc⟩

theorem three_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : ThreePorts t) :
    ThreePorts (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  refine ⟨π a,π b,π c,fun h => hab (π.injective h),
    fun h => hac (π.injective h),fun h => hbc (π.injective h),?_,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using ha
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hb
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hc

/-- The three source fork ports are distinct for every symbolic parity. -/
theorem nativeFork_three (p : Bool) : ThreePorts (Tile.Construction.Race.Race55Source.nativeTile
    (.fork p)) := by
  refine ⟨Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Tile.Construction.Race.Race55Source.nativeTile,
      Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp]

theorem sideZeroFork_three (t : PhysicalTile 3 String) (h : ThreePorts t) :
    ThreePorts (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have hs (d : Direction 3) : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d ≠ none ↔
      t d ≠ none := by
    by_cases hd : d = yp <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,hd,
        map_ne_none]
  exact ⟨a,b,c,hab,hac,hbc,(hs a).mpr ha,(hs b).mpr hb,(hs c).mpr hc⟩

/-- All actual P5-deleted fork functions retain three ports after framing. -/
theorem oldFork_three (j : Fin 4) (p : Bool) :
    ThreePorts (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  apply three_image
  apply sideZeroFork_three
  apply three_lift
  exact nativeFork_three p

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Probe.TailOwnPlatform
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailOwnPlatform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zp)

open Tile.Construction.FrameZero.ApexSeamRepair (seamRepairAll)

open Tile.Construction.Frames.Frozen (label tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnBase

theorem q6e_stock (j' : Fin 4) :
    (Inv.family (.q6e j')).stock = Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock.image
        (tile j') := by
  change
      (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase).stock = _
  exact Tile.Construction.Frames.Frozen.stock_family _ _

end Tile.Construction.Probe.TailOwnPlatform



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

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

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

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

theorem liftTile_comp {A B C : Type} (g : B → C) (h : A → B) (s : PhysicalTile 3 A) :
    GlueLift.liftTile g (GlueLift.liftTile h s) = GlueLift.liftTile (g ∘ h) s := by
  funext d; simp [GlueLift.liftTile, Option.map_map]

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



end

-- source: Tile.Construction.Orientation.SelectOccurrence
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOccurrence

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

namespace Occurrence

variable {D : Data}

theorem slot_mem (o : Occurrence D) : o.slot ∈ D.slots o.row.b o.row.bp :=
  List.mem_of_getElem? o.slot_at

theorem source_mem (o : Occurrence D) : o.sourceTile ∈ D.stock :=
  D.tile_mem_stock o.row o.row_mem o.slot o.slot_mem

/-- The predecessor accessor has no default at a noninitial occurrence. -/
theorem previous_at (o : Occurrence D) (h : o.index ≠ 0) :
    (D.slots o.row.b o.row.bp)[o.index - 1]? = some o.previous := by
  have hi : o.index - 1 < (D.slots o.row.b o.row.bp).length := by
    have := o.index_lt
    omega
  simp only [previous, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem sourcePred_zero (o : Occurrence D) (h : o.index = 0) :
    o.sourcePred = zm := by
  simp only [sourcePred, h, if_pos]

end Occurrence

namespace EvenOccurrence

variable {k : Fin 4}

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence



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

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

/-- The receiving face of an entry carries a label. -/
theorem in_some (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) : (strTile p s b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesT p b (written s b)).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Tower.StarTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Tower.StarTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

/-- Rendering keeps every character of the untagged string. -/
theorem render_char (s : String) (t : Fin 4) (n : Nat) (c : Char)
    (h : s.toList[n]? = some c) : (Tile.Construction.Family.F0DelayTagged.render
        (s, t)).toList[n]? = some c := by
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact char_append _ _ n c (char_append _ _ n c h)

theorem resetStart_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [String.append_assoc]
  exact char_append _ _ 7 'r' (by decide)

theorem gateBase_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
  simp only [String.append_assoc]
  exact char_append _ _ 7 'n' (by decide)

end Tile.Construction.Tower.StarTransfer



end

-- source: Tile.Construction.Tower.EAvoid
section

set_option autoImplicit false

namespace Tile.Construction.Tower.EAvoid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Tower.StarTransfer

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem DelayHead.r {s : String} (h : s.toList[7]? = some 'r') : DelayHead s :=
  Or.inr (Or.inl h)

theorem DelayHead.e {s : String} (h : s.toList[7]? = some 'e') : DelayHead s :=
  Or.inr (Or.inr (Or.inl h))

theorem DelayHead.g {s : String} (h : s.toList[7]? = some 'g') : DelayHead s :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem DelayHead.n {s : String} (h : s.toList[7]? = some 'n') : DelayHead s :=
  Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem north_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port).toList[7]? = some 'n' := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.spell
  cases port <;>
    (unfold Tile.Construction.Passes.Delay.NorthSpelling.portSpell
     try unfold Tile.Construction.Passes.Delay.NorthSpelling.northBase
     simp only [String.append_assoc]
     exact char_append _ _ 7 'n' (by decide))

theorem guide_head (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (next : Tile.Construction.Passes.Delay.Control.DState)
        (port : Tile.Construction.Passes.Delay.Core.GuidePort) :
    (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell μ p next port).toList[7]? =
        some 'g' ∨
      (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell μ p next port).toList[7]? =
          some 'e' := by
  cases port with
  | entrance =>
    left
    unfold Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'g' (by decide)
  | edge i =>
    right
    unfold Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'e' (by decide)
  | fork =>
    left
    unfold Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'g' (by decide)

theorem west_head (g : Tile.Construction.Passes.Delay.West.WestLabel) :
    (Tile.Construction.Passes.Delay.WestSpelling.spell g).toList[7]? = some 'r' ∨
      (Tile.Construction.Passes.Delay.WestSpelling.spell g).toList[7]? = some 'e' := by
  obtain ⟨mode, parity, key, port⟩ := g
  cases port with
  | entrance =>
    left
    unfold Tile.Construction.Passes.Delay.WestSpelling.spell
        Tile.Construction.Passes.Delay.WestSpelling.portSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'r' (by decide)
  | edge i =>
    right
    unfold Tile.Construction.Passes.Delay.WestSpelling.spell
        Tile.Construction.Passes.Delay.WestSpelling.portSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'e' (by decide)
  | arrive =>
    left
    unfold Tile.Construction.Passes.Delay.WestSpelling.spell
        Tile.Construction.Passes.Delay.WestSpelling.portSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'r' (by decide)

theorem route_head (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) (port :
        Tile.Construction.Passes.Delay.Core.RoutePort) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k port).toList[7]? = some 'r' ∨
      (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k port).toList[7]? = some 'e' := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
  cases port <;>
    (unfold Tile.Construction.Passes.Delay.Spelling.routePortSpell; simp only
        [String.append_assoc]) <;>
    first
      | exact Or.inl (char_append _ _ 7 'r' (by decide))
      | exact Or.inr (char_append _ _ 7 'e' (by decide))

theorem excursion_char :
    ("UNUSED-EXCURSION-LABEL" : String).toList[0]? = some 'U' := by decide

/-- **Every tagged DELAY spelling has a DELAY head.** -/
theorem taggedSpell_head (l : Tile.Construction.Passes.Delay.Core.Label) :
    DelayHead (Tile.Construction.Family.F0DelayTagged.taggedSpell l).1 := by
  cases l with
  | north μ port => exact DelayHead.n (north_char μ port)
  | guide μ p next port =>
    rcases guide_head μ p next port with h | h
    · exact DelayHead.g h
    · exact DelayHead.e h
  | excursion μ p k port => exact Or.inl excursion_char
  | resetStart μ p token => exact DelayHead.r (resetStart_char μ p token)
  | west g =>
    rcases west_head g with h | h
    · exact DelayHead.r h
    · exact DelayHead.e h
  | route μ p k port =>
    rcases route_head μ p k port with h | h
    · exact DelayHead.r h
    · exact DelayHead.e h
  | gate μ p => exact DelayHead.n (gateBase_char μ p)

/-- Rendering a rotated tagged label keeps the head. -/
theorem render_head (j : Fin 4) (x : String × Fin 4) (h : DelayHead x.1) :
    DelayHead (Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j x)) := by
  have hc : ∀ n c, x.1.toList[n]? = some c →
      (Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
          String).rotLabel j x)).toList[n]? =
        some c := fun n c hn => render_char x.1 (x.2 + j) n c hn
  rcases h with h | h | h | h | h
  · exact Or.inl (hc 0 'U' h)
  · exact DelayHead.r (hc 7 'r' h)
  · exact DelayHead.e (hc 7 'e' h)
  · exact DelayHead.g (hc 7 'g' h)
  · exact DelayHead.n (hc 7 'n' h)

/-- **Every face label of a deleted tile has a DELAY head.** -/
theorem E_label_head (u : PhysicalTile 3 String) (hu : u ∈ E) (e : Direction 3) (g : String)
    (h : u e = some g) : DelayHead g := by
  obtain ⟨a, j, i, rfl⟩ := (mem_E_iff u).mp hu
  rw [oldTile, renderTile_face] at h
  obtain ⟨raw, hraw, hspell⟩ := Option.map_eq_some_iff.mp h
  rw [GlueLift.liftTile_apply] at hraw
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp hraw
  rw [← hspell]
  exact render_head j _ (taggedSpell_head l)

end Tile.Construction.Tower.EAvoid



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem recvR_of_inPort (r : Role) : recvR (inPort r) = .role r := by
  cases r with
  | tailRest i => rfl
  | tailFork => rfl
  | lower ph i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | west i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | middleFork => rfl
  | head i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega

theorem role_in (p : Parity) (k : Key) (r : Role) :
    roleTile p k r (inR r) = some (portSpell p k (inPort r)) := by
  have h := Tile.Construction.Passes.Out.BtermLiftJ.recv_face (inPort r)
  rw [recvR_of_inPort] at h
  simp only [roleTile, relabel, inR]
  change (sourceFaces r (inDir (inPort r))).map (portSpell p k) = _
  rw [show sourceFaces r (inDir (inPort r)) = some (inPort r) from h]
  rfl

theorem tail0_ym (p : Parity) (k : Key) :
    tail0Tile p k ym = some (Tile.Construction.Travel.TrvRoute.resetStart p k) := rfl

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Orientation.Retention
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Retention

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E

/-- Any source tile with closed labels excludes every framed DELAY boundary
query after a frozen frame. The statement is facewise and stock-independent. -/
theorem query_ne_frozen_closed (tile : PhysicalTile 3 String)
    (closed : ∀ (e : Direction 3) (label : String),
      tile e = some label → Tile.Construction.Labels.SourceLabelGrammar.Closed label)
    (turn : Fin 4) (query : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query)
        (frame : Fin 4)
    (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile turn tile e ≠
      some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery query frame) := by
  intro h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨label,hlabel,heq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨stem,mode,hmode⟩ := Tile.Construction.Passes.Delay.DepositProbeTailBoundary.query_mode
      query
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed stem mode label
    (closed _ label hlabel) frame turn
    (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,hmode,
      Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using heq.symm)

/-- The deleted set's mandatory excursion face rules out a closed-label source.
This is E exclusion, rather than an assumption about family disjointness. -/
theorem frozen_closed_not_E (tile : PhysicalTile 3 String)
    (closed : ∀ (e : Direction 3) (label : String),
      tile e = some label → Tile.Construction.Labels.SourceLabelGrammar.Closed label)
    (turn : Fin 4) :
    Tile.Construction.Frames.Frozen.tile turn tile ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro hdeleted
  obtain ⟨e,mode,parity,phase,bit,first,final,index,frame,hface⟩ :=
    Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ hdeleted
  exact query_ne_frozen_closed tile closed turn
    (.excursion mode parity phase bit first final index) frame e hface

end Tile.Construction.Orientation.Retention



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

end

end Tile.Construction.Tower.PredCell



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

theorem cbp_not_E (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) : tile ∉ E := by
  intro hE
  obtain ⟨e, mode, parity, phase, bit, first, final, index, frame, hface⟩ :=
    Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx tile hE
  exact cbp_query_ne k tile ht e
    (.excursion mode parity phase bit first final index) frame hface

end Tile.Construction.Orientation.SelectHeader



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem kchain_get : ∀ (l : List Slot), KChain l →
    ∀ (i : Nat) (h : i + 1 < l.length), KLink (l[i]'(by omega)) (l[i + 1]'h)
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | x :: y :: rest, hc, i, h => by
    have hc' : KLink x y ∧ KChain (y :: rest) := hc
    cases i with
    | zero => exact hc'.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact kchain_get (y :: rest) hc'.2 i (by simp only [List.length_cons] at h ⊢; omega)

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

end Tile.Construction.Passes.Cbp.StationLinks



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

end

end Tile.Construction.Orientation.Origin



end

-- source: Tile.Construction.Prefix.EvenRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

theorem cell_eq (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    cell s b k = (route s b)[k] := by
  unfold cell
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem mem_family_iff (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ) (hj : j < (route s b).length),
      ((route s b)[j]).2 = x := by
  change x ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  constructor
  · rintro ⟨⟨⟨s, b⟩, j⟩, rfl⟩
    exact ⟨s, b, j.val, j.isLt, rfl⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨⟨⟨s, b⟩, ⟨j, hj⟩⟩, rfl⟩

theorem mem_family_iff_cell (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ), j < (route s b).length ∧
      (cell s b j).2 = x := by
  rw [mem_family_iff]
  constructor
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩

theorem cell_mem (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    (cell s b k).2 ∈ family.stock :=
  (mem_family_iff_cell _).mpr ⟨s, b, k, hk, rfl⟩

end Tile.Construction.Prefix.EvenRoute



end

-- source: Tile.Construction.Prefix.EvenStationOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn Sep Inv InstInv)

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Prefix.EvenStationHeads

open Tile.Construction.Prefix.EvenStationForeign

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- **A framed tile all of whose labels are closed is not an old fork**: the old fork presents
the side-zero label (last character `0`) on its output face. -/
theorem not_delete6_of_closed (j : Fin 4) (y : PhysicalTile 3 String)
    (hy : ∀ d m, y d = some m → Tile.Construction.Prefix.EvenSourceLabels.Closed m) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Frames.Frozen.tile j y) := by
  intro hd
  obtain ⟨j', p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have h := Tile.Construction.FrameZero.ProbeTailOwnFibre.oldFork_output j' p
  rw [← he, Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  exact Tile.Construction.Family.ProbeTailOwnStrings.label_ne_of_closed_zero (hy _ _ hm)
    (Tile.Construction.FrameZero.ProbeTailOwnFibre.lastChar_sideZero p) hml

theorem seam_fixed (j : Fin 4) (y : PhysicalTile 3 String)
    (hy : ∀ d m, y d = some m → Tile.Construction.Prefix.EvenSourceLabels.Closed m) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j y) = Tile.Construction.Frames.Frozen.tile j y :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _
      (not_delete6_of_closed j y hy)

/-- A framed even station tile is installed (the seam repair fixes it). -/
theorem station_mem_U5 (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) :
    Tile.Construction.Frames.Frozen.tile turn t ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.q6e turn, ?_⟩
  show Tile.Construction.Frames.Frozen.tile turn t ∈
    (Tile.Construction.FrameZero.ProbeTailOwnFibre.installed (Inv.family (.q6e turn))).stock
  refine (Tile.Construction.FrameZero.ProbeTailOwnFibre.mem_installed_iff _ _).mpr
      ⟨Tile.Construction.Frames.Frozen.tile turn t, ?_, ?_⟩
  · rw [Tile.Construction.Probe.TailOwnPlatform.q6e_stock]
    exact Finset.mem_image_of_mem _ ((Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock
        t).mpr (Or.inl ht))
  · exact seam_fixed turn t (fun d m hm => (Tile.Construction.Prefix.EvenSourceLabels.station_shaped
                                              t ht d m hm).2)

end Tile.Construction.Prefix.EvenStationOwnership



end

-- source: Tile.Construction.Orientation.SelectOddExtras
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOddExtras

open Tile.ATAM Tile.Geometry

open Tile.Checker.CBPDescriptor (Template)

open Tile.Construction.Select.StoreSpelling (NoB NoByte)

open Tile.Construction.Select.Select (PTile Label xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index spell stem keyName)

open Tile.Construction.Orientation.SelectExtras (keyCode)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

attribute [local irreducible] Tile.Construction.Select.Select.Data.stock
    Tile.Construction.Select.Select.Data.rows

/-- Exact projection of the installed extras. The elbow transformation
leaves this field unchanged by definition. -/
theorem extras_eq (k : Fin 4) :
    (Tile.Construction.Family.Select.oddData k).extras =
      [sourceBlank, sourceHead .align, sourceHead .pace,
        sourceHead .fup, sourceHead .bterm] := by
  fin_cases k <;> rfl

theorem source_input (key : Key) :
    sourceHead key ym = some (42, [keyCode key]) := rfl

theorem source_support (key : Key) (e : Direction 3)
    (hne : sourceHead key e ≠ none) : e = ym ∨ e = zp := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [sourceHead, Tile.Construction.Select.Select.mk, xm, xp, ym, yp, zm, zp]

end Tile.Construction.Orientation.SelectOddExtras



end

-- source: Tile.Construction.Prefix.EvenReaderReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenReaderRoute

open Tile.Construction.Prefix.EvenReaderGeometry

open Tile.Construction.Prefix.EvenStoreStart (saKey startPort)

open Tile.Construction.Prefix.Spelling (northPortSpell)

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Every source occurrence used here is retained in the actual repaired U*.
The proof uses closed-label E exclusion; no physical stock is enumerated. -/
theorem station_cell_member_star (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (route s b).length) :
    Tile.Construction.Frames.Frozen.tile turn (cell s b i).2 ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hm := cell_mem s b i hi
  refine Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _
    (Tile.Construction.Prefix.EvenStationOwnership.station_mem_U5 turn _ hm) ?_
  apply Tile.Construction.Orientation.Retention.frozen_closed_not_E
  intro d label hf
  exact (Tile.Construction.Prefix.EvenSourceLabels.station_shaped _ hm d label hf).2

end Tile.Construction.Prefix.EvenReaderReceivers



end

-- source: Tile.Construction.Orientation.OriginGate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OriginGate

open Tile.ATAM Tile.Geometry Tile.Checker Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Row Slot Label PTile Data Mode Kind evalSel)

open Tile.Construction.Family.SelectKeyedRoute (xm xp ym yp zm zp)

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem input_face (j : Fin 4) : tile j (input j)=some
    (Tile.Construction.Family.OriginE.frameLabel j (Tile.Construction.Family.OriginE.tag
        "c43-r1-RET:ret[D,gate]")) := by
  fin_cases j <;> rfl

theorem support (j : Fin 4) (e : Direction 3) (h : tile j e≠none) :
    e=input j ∨ e=zp := by
  revert e
  fin_cases j <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

theorem hin (j : Fin 4) : (tile j (input j)).isSome=true := by rw [input_face];rfl

theorem member_U0 (j : Fin 4) : tile j∈Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.originGate j,?_⟩
  change Tile.Construction.Family.OriginE.gateTile j∈(Tile.Construction.Family.OriginE.gate j).stock
  simp only [Tile.Construction.Family.OriginE.gate,Tile.Construction.Family.Family.stock_ofList,
      List.mem_toFinset,List.mem_singleton]

theorem not_delete6 (j : Fin 4) : ¬Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
    (tile j) := by
  intro hd
  obtain ⟨k,p,_,he⟩:=(Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have cover : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (tile j):=⟨input j,zp,support j⟩
  rw [he] at cover
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three k p) cover

theorem not_E (j : Fin 4) : tile j∉Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro he
  have h:=Tile.Construction.Tower.EAvoid.E_label_head (tile j) he (input j) _ (input_face j)
  have chars:=Tile.Construction.Orientation.Origin.wns_chars
    (Tile.Construction.Orientation.Origin.wns_frame j "c43-r1-RET:ret[D,gate]")
  rcases h with h | h | h | h | h
  all_goals first
    | (rw [chars.1] at h;cases h)
    | (rw [chars.2] at h;cases h)

theorem member_star (j : Fin 4) : tile j∈starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star
  · exact (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
      (Or.inl ⟨member_U0 j,not_delete6 j⟩)
  · exact not_E j

end Tile.Construction.Orientation.OriginGate

#print sig Tile.Construction.Orientation.OriginGate.member_star



end

-- source: Tile.Construction.Orientation.Oddsel
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Oddsel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Select.Select.Data (occList)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk)

open Tile.Construction.Orientation.SelectOccurrence (Occurrence)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

noncomputable section

namespace Transport

open Tile.Construction.Odd.CbpRegistration.Elbow

open Tile.Construction.Passes.Cbp.StationLinks

theorem chain_pair (l : List Slot) (hc : KChain l)
    (j : Nat) (x y : Slot) (hx : l[j]? = some x) (hy : l[j + 1]? = some y) :
    KLink x y := by
  obtain ⟨hxlt, hxeq⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hylt, hyeq⟩ := List.getElem?_eq_some_iff.mp hy
  have hh := kchain_get l hc j hylt
  simpa only [hxeq, hyeq] using hh

theorem preceding_link {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index ≠ 0) : KLink o.previous o.slot := by
  have hnext : (D.slots o.row.b o.row.bp)[o.index - 1 + 1]? = some o.slot := by
    have heq : o.index - 1 + 1 = o.index := by omega
    simpa only [heq] using o.slot_at
  exact chain_pair _ (G.chain o.row.b o.row.bp)
    (o.index - 1) o.previous o.slot (o.previous_at hi) hnext

theorem input_zero {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index = 0) :
    o.sourceTile o.sourcePred = some (D.launchClass, [o.row.s]) := by
  obtain ⟨x, hx, _, hf⟩ := G.head o.row.b o.row.bp
  have ho : (D.slots o.row.b o.row.bp).head? = some o.slot := by
    rw [List.head?_eq_getElem?]
    simpa only [hi] using o.slot_at
  have hxs : x = o.slot := Option.some.inj (hx.symm.trans ho)
  subst x
  rw [o.sourcePred_zero hi]
  change (o.slot.2.1.face zm).map
    (fun f => (f.1, f.2.map (evalSel D.keyOf o.row))) = _
  rw [hf]
  rfl

theorem input_exists {D : Data} (G : Good D) (o : Occurrence D) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l := by
  by_cases hi : o.index = 0
  · exact ⟨_, input_zero G o hi⟩
  · obtain ⟨e, he, F, _, hf⟩ := preceding_link G o hi
    have hd := Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
      o.previous.1 o.slot.1 e he
    have hp : o.sourcePred = e.opposite := by
      simp only [Occurrence.sourcePred, if_neg hi, hd]
    refine ⟨(F.1, F.2.map (evalSel D.keyOf o.row)), ?_⟩
    rw [hp]
    change (o.slot.2.1.face e.opposite).map _ = _
    rw [hf]
    rfl

theorem new_good (k : Fin 4) : Good (Tile.Construction.Family.Select.oddData k).elbow :=
  good_elbow (odd_wf k)

end Transport

namespace OddOccurrence

variable {k : Fin 4}

theorem input_face (o : OddOccurrence k) :
    o.tile o.pred = (o.sourceTile o.sourcePred).map
      (fun l =>
          Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  unfold tile pred renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Labels.SelExhaustion.σk_symm]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem input_of_source (o : OddOccurrence k) (l : Label)
    (hl : o.sourceTile o.sourcePred = some l) :
    o.tile o.pred = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  rw [o.input_face, hl]
  rfl

theorem source_input_exists (o : OddOccurrence k) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l :=
  Transport.input_exists (Transport.new_good k) o

theorem input_exists (o : OddOccurrence k) :
    ∃ l : String, o.tile o.pred = some l := by
  obtain ⟨l, hl⟩ := o.source_input_exists
  exact ⟨_, o.input_of_source l hl⟩

theorem owning (o : OddOccurrence k) :
    o.tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock := by
  have htag : GlueLift.liftTile (fun l : Label => (true, l)) o.sourceTile ∈
      (Tile.Construction.Passes.Cbp.Elbow.cbp k).stock := by
    rw [Tile.Construction.Family.Select.cbp_data,
        Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, o.source_mem, rfl⟩)
  rw [Tile.Construction.Family.Select.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell k)
    (GlueLift.liftTile (fun l : Label => (true, l)) o.sourceTile), ?_, ?_⟩
  · change _ ∈ ((Tile.Construction.Family.Select.stationStringFamily k).union
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily k)).stock
    rw [Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Family.Select.stationStringFamily,
        Tile.Construction.Family.Family.stock_lift]
    exact Finset.mem_image.mpr ⟨_, htag, rfl⟩
  · rw [Tile.Construction.Labels.SelExhaustion.liftTile_comp]
    rfl

theorem label_digit (o : OddOccurrence k) (d : Direction 3) (l : Label)
    (hl : o.sourceTile d = some l) :
    Tile.Construction.Labels.SelExhaustion.DigitBF k
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  obtain ⟨⟨entry, ht⟩, v, hv⟩ :=
    Tile.Construction.Odd.SlotReceiver.stock_valid k o.sourceTile o.source_mem d l hl
  obtain ⟨rest, he⟩ := Tile.Construction.Select.StoreSpelling.spell_bf_of_some true k l entry ht v
      hv
  have hd : Tile.Construction.Labels.SelExhaustion.DigitBF k
      (Tile.Construction.Family.SelectSpelling.spell k (true, l)) :=
    ⟨rest, he⟩
  exact hd.append _

theorem member_star (o : OddOccurrence k) : o.tile ∈ starInventory.stock := by
  obtain ⟨l, hl⟩ := o.source_input_exists
  have hf := o.input_of_source l hl
  have hb := (o.label_digit o.sourcePred l hl).BFNs
  have original : o.tile ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.cbp k, o.owning⟩
  have retained : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 o.tile := by
    intro hdel
    obtain ⟨j, parity, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdel
    rw [he] at hf
    exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j parity _ _ hf hb
  have seam : o.tile ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
    (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
      (Or.inl ⟨original, retained⟩)
  exact Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ seam
    (Tile.Construction.Orientation.SelectHeader.cbp_not_E k o.tile o.owning)

end OddOccurrence

namespace OddSupport

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

end OddSupport

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OddHead

open Tile.Construction.Orientation.SelectOddExtras (sourceHead sourceBlank source_input source_support)

open Tile.Construction.Family.SelectKeyedRoute (Key)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover not_cover_of_three oldFork_three)

open Tile.Construction.Orientation.SelectHeader (cbp_not_E)

theorem rendered_face (k : Fin 4) (v : Tile.Construction.Select.Select.PTile)
    (d : Direction 3) :
    renderSelect k true v (σk k d) =
      (v d).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem input_face (k : Fin 4) (key : Key) :
    tile k key (pred k) = some (inputLabel k key) := by
  rw [tile, pred, rendered_face, source_input] <;> rfl

theorem support (k : Fin 4) (key : Key) (e : Direction 3)
    (hne : tile k key e ≠ none) : e = pred k ∨ e = output k := by
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  let d := perm.symm e
  have he : σk k d = e := Equiv.apply_symm_apply perm e
  have hs : sourceHead key d ≠ none := by
    intro hblank
    apply hne
    rw [← he, tile, rendered_face, hblank] <;> rfl
  rcases source_support key d hs with hi | ho
  · exact Or.inl (he.symm.trans (congrArg (σk k) hi))
  · exact Or.inr (he.symm.trans (congrArg (σk k) ho))

theorem source_mem (k : Fin 4) (key : Key) :
    sourceHead key ∈ (Tile.Construction.Family.Select.oddData k).elbow.stock := by
  apply ((Tile.Construction.Family.Select.oddData k).elbow.mem_stock _).mpr
  apply Or.inr
  change sourceHead key ∈ (Tile.Construction.Family.Select.oddData k).extras
  rw [Tile.Construction.Orientation.SelectOddExtras.extras_eq]
  cases key <;> simp

theorem owning (k : Fin 4) (key : Key) :
    tile k key ∈ (Tile.Construction.Family.Select.physicalFamily k).stock := by
  have htag : GlueLift.liftTile (fun l => (true, l)) (sourceHead key) ∈
      (Tile.Construction.Passes.Cbp.Elbow.cbp k).stock := by
    rw [Tile.Construction.Family.Select.cbp_data,
        Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨sourceHead key, source_mem k key, rfl⟩)
  rw [Tile.Construction.Family.Select.stock_physicalFamily]
  refine Finset.mem_image.mpr
    ⟨GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell k)
      (GlueLift.liftTile (fun l => (true, l)) (sourceHead key)), ?_, ?_⟩
  · change _ ∈ ((Tile.Construction.Family.Select.stationStringFamily k).union
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily k)).stock
    rw [Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Family.Select.stationStringFamily,
        Tile.Construction.Family.Family.stock_lift]
    exact Finset.mem_image.mpr ⟨_, htag, rfl⟩
  · rw [Tile.Construction.Labels.SelExhaustion.liftTile_comp]
    rfl

theorem member_star (k : Fin 4) (key : Key) :
    tile k key ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have h0 : tile k key ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.cbp k, owning k key⟩
  have hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 (tile k key) := by
    intro hd
    obtain ⟨j, p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
    have hc : PortCover (tile k key) := ⟨pred k, output k, support k key⟩
    rw [he] at hc
    exact not_cover_of_three _ (oldFork_three j p) hc
  have h5 : tile k key ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
    (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
      (Or.inl ⟨h0, hkeep⟩)
  exact Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ h5
      (cbp_not_E k _ (owning k key))

end OddHead

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station _ o => Option.isSome_iff_exists.mpr o.input_exists
  | .head k key => by
      change (OddHead.tile k key (OddHead.pred k)).isSome = true
      rw [OddHead.input_face]
      rfl

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .station _ o => o.member_star
  | .head k key => OddHead.member_star k key

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

end

end Tile.Construction.Orientation.Oddsel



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

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true := by
  intro s
  exact congrArg Option.isSome
    (Tile.Construction.Orientation.Deposit.input_face s.a s.turn s.i)

theorem tile_mem (s : Src) :
    tileRaw s ∈ Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblankStock :=
  (Tile.Construction.Orientation.Deposit.paperTile s.a s.turn s.i).property

end Tile.Construction.Orientation.DepositBlock



end

-- source: Tile.Construction.Orientation.Prefixe
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Prefixe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.stationPiece
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.seg
      Tile.Construction.Prefix.EvenRoute.segStart

/-- Every in-range occurrence belongs to one of the nine original segments.
This is an arithmetic partition of concatenated list lengths. -/
theorem segment_of_index (s : State) (b : Bool) (k : Nat)
    (hk : k < (route s b).length) :
    ∃ X : Seg, ∃ i : Nat, i < (seg s b X).length ∧ k = segStart s b X + i := by
  have hlen := congrArg List.length (route_eq s b)
  simp only [List.length_append] at hlen
  by_cases h0 : k < segStart s b .reader + (seg s b .reader).length
  · refine ⟨.reader, k - segStart s b .reader, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h1 : k < segStart s b .store + (seg s b .store).length
  · refine ⟨.store, k - segStart s b .store, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h2 : k < segStart s b .double + (seg s b .double).length
  · refine ⟨.double, k - segStart s b .double, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h3 : k < segStart s b .ret + (seg s b .ret).length
  · refine ⟨.ret, k - segStart s b .ret, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h4 : k < segStart s b .lo + (seg s b .lo).length
  · refine ⟨.lo, k - segStart s b .lo, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h5 : k < segStart s b .marker + (seg s b .marker).length
  · refine ⟨.marker, k - segStart s b .marker, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h6 : k < segStart s b .detour + (seg s b .detour).length
  · refine ⟨.detour, k - segStart s b .detour, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h7 : k < segStart s b .guide + (seg s b .guide).length
  · refine ⟨.guide, k - segStart s b .guide, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  refine ⟨.fork, k - segStart s b .fork, ?_, ?_⟩ <;>
    simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega

/-- Every source is a member of the actual repaired star inventory. -/
theorem star_mem (s : Src) : tileRaw s ∈ starInventory.stock :=
  Tile.Construction.Prefix.EvenReaderReceivers.station_cell_member_star
    s.turn s.state s.bit s.index.val s.index.isLt

section Reader

open Tile.Construction.Prefix.ReaderSchedule (Edge ordinal out targetRole)

open Tile.Construction.Prefix.EvenReaderGeometry Tile.Construction.Prefix.EvenReaderRoute

open Tile.Construction.Prefix.EvenReaderReceivers

end Reader

section Return

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (returnFirst)

end Return

/-- Every source has its authentic, nonblank designated input. -/
theorem hin (s : Src) : (tileRaw s (input s)).isSome = true := by
  obtain ⟨X, i, hi, hk⟩ := segment_of_index s.state s.bit s.index.val s.index.isLt
  have hn : (cell s.state s.bit s.index.val).2
      (inDir s.state s.bit s.index.val) ≠ none := by
    rw [hk]
    exact segment_input_nonblank s.state s.bit X i hi
  rw [tileRaw, input, tile_face]
  cases hv : (cell s.state s.bit s.index.val).2 (inDir s.state s.bit s.index.val) with
  | none => exact (hn hv).elim
  | some l => rfl

/-- A nonblank source is retained in the cone's physical stock. -/
theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

end Tile.Construction.Orientation.Prefixe



end

-- source: Tile.Construction.Orientation.Trv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Orientation.Trv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port Role)

open Tile.Construction.Passes.Lift.Lift1J (Ent)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tileRaw_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    tileRaw (.station f p s b en hen hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile p s
          b en) := rfl

theorem tileRaw_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    tileRaw (.role f p k r hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.roleTile p
          k r) := rfl

theorem tileRaw_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    tileRaw (.tail f p k hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.tail0Tile
          p k) := rfl

theorem input_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    input (.station f p s b en hen hmem) = Tile.Construction.Travel.TrvStationOrient.rot f en.ind :=
        rfl

theorem input_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    input (.role f p k r hmem) = Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Travel.TrvComponentOrient.inR r) :=
  rfl

theorem input_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    input (.tail f p k hmem) = Tile.Construction.Travel.TrvStationOrient.rot f ym := rfl

/-- A frame sends the source face `d` to the framed face `rot f d`, with the framed label. -/
theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f d) =
      (T d).map (Tile.Construction.Frames.Frozen.label f) := by
  change Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val) d) = _
  rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]

/-- Framing preserves nonblankness of a face. -/
theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f
        d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f p s b en hen _ => by
      rw [tileRaw_station, input_station, frozen_isSome]
      exact Tile.Construction.Travel.TrvStationOrient.in_some p s b en hen.out
  | .role f p k r _ => by
      rw [tileRaw_role, input_role, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.role_in p k r]
      rfl
  | .tail f p k _ => by
      rw [tileRaw_tail, input_tail, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.tail0_ym]
      rfl

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .station _ _ _ _ _ _ hmem => hmem.out
  | .role _ _ _ _ hmem => hmem.out
  | .tail _ _ _ hmem => hmem.out

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing)

open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell)

open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free)

end Tile.Construction.Orientation.Trv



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

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .base s => Tile.Construction.Orientation.OrientationCertificate.hin s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.hin s
  | .trv s => Tile.Construction.Orientation.Trv.hin s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.hin s
  | .originGate j => Tile.Construction.Orientation.OriginGate.hin j
  | .q6e s => Tile.Construction.Orientation.Prefixe.hin s

theorem originGate_mem (j : Fin 4) : Tile.Construction.Orientation.OriginGate.tile j ∈
    nonblankStock :=
  (Tile.Construction.Orientation.Projection.mem_nonblankStock_iff _).mpr
    ⟨Tile.Construction.Orientation.OriginGate.member_star j,
      Tile.Construction.Orientation.Projection.nonblank_of_face _
          (Tile.Construction.Orientation.OriginGate.input j) _
        (Tile.Construction.Orientation.OriginGate.input_face j)⟩

theorem tile_mem_proof : ∀ s : Src, tileRaw s ∈ nonblankStock
  | .base s => Tile.Construction.Orientation.OrientationCertificate.tile_mem s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.tile_mem s
  | .trv s => Tile.Construction.Orientation.Trv.tile_mem s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.tile_mem s
  | .originGate j => originGate_mem j
  | .q6e s => Tile.Construction.Orientation.Prefixe.tile_mem s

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
    ∀ s : Src, tileRaw s ∈ nonblankStock :=
  @Tile.Construction.Orientation.Closure.tile_mem_proof
end
