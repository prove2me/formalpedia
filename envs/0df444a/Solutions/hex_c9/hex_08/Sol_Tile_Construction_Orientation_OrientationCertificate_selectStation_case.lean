-- Prove2me | solution 1 for Tile.Construction.Orientation.OrientationCertificate.selectStation_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:16:57.812735+00:00
-- url     : https://prove2.me/submissions/d0483202-6dbf-4f06-989a-4d3d64dd7426

import Theorems.hex_c8.hex_8b.Thm_Tile_Construction_Orientation_CertSelNativeProved_H2
import Theorems.hex_e0.hex_4c.Thm_Tile_Construction_Orientation_CertSelNativeProved_H4
import Theorems.hex_c3.hex_db.Thm_Tile_Construction_Orientation_CertSelNativeProved_H3
import Definitions.hex_b0.hex_76.Def_Tile_Construction_Native_SelectClassifierInverse
import Definitions.hex_f9.hex_f8.Def_Tile_Construction_Orientation_SelectChecked
import Theorems.hex_da.hex_d1.Thm_Tile_Construction_Select_ShapeIdx_recv
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Definitions.hex_7f.hex_3e.Def_Tile_Construction_Orientation_OrientationCertificate
import Theorems.hex_bf.hex_ce.Thm_Tile_Construction_Select_StaticProved_h0
import Theorems.hex_3a.hex_b2.Thm_Tile_Construction_Select_SpellInj_spellInjU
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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Computability.Primrec.List
import Init.Data.Nat.Lemmas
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
import Init.Data.Option.Basic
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
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.String.Lemmas.StringOrder
import Mathlib
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Batteries.Data.Fin.Lemmas
import Init.Classical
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
import Init.Ext
import Init.Tactics
import Init.WFExtrinsicFix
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
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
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
import Lean.Elab.Tactic.Omega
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
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.SplitIfs
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic
import Batteries.Tactic.OpenPrivate
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.DecimalOrderWeight
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalOrderWeight

theorem wcount_append (f : Nat → Nat) :
    ∀ l l' : List Nat, wcount f (l ++ l') = wcount f l + wcount f l'
  | [], _ => by simp only [List.nil_append, wcount, Nat.zero_add]
  | _ :: l, l' => by
      simp only [List.cons_append, wcount, wcount_append f l l', Nat.add_assoc]

/-- The weighted count of a concatenation over `0, …, m - 1`. -/
theorem wcount_flatMap_range (f : Nat → Nat) (g : Nat → List Nat) :
    ∀ m, wcount f ((List.range m).flatMap g) = rsum (fun d => wcount f (g d)) m
  | 0 => by simp only [List.range_zero, List.flatMap_nil, wcount, rsum]
  | m + 1 => by
      rw [List.range_succ, List.flatMap_append, wcount_append, wcount_flatMap_range f g m]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rsum]

/-- Telescoping, in additive form. -/
theorem rsum_telescope (S A : Nat → Nat) (h : ∀ d, S d + A d = A (d + 1)) :
    ∀ m, rsum S m + A 0 = A m
  | 0 => by simp only [rsum, Nat.zero_add]
  | m + 1 => by
      have ih := rsum_telescope S A h m
      have hm := h m
      simp only [rsum]
      omega

theorem rsum_succ' (g : Nat → Nat) :
    ∀ m, rsum g (m + 1) = g 0 + rsum (fun k => g (k + 1)) m
  | 0 => by simp only [rsum, Nat.zero_add, Nat.add_zero]
  | m + 1 => by
      have ih := rsum_succ' g m
      simp only [rsum] at ih ⊢
      omega

theorem rsum_four (g : Nat → Nat) : rsum g 4 = 0 + g 0 + g 1 + g 2 + g 3 := rfl

theorem rsum_one (g : Nat → Nat) : rsum g 1 = 0 + g 0 := rfl

theorem prefixW_succ (f : Nat → Nat) {N n : Nat} (h : n ≤ N) :
    prefixW f N (n + 1) = prefixW f N n + f n := by
  simp only [prefixW, Nat.min_eq_left (show n + 1 ≤ N + 1 by omega),
    Nat.min_eq_left (show n ≤ N + 1 by omega), rsum]

theorem prefixW_top (f : Nat → Nat) {N x : Nat} (h : N < x) :
    prefixW f N x = rsum f (N + 1) := by
  simp only [prefixW, Nat.min_eq_right (show N + 1 ≤ x by omega)]

theorem mul_ten_pow (a k : Nat) : a * 10 ^ (k + 1) = 10 * a * 10 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, ← Nat.mul_assoc, Nat.mul_comm a 10]

theorem ten_mul_succ (n : Nat) : 10 * (n + 1) = 10 * n + 10 := by omega

theorem one_le_ten_pow : ∀ k : Nat, 1 ≤ 10 ^ k
  | 0 => Nat.le_of_eq (Nat.pow_zero 10).symm
  | k + 1 => by
      have ih := one_le_ten_pow k
      rw [Nat.pow_succ]
      omega

theorem lt_mul_ten_pow {N n : Nat} (h : N < n) (k : Nat) : N < n * 10 ^ k := by
  have hm := Nat.mul_le_mul_left n (one_le_ten_pow k)
  rw [Nat.mul_one] at hm
  exact Nat.lt_of_lt_of_le h hm

section Order

variable (F : Nat → Nat → Nat → List Nat)

/-- **The weighted count of the order started at `n`**: the weights of the intervals
`[n 10^k, (n + 1) 10^k)`, `k < fuel`, cut at `N`. -/
theorem wcount_from (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) :
    ∀ fuel n, wcount f (F N fuel n) + rsum (fun k => prefixW f N (n * 10 ^ k)) fuel =
      rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) fuel
  | 0, _ => by simp only [hF0, wcount, rsum, Nat.zero_add]
  | fuel + 1, n => by
      by_cases h : n ≤ N
      · rw [hFs, if_pos h]
        simp only [wcount]
        rw [wcount_flatMap_range]
        have htel : rsum (fun d => wcount f (F N fuel (10 * n + d))) 10 +
            rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel =
              rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel :=
          rsum_telescope (fun d => wcount f (F N fuel (10 * n + d)))
            (fun d => rsum (fun k => prefixW f N ((10 * n + d) * 10 ^ k)) fuel)
            (fun d => by
              have hd := wcount_from hF0 hFs f N fuel (10 * n + d)
              rw [show 10 * n + d + 1 = 10 * n + (d + 1) by omega] at hd
              exact hd) 10
        have h0 : rsum (fun k => prefixW f N (n * 10 ^ k)) (fuel + 1) =
            prefixW f N n + rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one, Nat.add_zero]
          simp only [mul_ten_pow]
        have h1 : rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) (fuel + 1) =
            prefixW f N (n + 1) + rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one]
          simp only [mul_ten_pow, ten_mul_succ]
        rw [h0, h1, prefixW_succ f h]
        omega
      · rw [hFs, if_neg h]
        simp only [wcount, Nat.zero_add]
        congr 1
        funext k
        rw [prefixW_top f (lt_mul_ten_pow (Nat.lt_of_not_le h) k),
          prefixW_top f (lt_mul_ten_pow (show N < n + 1 by omega) k)]

/-- **The weighted count of the whole order**: every number `1, …, N` once, for `N < 10000`. -/
theorem wcount_order (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) (hN : N < 10000) :
    wcount f ((List.range 9).flatMap (fun d => F N 4 (d + 1))) + f 0 = rsum f (N + 1) := by
  rw [wcount_flatMap_range]
  have htel : rsum (fun d => wcount f (F N 4 (d + 1))) 9 +
      rsum (fun k => prefixW f N ((0 + 1) * 10 ^ k)) 4 =
        rsum (fun k => prefixW f N ((9 + 1) * 10 ^ k)) 4 :=
    rsum_telescope (fun d => wcount f (F N 4 (d + 1)))
      (fun d => rsum (fun k => prefixW f N ((d + 1) * 10 ^ k)) 4)
      (fun d => wcount_from F hF0 hFs f N 4 (d + 1)) 9
  rw [rsum_four, rsum_four] at htel
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at htel
  have hp1 : prefixW f N 1 = 0 + f 0 := by
    rw [prefixW, Nat.min_eq_left (show 1 ≤ N + 1 by omega), rsum_one]
  have hpT : prefixW f N 10000 = rsum f (N + 1) := prefixW_top f hN
  omega

end Order

theorem gapW_eq_one {us : List Nat} {m : Nat} (h : us.contains m = false) : gapW us m = 1 := by
  unfold gapW
  rw [h]
  exact if_pos rfl

theorem gapW_eq_zero {us : List Nat} {m : Nat} (h : us.contains m = true) : gapW us m = 0 := by
  unfold gapW
  rw [h]
  exact if_neg Bool.false_ne_true

theorem length_filter_gap (us : List Nat) :
    ∀ l : List Nat, (l.filter (fun n => !us.contains n)).length = wcount (gapW us) l
  | [] => by simp only [List.filter_nil, List.length_nil, wcount]
  | m :: l => by
      have ih := length_filter_gap us l
      cases hc : us.contains m
      · have hp : (!us.contains m) = true := by simp only [hc, Bool.not_false]
        rw [List.filter_cons, if_pos hp, List.length_cons, ih, wcount, gapW_eq_one hc]
        omega
      · have hp : ¬ (!us.contains m) = true := by
          simp only [hc, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
        rw [List.filter_cons, if_neg hp, ih, wcount, gapW_eq_zero hc, Nat.zero_add]

theorem gapW_off {u₁ u₂ u₃ u₄ m : Nat} (h₁ : m ≠ u₁) (h₂ : m ≠ u₂) (h₃ : m ≠ u₃)
    (h₄ : m ≠ u₄) : gapW [u₁, u₂, u₃, u₄] m = 1 := by
  apply gapW_eq_one
  rw [Bool.eq_false_iff]
  intro hc
  have hm := List.contains_iff_mem.mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

theorem gapW_on {u₁ u₂ u₃ u₄ m : Nat} (h : m = u₁ ∨ m = u₂ ∨ m = u₃ ∨ m = u₄) :
    gapW [u₁, u₂, u₃, u₄] m = 0 := by
  apply gapW_eq_zero
  apply List.contains_iff_mem.mpr
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact h

theorem rsum_ones (g : Nat → Nat) (a : Nat) :
    ∀ b, (∀ k, k < b → g (a + k) = 1) → rsum g (a + b) = rsum g a + b
  | 0, _ => by simp only [Nat.add_zero]
  | b + 1, h => by
      have ih := rsum_ones g a b (fun k hk => h k (by omega))
      have hb := h b (by omega)
      rw [show a + (b + 1) = a + b + 1 from (Nat.add_assoc a b 1).symm]
      simp only [rsum]
      omega

theorem rsum_zero_step (g : Nat → Nat) (a : Nat) (h : g a = 0) : rsum g (a + 1) = rsum g a := by
  simp only [rsum, h, Nat.add_zero]

/-- The numbers below `M` off four numbers `0 < u₁ < u₂ < u₃ < u₄ < M`. -/
theorem rsum_gaps (u₁ u₂ u₃ u₄ M : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃)
    (h₃₄ : u₃ < u₄) (h₄ : u₄ < M) : rsum (gapW [u₁, u₂, u₃, u₄]) M = M - 4 := by
  have r0 : rsum (gapW [u₁, u₂, u₃, u₄]) 0 = 0 := by simp only [rsum]
  have s0 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) 0 u₁
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z1 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₁ (gapW_on (Or.inl rfl))
  have s1 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₁ + 1) (u₂ - u₁ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z2 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₂ (gapW_on (Or.inr (Or.inl rfl)))
  have s2 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₂ + 1) (u₃ - u₂ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z3 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₃ (gapW_on (Or.inr (Or.inr (Or.inl rfl))))
  have s3 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₃ + 1) (u₄ - u₃ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z4 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₄ (gapW_on (Or.inr (Or.inr (Or.inr rfl))))
  have s4 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₄ + 1) (M - u₄ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  rw [Nat.zero_add] at s0
  rw [show u₁ + 1 + (u₂ - u₁ - 1) = u₂ by omega] at s1
  rw [show u₂ + 1 + (u₃ - u₂ - 1) = u₃ by omega] at s2
  rw [show u₃ + 1 + (u₄ - u₃ - 1) = u₄ by omega] at s3
  rw [show u₄ + 1 + (M - u₄ - 1) = M by omega] at s4
  omega

/-- **The order with four numbers removed** has `N - 4` entries. -/
theorem filter_length (F : Nat → Nat → Nat → List Nat) (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (N : Nat) (hN : N < 10000) (u₁ u₂ u₃ u₄ : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂)
    (h₂₃ : u₂ < u₃) (h₃₄ : u₃ < u₄) (h₄ : u₄ ≤ N) :
    (((List.range 9).flatMap (fun d => F N 4 (d + 1))).filter
      (fun n => !([u₁, u₂, u₃, u₄].contains n))).length = N - 4 := by
  rw [length_filter_gap]
  have h1 := wcount_order F hF0 hFs (gapW [u₁, u₂, u₃, u₄]) N hN
  have h2 := rsum_gaps u₁ u₂ u₃ u₄ (N + 1) h₀ h₁₂ h₂₃ h₃₄ (by omega)
  have h3 : gapW [u₁, u₂, u₃, u₄] 0 = 1 := gapW_off (by omega) (by omega) (by omega) (by omega)
  omega

end Tile.Construction.Family.DecimalOrderWeight



end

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

/-- **Receivers are fibres**: in a system programmed on the inventory with positive
strengths, the tiles admitted by the face `e` of `u` carrying label `l` are exactly the
inventory's fibre at the opposite face and the same label. -/
theorem incomingTiles_eq_fibre (I : Tile.Construction.Family.Inventory Label) (S : System 3 Label)
    (hS : S.tileSet = I.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (u : PhysicalTile 3 Label) (e : Direction 3) (l : Label) (hu : u e = some l) :
    incomingTiles S u e = I.fibre e.opposite (some l) := by
  ext t
  rw [mem_incomingTiles, mem_fibre, hS, hu]
  constructor
  · rintro ⟨ht, hb⟩
    have hb' : 0 < S.glue.bond (t e.opposite) (some l) := hb
    obtain ⟨g, hg, hl, -⟩ := (GluePhysics.bond_pos_iff S.glue _ _).1 hb'
    exact ⟨ht, by rw [hg, Option.some.inj hl]⟩
  · rintro ⟨ht, he⟩
    refine ⟨ht, ?_⟩
    show 0 < S.glue.bond (t e.opposite) (some l)
    exact (GluePhysics.bond_pos_iff S.glue _ _).2 ⟨l, he, rfl, hpos l⟩

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Choice
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Choice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace DeclRun

variable {S : System d Label}

end DeclRun

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

theorem origin_one : D.origin 1 = D.shift := by
  funext i
  simp [origin, Position.translate]

theorem origin_apply (k : ℕ) (a : Fin d) : D.origin k a = (k : ℤ) * D.shift a := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
      simp only [origin, Position.translate_apply, ih]
      push_cast
      ring

@[simp] theorem stations_cons (s : D.State) (σ : D.Sym) (w : List D.Sym) :
    D.stations s (σ :: w) = (s, σ, w) :: D.stations (D.step s σ) w := rfl

theorem Extent.hit (E : D.Extent) (j : ℕ) (hj : 1 ≤ j) (p q : Position d)
    (hq : E.lo ≤ q E.axis ∧ q E.axis ≤ E.hi)
    (hp : E.lo ≤ p E.axis ∧ p E.axis ≤ E.hi)
    (heq : Position.translate (D.origin j) q = p) :
    j = 1 ∧ q E.axis = E.hi ∧ p E.axis = E.lo := by
  have hax := congrFun heq E.axis
  rw [Position.translate_apply, D.origin_apply, E.shift_axis] at hax
  obtain ⟨hlo, hhi⟩ := hq
  obtain ⟨hp1, hp2⟩ := hp
  have hpos := E.lo_lt_hi
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [Nat.cast_one, one_mul] at hax
    exact ⟨rfl, by omega, by omega⟩
  · exfalso
    have hmul : (2 : ℤ) * (E.hi - E.lo) ≤ (j : ℤ) * (E.hi - E.lo) := by
      apply mul_le_mul_of_nonneg_right _ (by omega)
      exact_mod_cast h2
    have hneg : (j : ℤ) * (E.lo - E.hi) = -((j : ℤ) * (E.hi - E.lo)) := by ring
    linarith [hmul, hax, hlo, hhi, hp1, hp2, hpos, hneg]

theorem Extent.separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s σ s' σ', ∀ q ∈ D.template s σ, ∀ q' ∈ D.template s' σ',
      Position.translate (D.origin j) q.1.1 ≠ q'.1.1 := by
  intro j hj s σ s' σ' q hq q' hq' heq
  obtain ⟨rfl, hqhi, hq'lo⟩ := Extent.hit D E j hj q'.1.1 q.1.1 (E.extent s σ q hq)
    (E.extent s' σ' q' hq') heq
  apply E.faces_apart _ (E.hi_face s σ q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.lo_face s' σ' q' hq' hq'lo

theorem Extent.exit_separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s σ s' σ', D.live s' σ' = true →
      ∀ q ∈ D.template s σ, Position.translate (D.origin j) q.1.1 ≠ (D.exit s' σ' true).1 := by
  intro j hj s σ s' σ' hlive q hq heq
  obtain ⟨rfl, hqhi, hlo⟩ := Extent.hit D E j hj (D.exit s' σ' true).1 q.1.1 (E.extent s σ q hq)
    (E.exit_extent s' σ' hlive) heq
  apply E.faces_apart _ (E.hi_face s σ q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.exit_lo s' σ' hlive hlo

end Driver

end Tile.Construction.Passes.Choice



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

theorem complete_of_completeB (h : D.completeB = true) : D.Complete := by
  unfold completeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  constructor
  · intro b bp x hx q c hc
    have hbb : (b, bp) ∈ ([(false, false), (false, true), (true, false), (true, true)] :
        List (Bool × Bool)) := by cases b <;> cases bp <;> simp
    have := hs _ hbb x hx q (mem_directions q)
    rw [hc] at this
    simpa using this
  · intro v hv q L hL
    have := he v hv q (mem_directions q)
    rw [hL] at this
    simpa using this

end Data

theorem mem_selIndex_lookup (S : System 3 Label) (key : PortKey 3 Label) (v : PTile) :
    v ∈ (selIndex S).lookup key ↔ v ∈ S.tileSet ∧ v key.1 = key.2 := by
  unfold PortIndex.lookup
  split_ifs with hk
  · simp [selIndex]
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro hv hvk
    apply hk
    simp only [selIndex, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨v, hv, key.1, by rw [hvk]⟩

/-- The receivers through `selIndex` of a labelled face. -/
theorem mem_indexedIncoming (S : System 3 Label) (hS : S.glue = physics) (u : PTile)
    (o : Direction 3) (L : Label) (hu : u o = some L) (v : PTile) :
    v ∈ indexedIncoming S (selIndex S) u o ↔ v ∈ S.tileSet ∧ v o.opposite = some L := by
  unfold indexedIncoming
  rw [hu]
  simp only [hS, physics, Nat.lt_irrefl, zero_lt_one, if_true]
  exact mem_selIndex_lookup S _ v

/-- `selIndex` is exact at every tile. -/
theorem exactAt_selIndex (S : System 3 Label) (hS : S.glue = physics) (u : PTile) :
    ExactAt S (selIndex S) u := by
  intro o
  ext v
  rw [mem_incomingTiles]
  cases hu : u o with
  | none =>
      simp [indexedIncoming, hu, GluePhysics.interactionLaw, GluePhysics.bond]
  | some L =>
      rw [mem_indexedIncoming S hS u o L hu]
      simp only [hS, GluePhysics.interactionLaw, GluePhysics.bond_pos_iff, physics]
      constructor
      · rintro ⟨hv, hvo⟩
        exact ⟨hv, L, hvo, rfl, zero_lt_one⟩
      · rintro ⟨hv, L', h1, h2, -⟩
        cases h2
        exact ⟨hv, h1⟩

namespace Data

variable (D : Data)

/-- **Who can receive a stock-class face.**  A tile of the system carrying a
stock class `c` at `q` (not a launch label at `+z`) is a shape tile at some
row whose slot is a site of `c`, or an extra tile with `q` an extra direction
of `c`. -/
theorem fibre_cases (S : System 3 Label) (hfor : D.Foreign S) (hC : D.Complete)
    (v : PTile) (hv : v ∈ S.tileSet) (q : Direction 3) (c : ℕ) (vals : List ℕ)
    (hq : v q = some (c, vals)) (hc : c < D.nClasses) (hnl : ¬ (q = zp ∧ c = D.launchClass)) :
    (∃ r' ∈ D.rows, ∃ x ∈ D.slots r'.b r'.bp, v = D.tile x.2.1 r' ∧
      ((r'.b, r'.bp, q, x.2.1, x.2.2) : Site) ∈ D.sitesOf c ∧
      ∃ A', x.2.1.face q = some (c, A') ∧ A'.map (evalSel D.keyOf r') = vals) ∨
    (v ∈ D.extras ∧ q ∈ D.extraDirs c) := by
  rcases hfor v hv with hs | hf
  · rcases (D.mem_stock v).1 hs with ⟨r', hr', x, hx, rfl⟩ | he
    · left
      rw [tile_apply] at hq
      cases hface : x.2.1.face q with
      | none => rw [hface] at hq; simp at hq
      | some f =>
          obtain ⟨c', A'⟩ := f
          rw [hface] at hq
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
          obtain ⟨rfl, hvals⟩ := hq
          have hcl : x.2.1.classAt q = some c' := by simp [Kind.classAt, hface]
          exact ⟨r', hr', x, hx, rfl, (hC.slots _ _ x hx q c' hcl).2, A', hface, hvals⟩
    · right
      exact ⟨he, (hC.extras v he q (c, vals) hq).2⟩
  · exact absurd (hf q (c, vals) hq hc) hnl

theorem uniqueB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (o : Direction 3) (κ κ' : Kind) (h : D.uniqueB o κ κ' = true)
    (r : Row) (hmem : D.tile κ' r ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = {D.tile κ' r} := by
  unfold uniqueB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true ] at h
      obtain ⟨⟨⟨⟨⟨hc, hnl⟩, hface'⟩, hsites⟩, hextra⟩, hclosed⟩ := h
      have hu : D.tile κ r o = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · have hk : x.2.1 = κ' := by simpa using hsites _ hsite
          rw [hk] at hA' ⊢
          rw [hface'] at hA'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
          subst hA'
          exact D.closedB_sound κ' A hclosed r r' hvals
        · exact absurd hdir hextra
      · rintro rfl
        refine ⟨hmem, ?_⟩
        rw [tile_apply, hface']
        rfl

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

theorem uniqueRowB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (hfun : D.OptsFun) (b bp : Bool) (o : Direction 3) (κ κ' : Kind)
    (h : D.uniqueRowB b bp o κ κ' = true) (r : Row) (hr : r ∈ D.rows) (hb : r.b = b)
    (hbp : r.bp = bp) (hmem : D.tile κ' r ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = {D.tile κ' r} := by
  unfold uniqueRowB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hc, hnl⟩, hface'⟩, hsA⟩, hsites⟩, hextra⟩ := h
      have hu : D.tile κ r o = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · rcases hsites _ hsite with hz | ⟨⟨hzb0, hzbp0⟩, hk0⟩
          · exact absurd rfl hz
          have hzb : r'.b = b := hzb0
          have hzbp : r'.bp = bp := hzbp0
          have hk : x.2.1 = κ' := hk0
          rw [hk] at hA' ⊢
          rw [hface'] at hA'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
          subst hA'
          have hsv : evalSel D.keyOf r' Sel.s = evalSel D.keyOf r Sel.s :=
            (List.map_inj_left.mp hvals) Sel.s hsA
          have := D.row_eq_of_opts hfun r r' hr hr' hsv (hzb.trans hb.symm)
            (hzbp.trans hbp.symm)
          rw [this]
        · exact absurd hdir hextra
      · rintro rfl
        refine ⟨hmem, ?_⟩
        rw [tile_apply, hface']
        rfl

theorem emptyB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (d : Direction 3) (κ : Kind) (h : D.emptyB d κ = true) (r : Row) :
    indexedIncoming S (selIndex S) (D.tile κ r) d = ∅ := by
  unfold emptyB at h
  cases hf : κ.face d with
  | none =>
      have hu : D.tile κ r d = none := by rw [tile_apply, hf]; rfl
      simp [indexedIncoming, hu]
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true ] at h
      obtain ⟨⟨⟨hc, hnl⟩, hsites⟩, hextra⟩ := h
      have hu : D.tile κ r d = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ d _ hu]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro hv hvo
      have hnl' : ¬ (d.opposite = zp ∧ c = D.launchClass) := by
        rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
      rcases D.fibre_cases S hfor hC v hv d.opposite c _ hvo hc hnl' with
        ⟨r', -, x, -, -, hsite, -⟩ | ⟨-, hdir⟩
      · have hk := hsites _ hsite
        simp at hk
      · exact hextra hdir

theorem othersB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (occ : List (Position 3)) (p : Position 3) (κ : Kind) (o : Direction 3)
    (h : D.othersB occ p κ o = true) (r : Row) :
    ∀ e, e ≠ o → nbr p e ∈ occ.toFinset ∨
      indexedIncoming S (selIndex S) (D.tile κ r) e = ∅ := by
  intro e he
  have hh := List.all_eq_true.mp h e (mem_directions e)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh with (hh | hh) | hh
  · exact absurd hh he
  · exact Or.inl (List.mem_toFinset.mpr hh)
  · exact Or.inr (D.emptyB_sound S hS hfor hC e κ hh r)

theorem choiceB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (b : Bool) (o : Direction 3) (κ : Kind) (h : D.choiceB b o κ = true)
    (r : Row) (hr : r ∈ D.rows)
    (hmem : ∀ o' ∈ D.opts r.s b,
      D.tile (D.choiceKind b o'.1) ⟨r.s, b, o'.1, o'.2⟩ ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = D.choiceTiles r.s b := by
  unfold choiceB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true ] at h
      obtain ⟨⟨⟨⟨⟨⟨hA, hc⟩, hnl⟩, hsites⟩, hextra⟩, hf0⟩, hf1⟩ := h
      subst hA
      have hu : D.tile κ r o = some (c, [r.s]) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu]
      simp only [choiceTiles, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · have hk : r'.b = b ∧ x.2.1 = D.choiceKind r'.b r'.bp := by
            simpa using hsites _ hsite
          obtain ⟨hb, hkind⟩ := hk
          subst hb
          have hface := hA'
          rw [hkind] at hface
          have hcases : A' = [Sel.s] := by
            cases hbp : r'.bp
            · rw [hbp, hf0] at hface
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hface
              exact hface.symm
            · rw [hbp, hf1] at hface
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hface
              exact hface.symm
          subst hcases
          simp only [List.map_cons, List.map_nil, evalSel, List.cons.injEq, and_true] at hvals
          have hopt := ((D.mem_rows r').1 hr').2
          refine ⟨(r'.bp, r'.t), ?_, ?_⟩
          · rw [← hvals]; exact hopt
          · rw [hkind]
            obtain ⟨s', b', bp', t'⟩ := r'
            simp only at hvals ⊢
            subst hvals
            rfl
        · exact absurd hdir hextra
      · rintro ⟨o', ho', rfl⟩
        refine ⟨hmem o' ho', ?_⟩
        rw [tile_apply]
        cases hbp : o'.1
        · rw [hf0]; rfl
        · rw [hf1]; rfl

theorem zm_eq_opposite_zp : zp.opposite = zm := rfl

theorem ym_eq_opposite_yp : yp.opposite = ym := rfl

theorem exitLUB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (κ : Kind) (h : D.exitLUB κ = true) (r : Row)
    (hmem : D.luTile r.t ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) zp = {D.luTile r.t} := by
  unfold exitLUB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hf, hc⟩, hsites⟩, hextra⟩, hlu⟩, hclosed⟩ := h
  have hu : D.tile κ r zp = some (D.launchClass, [r.t]) := by
    rw [tile_apply, hf]; rfl
  ext v
  rw [mem_indexedIncoming S hS _ zp _ hu, Finset.mem_singleton, zm_eq_opposite_zp]
  constructor
  · rintro ⟨hv, hvo⟩
    have hnl : ¬ (zm = zp ∧ D.launchClass = D.launchClass) := by
      rintro ⟨h1, -⟩; exact absurd h1 (by decide)
    rcases D.fibre_cases S hfor hC v hv zm D.launchClass _ hvo hc hnl with
      ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
    · have hk : x.2.1 = D.luKind := by simpa using hsites _ hsite
      rw [hk] at hA' ⊢
      rw [hlu] at hA'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
      subst hA'
      unfold luTile
      apply D.closedB_sound D.luKind [Sel.s] hclosed
      simpa [evalSel] using hvals
    · exact absurd hdir hextra
  · rintro rfl
    refine ⟨hmem, ?_⟩
    unfold luTile
    rw [tile_apply, hlu]
    rfl

theorem exitHeadB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (κ : Kind) (h : D.exitHeadB κ = true) (r : Row)
    (hlive : D.keyOf r.t ∈ D.liveKeys) (hextras : ∀ v ∈ D.extras, v ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) yp = {D.head (D.keyOf r.t)} := by
  unfold exitHeadB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hf, hc⟩, hsites⟩, hheads⟩ := h
  have hk := hheads _ hlive
  have hu : D.tile κ r yp = some (D.resetClass, [D.keyOf r.t]) := by
    rw [tile_apply, hf]; rfl
  ext v
  rw [mem_indexedIncoming S hS _ yp _ hu, Finset.mem_singleton, ym_eq_opposite_yp]
  constructor
  · rintro ⟨hv, hvo⟩
    have hnl : ¬ (ym = zp ∧ D.resetClass = D.launchClass) := by
      rintro ⟨h1, -⟩; exact absurd h1 (by decide)
    rcases D.fibre_cases S hfor hC v hv ym D.resetClass _ hvo hc hnl with
      ⟨r', -, x, -, -, hsite, -⟩ | ⟨hve, -⟩
    · exact absurd rfl (hsites _ hsite)
    · have hmemf : v ∈ D.extras.filter
          fun v => decide (v ym = some (D.resetClass, [D.keyOf r.t])) :=
        List.mem_filter.mpr ⟨hve, by simpa using hvo⟩
      rw [hk] at hmemf
      simpa using hmemf
  · rintro rfl
    have hmemf : D.head (D.keyOf r.t) ∈
        D.extras.filter fun v => decide (v ym = some (D.resetClass, [D.keyOf r.t])) := by
      rw [hk]; simp
    obtain ⟨hve, hvo⟩ := List.mem_filter.mp hmemf
    exact ⟨hextras _ hve, by simpa using hvo⟩

theorem routeB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (hfun : D.OptsFun) (b bp final : Bool) (r : Row) (hr : r ∈ D.rows)
    (hb : r.b = b) (hbp : r.bp = bp) (alt : Option PTile)
    (hstock : D.stock ⊆ S.tileSet)
    (hmemc : ∀ o' ∈ D.opts r.s b,
      D.tile (D.choiceKind b o'.1) ⟨r.s, b, o'.1, o'.2⟩ ∈ S.tileSet)
    (hexit : final = true → D.keyOf r.t ∈ D.liveKeys)
    (hlu : final = false → D.luTile r.t ∈ S.tileSet) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, D.tile x.2.1 r ∈ S.tileSet) →
      (∀ x ∈ l, x.2.2 = Mode.choice →
        Entry.tiles ((x.1, D.tile x.2.1 r), alt) = D.choiceTiles r.s b) →
      D.routeB b bp final occ l = true → ∀ last, l.getLast? = some last →
      RouteOKC S (selIndex S) occ.toFinset
        (l.map (D.slotEntry r alt) ++ [(D.exitMove final last.1 r, none)]) := by
  intro l
  induction l with
  | nil => intro occ _ _ h; simp [routeB] at h
  | cons x rest ih =>
      intro occ hmem hopt h last hlast
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          simp only [routeB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hfresh, hexitB⟩, hothers⟩ := h
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, RouteOKC,
            and_true]
          refine ⟨if final then yp else zp, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · cases final <;> rfl
          · cases final <;> simpa [exitMove, slotEntry] using hfresh
          · cases final with
            | false =>
                rw [if_neg (by decide)] at hexitB
                exact D.exitLUB_sound S hS hfor hC x.2.1 hexitB r (hlu rfl)
            | true =>
                rw [if_pos rfl] at hexitB
                exact D.exitHeadB_sound S hS hfor hC x.2.1 hexitB r (hexit rfl)
                  (fun v hv => hstock ((D.mem_stock v).2 (Or.inr hv)))
          · exact D.othersB_sound S hS hfor hC occ x.1 x.2.1 _ hothers r
      | cons y rest' =>
          have hlast' : (y :: rest').getLast? = some last := by
            simpa [List.getLast?_cons_cons] using hlast
          simp only [routeB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨hpos, hfresh⟩, hrecv⟩, hothers⟩, hrest⟩ := h
          simp only [List.map_cons, List.cons_append, RouteOKC]
          refine ⟨⟨routeDirection x.1 y.1, hpos, ?_, ?_, ?_⟩, ?_⟩
          · simpa [slotEntry] using hfresh
          · show indexedIncoming S (selIndex S) (D.tile x.2.1 r) _ =
              Entry.tiles (D.slotEntry r alt y)
            cases hm : y.2.2 with
            | plain =>
                rw [hm, Bool.or_eq_true] at hrecv
                have hy := hmem y (by simp)
                rcases hrecv with hrecv | hrecv
                · rw [D.uniqueB_sound S hS hfor hC _ x.2.1 y.2.1 hrecv r hy]
                  simp [slotEntry, hm, Entry.tiles]
                · rw [D.uniqueRowB_sound S hS hfor hC hfun b bp _ x.2.1 y.2.1 hrecv r hr hb hbp hy]
                  simp [slotEntry, hm, Entry.tiles]
            | choice =>
                rw [hm] at hrecv
                rw [D.choiceB_sound S hS hfor hC b _ x.2.1 hrecv r hr hmemc]
                have := hopt y (by simp) hm
                rw [show D.slotEntry r alt y = ((y.1, D.tile y.2.1 r), alt) by
                  simp [slotEntry, hm]]
                exact this.symm
          · exact D.othersB_sound S hS hfor hC occ x.1 x.2.1 _ hothers r
          · have := ih (x.1 :: occ) (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
              (fun z hz => hopt z (List.mem_cons_of_mem _ hz)) hrest last hlast'
            simpa [List.toFinset_cons, slotEntry] using this

end Data

end Tile.Construction.Select.Select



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

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

theorem WF.pick_lt (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    (D.pick s b a).2 < D.n :=
  (hW.opts_prop s hs b).2.2 _ (hW.pick_mem s hs b a)

theorem WF.slot_mem_stock (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) (x : Slot)
    (hx : x ∈ D.slots b (D.pick s b a).1) :
    D.tile x.2.1 (D.rowOf s b a) ∈ D.stock :=
  D.tile_mem_stock _ (hW.rowOf_mem s hs b a) x hx

/-- The entry set of the choice cell is the set of option tiles. -/
theorem WF.choice_tiles (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) (x : Slot)
    (hx : x ∈ D.slots b (D.pick s b a).1) (hc : x.2.2 = Mode.choice) :
    Entry.tiles ((x.1, D.tile x.2.1 (D.rowOf s b a)), D.altOf s b a) = D.choiceTiles s b := by
  have hk : x.2.1 = D.choiceKind b (D.pick s b a).1 := by
    have := List.all_eq_true.mp (hW.choice b (D.pick s b a).1) x hx
    simpa [hc] using this
  rw [hk]
  unfold choiceTiles altOf rowOf pick
  rcases hW.opts_cases s hs b with ⟨o, ho⟩ | ⟨o₀, o₁, ho⟩
  · rw [ho]; cases a <;> simp [Entry.tiles]
  · rw [ho]
    cases a <;> simp [Entry.tiles] <;> exact Finset.pair_comm _ _

theorem driver_step_val (hW : D.WF) (s : Fin D.n) (σ : Bool × Bool) :
    (D.driver.step s σ).val = (D.pick s σ.1 σ.2).2 := by
  show (if h : (D.pick s σ.1 σ.2).2 < D.n then (⟨_, h⟩ : Fin D.n) else s).val = _
  rw [dif_pos (hW.pick_lt s s.isLt σ.1 σ.2)]

theorem carried_union_parent (b final : Bool) :
    ({readGuard b, exitGuard final} ∪ {pos (-1) 1 0} : Finset (Position 3)) =
      (occList b final).toFinset := by
  ext p
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, occList,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  tauto

theorem template_positions (s : Fin D.n) (σ : Bool × Bool) :
    ((D.driver.template s σ).map fun e => e.1.1) =
      (D.slots σ.1 (D.pick s σ.1 σ.2).1).map Prod.fst := by
  show ((D.slots σ.1 _).map (D.slotEntry _ _)).map (fun e => e.1.1) = _
  rw [List.map_map]
  rfl

/-- **The SELECT driver owes only its checked shapes.**  In every
temperature-one system containing the stock whose other tiles are foreign,
every obligation of the generic pass theorem with declared choices holds. -/
theorem driver_obligations (hW : D.WF) (S : System 3 Label) (hS : S.glue = physics)
    (hstock : D.stock ⊆ S.tileSet) (hfor : D.Foreign S) :
    D.driver.Obligations S (selIndex S) where
  head_first := by
    intro s σ
    show ((D.slots σ.1 _).map (D.slotEntry _ _)).head? = some ((pos (-1) 1 1, D.luTile s), none)
    rw [List.head?_map, hW.head]
    simp [slotEntry, hW.tile_lu, rowOf]
  nodup := by
    intro s σ final _
    rw [template_positions]
    show ((D.slots σ.1 _).map Prod.fst ++ [(D.exitMove final (pos 31 1 0) _).1]).Nodup
    rw [exitMove_fst]
    exact hW.nodup _ _ _
  route := by
    intro s σ final hlive
    obtain ⟨b, a⟩ := σ
    have hs := s.isLt
    have hr := hW.rowOf_mem s hs b a
    have hroute := D.routeB_sound S hS hfor (D.complete_of_completeB hW.complete)
      hW.optsFun_prop b (D.pick s b a).1 final (D.rowOf s b a) hr rfl rfl (D.altOf s b a) hstock
      (by
        intro o' ho'
        apply hstock
        have hr' : (⟨s, b, o'.1, o'.2⟩ : Row) ∈ D.rows := (D.mem_rows _).2 ⟨hs, ho'⟩
        obtain ⟨x, hx, hxk⟩ := List.any_eq_true.mp (hW.choiceMem b o'.1)
        have := D.tile_mem_stock _ hr' x hx
        simp only [decide_eq_true_eq] at hxk
        rwa [hxk] at this)
      (by
        intro hf
        have := hlive hf
        simpa [driver, rowOf] using this)
      (by
        intro _
        apply hstock
        exact hW.luTile_mem _ (hW.pick_lt s hs b a))
      (D.slots b (D.pick s b a).1) (occList b final)
      (fun x hx => hstock (hW.slot_mem_stock s hs b a x hx))
      (fun x hx hc => hW.choice_tiles s hs b a x hx hc)
      (hW.routes b (D.pick s b a).1 final)
    obtain ⟨last, hlast⟩ : ∃ last, (D.slots b (D.pick s b a).1).getLast? = some last := by
      have := hW.last b (D.pick s b a).1
      cases h : (D.slots b (D.pick s b a).1).getLast? with
      | none => rw [h] at this; simp at this
      | some l => exact ⟨l, rfl⟩
    have hlastpos : last.1 = pos 31 1 0 := by
      have := hW.last b (D.pick s b a).1
      rw [hlast] at this
      simpa using this
    have h := hroute last hlast
    rw [hlastpos] at h
    show RouteOKC S (selIndex S) ({readGuard b, exitGuard final} ∪ {pos (-1) 1 0}) _
    rw [carried_union_parent]
    exact h
  exit_nonfinal := by
    intro s σ σ'
    show (pos (-1) 1 1, D.luTile (D.driver.step s σ).val) =
      (Position.translate (pos (-32) 0 0) (nbr (pos 31 1 0) zp), D.luTile (D.pick s σ.1 σ.2).2)
    rw [driver_step_val hW]
    congr 1
    decide
  parent_produced := by
    intro s σ σ' final p hp
    simp only [driver, Finset.mem_singleton] at hp
    subst hp
    obtain ⟨last, hlast⟩ : ∃ last, (D.slots σ.1 (D.pick s σ.1 σ.2).1).getLast? = some last := by
      have := hW.last σ.1 (D.pick s σ.1 σ.2).1
      cases h : (D.slots σ.1 (D.pick s σ.1 σ.2).1).getLast? with
      | none => rw [h] at this; simp at this
      | some l => exact ⟨l, rfl⟩
    have hlastpos : last.1 = pos 31 1 0 := by
      have := hW.last σ.1 (D.pick s σ.1 σ.2).1
      rw [hlast] at this
      simpa using this
    refine ⟨D.slotEntry (D.rowOf s σ.1 σ.2) (D.altOf s σ.1 σ.2) last,
      List.mem_map.mpr ⟨last, List.mem_of_getLast? hlast, rfl⟩, ?_⟩
    show pos (-1) 1 0 = Position.translate (pos (-32) 0 0) last.1
    rw [hlastpos]
    decide
  separated := (selectExtent hW).separated
  exit_separated := (selectExtent hW).exit_separated
  exact := fun _ _ _ _ => exactAt_selIndex S hS _

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Family.SelectSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectSpelling

open Tile.Checker (LocatedTree)

open Tile.Checker.CBPDescriptor (Template Private)

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- The size of the positive order, from its rule (`Tile.Construction.Family.DecimalOrderWeight.filter_length`): the decimal
order lists `1, …, 2903` once each, and the four unused numbers are removed. -/
theorem stationPositiveQOrder_size : stationPositiveQOrder.size = 2899 := by
  have h := Tile.Construction.Family.DecimalOrderWeight.filter_length decimalOrderFrom
    (fun _ _ => by simp only [decimalOrderFrom]) (fun _ _ _ => by simp only [decimalOrderFrom])
    2903 (by omega) 1314 2549 2701 2841 (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [stationPositiveQOrder, usedQOrder, decimalOrder, unusedQ, List.size_toArray,
    List.length_map]
  exact h

theorem stationStateNames_size : stationStateNames.size = 2904 := by
  simp [stationStateNames, stationPositiveQOrder_size]

end Tile.Construction.Family.SelectSpelling



end

-- source: Tile.Construction.Select.StoreSpellingGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

/-- Reading one entry out of a passed `allIdx` check. -/
theorem allIdx_get {α : Type} (f : Nat → α → Bool) :
    ∀ (n : Nat) (l : List α) (i : Nat) (x : α), allIdx f n l = true → l[i]? = some x →
      f (n + i) x = true
  | _, [], _, _, _, h => by simp at h
  | n, y :: ys, 0, x, hl, h => by
      simp only [allIdx, Bool.and_eq_true] at hl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simpa using hl.1
  | n, y :: ys, i + 1, x, hl, h => by
      simp only [allIdx, Bool.and_eq_true] at hl
      have := allIdx_get f (n + 1) ys i x hl.2 (by simpa using h)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

end Tile.Construction.Select.StoreSpelling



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

theorem withTable_extras : (D.withTable kt ot).extras = D.extras := rfl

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

/-- A row of `D` comes from an option of its source state. -/
theorem row_opt (D : Data) (r : Row) (hr : r ∈ D.rows) :
    ∃ o ∈ D.opts r.s r.b, r.t = o.2 := by
  unfold Data.rows at hr
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  obtain ⟨s, -, b, -, o, ho, rfl⟩ := hr
  exact ⟨o, ho, rfl⟩

theorem slots_BF1e : BF1e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem slots_BF2e : BF2e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem slots_BF3e : BF3e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem keyTable_BF1e : BF1e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem keyTable_BF2e : BF2e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem keyTable_BF3e : BF3e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem n_BF1e : BF1e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem n_BF2e : BF2e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem n_BF3e : BF3e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem extras_BF1e : BF1e.data.extras = BF.data.extras := by
  simp only [BF1e.data, BF.data, BF1e.extras, BF.extras, BF1e.guardTile, BF.guardTile,
    BF1e.headALIGN, BF.headALIGN, BF1e.headPACE, BF.headPACE, BF1e.headFUP, BF.headFUP,
    BF1e.headbterm, BF.headbterm]

theorem extras_BF2e : BF2e.data.extras = BF.data.extras := by
  simp only [BF2e.data, BF.data, BF2e.extras, BF.extras, BF2e.guardTile, BF.guardTile,
    BF2e.headALIGN, BF.headALIGN, BF2e.headPACE, BF.headPACE, BF2e.headFUP, BF.headFUP,
    BF2e.headbterm, BF.headbterm]

theorem extras_BF3e : BF3e.data.extras = BF.data.extras := by
  simp only [BF3e.data, BF.data, BF3e.extras, BF.extras, BF3e.guardTile, BF.guardTile,
    BF3e.headALIGN, BF.headALIGN, BF3e.headPACE, BF.headPACE, BF3e.headFUP, BF.headFUP,
    BF3e.headbterm, BF.headbterm]

theorem optTable_BF1e : BF1e.data.optTable = BFSide.optTable BF.data.optTable 1 :=
  show BFSide.optTable BF.optTable 1 = BFSide.optTable BF.optTable 1 from rfl

theorem optTable_BF2e : BF2e.data.optTable = BFSide.optTable BF.data.optTable 2 :=
  show BFSide.optTable BF.optTable 2 = BFSide.optTable BF.optTable 2 from rfl

theorem optTable_BF3e : BF3e.data.optTable = BFSide.optTable BF.data.optTable 3 :=
  show BFSide.optTable BF.optTable 3 = BFSide.optTable BF.optTable 3 from rfl

/-- A row property survives an overwrite when it holds for the new row. -/
theorem optRows_all_set (p : List (Bool × ℕ) → Bool) (t : List (List (Bool × ℕ)))
    (index : ℕ) (row : List (Bool × ℕ)) (ht : t.all p = true) (hr : p row = true) :
    (t.set index row).all p = true := by
  induction t generalizing index with
  | nil => simp
  | cons head tail ih =>
      simp only [List.all_cons, Bool.and_eq_true] at ht
      cases index with
      | zero =>
          change (row :: tail).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using And.intro hr ht.2
      | succ index =>
          change (head :: tail.set index row).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using
            And.intro ht.1 (ih index ht.2)

/-- Overwrites preserve a row property that every replacement row has. -/
theorem optRows_setRows_all (p : List (Bool × ℕ) → Bool)
    (t : List (List (Bool × ℕ))) (rows : List (ℕ × List (Bool × ℕ)))
    (ht : t.all p = true) (hr : rows.all (fun row => p row.2) = true) :
    (BFSide.setRows t rows).all p = true := by
  induction rows generalizing t with
  | nil => exact ht
  | cons row rows ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hr
      change (BFSide.setRows (t.set row.1 row.2) rows).all p = true
      exact ih _ (optRows_all_set p t row.1 row.2 ht hr.1) hr.2

/-- The side-digit rewiring preserves a row property of the base table that the six
replacement rows have. -/
theorem optRows_optTable_all (p : List (Bool × ℕ) → Bool)
    (base : List (List (Bool × ℕ))) (d : ℕ) (hb : base.all p = true)
    (hzero : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (hone : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    (BFSide.optTable base d).all p = true := by
  have hzero' : (if d % 2 = 1 then BFSide.bit0Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hzero
    · rfl
  have hone' : (if d / 2 % 2 = 1 then BFSide.bit1Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hone
    · rfl
  unfold BFSide.optTable
  exact optRows_setRows_all p _ _ (optRows_setRows_all p base _ hb hzero') hone'

/-- A row property of the `BF` option table and of the six replacement rows holds on the
side-`d` option table. -/
theorem optAll_BF1e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF1e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 1 h h0 h1

theorem optAll_BF2e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF2e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 2 h h0 h1

theorem optAll_BF3e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF3e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 3 h h0 h1

end Tile.Construction.Select.ReachTable



end

-- source: Tile.Construction.Select.StockSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

/-- Twelve fixed names, one per used state number (`stationPositiveQOrder_size`), and `halt`. -/
theorem keyNames_size : keyNames.size = 2912 := by
  have h := stationPositiveQOrder_size
  simp [stationPositiveQOrder] at h
  simp [keyNames, h]

theorem stationNames_size : stationNames.size = 2904 := by
  unfold stationNames
  rw [Array.size_map, stationStateNames_size]

/-- A label whose template has its arity (at most `2`) and whose values index the template's
name table is spelled. -/
theorem nativeSpell_isSome (odd : Bool) (l : Label) (ar : Nat) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar, km, t))
    (hlen : l.2.length = ar) (hle : ar ≤ 2)
    (hn : ∀ a ∈ l.2, a < (if km then keyNames else stationNames).size) :
    ∃ v, nativeSpell? odd l = some v := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  generalize (if km = true then keyNames else stationNames) = N at hn ⊢
  obtain ⟨c, vs⟩ := l
  dsimp only at hlen hn ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
  · simp only [List.length_nil] at hlen
    subst hlen
    exact ⟨_, rfl⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    subst hlen
    have ha := hn a (by simp)
    exact ⟨t.replace "{0}" N[a], by simp [Array.getElem?_eq_getElem ha]⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    subst hlen
    have ha := hn a (by simp)
    have hb := hn b (by simp)
    exact ⟨(t.replace "{0}" N[a]).replace "{1}" N[b],
      by simp [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem hb]⟩
  · simp only [List.length_cons] at hlen
    omega

theorem faceOK_spec {c : ℕ} {A : List Sel} (h : faceOK c A = true) :
    ∃ ar km t, evenTemplates[c]? = some (ar, km, t) ∧ A.length = ar ∧ ar ≤ 2 ∧
      (km = true → ∀ a ∈ A, a = Sel.key) ∧ (km = false → ∀ a ∈ A, a ≠ Sel.key) := by
  unfold faceOK at h
  split at h
  · rename_i ar km t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨ar, km, t, ht, h1, h2, fun hk => ?_, fun hk => ?_⟩
    · subst hk
      simpa using h3
    · subst hk
      simpa using h3
  · cases h

/-- **Every stock label is spelled from a template.** -/
theorem stock_valid (D : Data) (hc : stockCheck D = true) (l : Label)
    (hl : ∃ s ∈ D.stock, ∃ e, s e = some l) :
    (∃ e', evenTemplates[l.1]? = some e') ∧ ∃ v, nativeSpell? false l = some v := by
  unfold stockCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, hextras⟩, hkeys⟩, hopts⟩, hn⟩ := hc
  obtain ⟨s, hs, e, hse⟩ := hl
  unfold Data.stock at hs
  rw [List.mem_toFinset, List.mem_append, List.mem_flatMap] at hs
  rcases hs with ⟨r, hr, hsr⟩ | hs
  · unfold Data.stationTiles at hsr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsr
    unfold Data.tile at hse
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hse
    have hbb : (r.b, r.bp) ∈ shapes := by
      cases r.b <;> cases r.bp <;> simp [shapes]
    have h1 := hslots _ hbb x hx e (mem_directions e)
    simp only [hf] at h1
    obtain ⟨ar, km, t, ht, hlen, hle, hkm, hnkm⟩ := faceOK_spec h1
    refine ⟨⟨_, ht⟩, nativeSpell_isSome false _ ar km t (by simpa using ht)
      (by simpa using hlen) hle ?_⟩
    intro a ha
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨o, ho, hto⟩ := Tile.Construction.Select.ReachTable.row_opt D r hr
    have hrs : r.s < D.n := by
      unfold Data.rows at hr
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      obtain ⟨s', hs', b', -, o', -, rfl⟩ := hr
      exact hs'
    have hrt : r.t < 2904 := by
      rw [hto]
      unfold Data.opts at ho
      rw [List.getD_eq_getElem?_getD] at ho
      cases hget : D.optTable[2 * r.s + r.b.toNat]? with
      | none => rw [hget] at ho; simp at ho
      | some os =>
        rw [hget] at ho
        exact hopts os (List.mem_of_getElem? hget) o ho
    cases km
    · have hne := hnkm rfl sl hsl
      simp only [Bool.false_eq_true, ↓reduceIte, stationNames_size]
      cases sl with
      | s => simp only [evalSel]; omega
      | t => simp only [evalSel]; omega
      | key => exact absurd rfl hne
    · have heq := hkm rfl sl hsl
      subst heq
      simp only [↓reduceIte, keyNames_size, evalSel]
      unfold Data.keyOf
      rw [List.getD_eq_getElem?_getD]
      cases hget : D.keyTable[r.t]? with
      | none => simp
      | some k => simpa using hkeys k (List.mem_of_getElem? hget)
  · have h1 := hextras s hs e (mem_directions e)
    rw [hse] at h1
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h1
    exact h1

theorem stockCheck_BF : stockCheck BF.data = true := by decide +kernel

/-- `stockCheck` reads the shapes, the extras, the key table, the state count and the option
targets: it holds on a data with the stock and key table of a checked data whose option targets
are states. -/
theorem stockCheck_of_stock {D E : Data} (hs : D.slots = E.slots) (he : D.extras = E.extras)
    (hk : D.keyTable = E.keyTable) (hn : D.n = E.n)
    (ho : D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) = true)
    (hE : stockCheck E = true) : stockCheck D = true := by
  unfold stockCheck at hE ⊢
  rw [hs, he, hk, hn, ho, Bool.and_true]
  simp only [Bool.and_eq_true] at hE ⊢
  exact ⟨hE.1.1, hE.2⟩

/-- The option-target part of `stockCheck`. -/
theorem stockCheck_opts {D : Data} (h : stockCheck D = true) :
    D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) = true := by
  unfold stockCheck at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

/-- The six replacement rows of the side digit target states. -/
theorem sideRows_targets :
    BFSide.bit0Rows.all (fun row => row.2.all fun o => decide (o.2 < 2904)) = true ∧
      BFSide.bit1Rows.all (fun row => row.2.all fun o => decide (o.2 < 2904)) = true := by
  decide

theorem stockCheck_BF1e : stockCheck BF1e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF1e
      Tile.Construction.Select.ReachTable.extras_BF1e
    Tile.Construction.Select.ReachTable.keyTable_BF1e Tile.Construction.Select.ReachTable.n_BF1e
    (Tile.Construction.Select.ReachTable.optAll_BF1e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

theorem stockCheck_BF2e : stockCheck BF2e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF2e
      Tile.Construction.Select.ReachTable.extras_BF2e
    Tile.Construction.Select.ReachTable.keyTable_BF2e Tile.Construction.Select.ReachTable.n_BF2e
    (Tile.Construction.Select.ReachTable.optAll_BF2e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

theorem stockCheck_BF3e : stockCheck BF3e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF3e
      Tile.Construction.Select.ReachTable.extras_BF3e
    Tile.Construction.Select.ReachTable.keyTable_BF3e Tile.Construction.Select.ReachTable.n_BF3e
    (Tile.Construction.Select.ReachTable.optAll_BF3e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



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

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF1e.extras_eq : BF1e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF1e.data_eq).trans (Data.withTable_extras _ _ _)

theorem BF2e.extras_eq : BF2e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF2e.data_eq).trans (Data.withTable_extras _ _ _)

theorem BF3e.extras_eq : BF3e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF3e.data_eq).trans (Data.withTable_extras _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

theorem evenData_extras : ∀ i : Fin 4, (evenData i).extras = BF.data.extras
  | 0 => rfl
  | 1 => BF1e.extras_eq
  | 2 => BF2e.extras_eq
  | 3 => BF3e.extras_eq

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalog
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Tile.Construction.Family.Inventory.mem_fibre, mem_seamStock_iff I hold,
      Tile.Construction.Family.Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamBFFree
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_faces_take9 : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    (seamFork j p d).all (fun l => l.toList.take 9 != bfChars) = true := by
  decide +kernel

/-- **No face of an inserted seam key is in the CBP namespace.** -/
theorem seamFork_face_not_BF (j : Fin 4) (p : Bool) (d : Direction 3) (l : String)
    (h : seamFork j p d = some l) : ¬ bfChars <+: l.toList := by
  have hall := seamFork_faces_take9 j p d
  rw [h] at hall
  exact not_prefix_of_take9 l hall

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalogProduction
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair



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

end Tile.Construction.Passes.Delay.DepositRepairStock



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

/-- Under the codebook certificate, every side-zero spelling the station
parser returns is in a CBP-native class. -/
theorem cbp_native_class (hcb : CBPCodebookNamespaced) (odd : Bool)
    (l : Tile.Construction.Select.Select.Label) (x : String)
    (h : nativeSpell? odd l = some x) : CBPNative x := by
  cases htpl : (if odd then oddTemplates else evenTemplates)[l.1]? with
  | none =>
    simp only [nativeSpell?, htpl] at h
    split at h
    · exact hcb.2 odd _ x h
    · contradiction
  | some t =>
    obtain ⟨arity, keyMode, template⟩ := t
    have ht := hcb.1 odd l.1 (arity, keyMode, template) htpl
    simp only [nativeSpell?, htpl] at h
    generalize (if keyMode then keyNames else stationNames) = names at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst x
      exact Or.inl ht
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hx
      subst x
      exact Or.inl (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
      simp only [Option.pure_def, Option.some.injEq] at hy
      subst x
      exact Or.inl (cbp_fill_pre _ arg' "{1}" (Or.inr rfl)
        (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht))
    · contradiction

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

-- source: Tile.Construction.Select.CertNative
section

set_option autoImplicit false

namespace Tile.Construction.Select.CertNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertSel

/-- **The certificate from the exhaustion.** -/
theorem certSel_of_exhaustion (T : BFSelectTable) (S : System 3 Label)
    (f : PTile → PhysicalTile 3 String) (σ : Direction 3 → Direction 3) (U : System 3 String)
    (hτ : U.temperature = 1) (hob : T.base.data.driver.Obligations S (selIndex S))
    (hex : SelExhaustion T S f σ U) : CertSel T S f σ U (X0 T) :=
  ⟨hτ, hob, fun t e hX => hex t e (not_not.mp hX)⟩

/-- **Conversely**, any certificate with an admissible `X` gives the exhaustion on the faces
`X` does not except; with `X0` exactly the exhaustion. -/
theorem exhaustion_of_certSel (T : BFSelectTable) (S : System 3 Label)
    (f : PTile → PhysicalTile 3 String) (σ : Direction 3 → Direction 3) (U : System 3 String)
    (h : CertSel T S f σ U (X0 T)) : SelExhaustion T S f σ U :=
  fun t e hc => h.recv t e (not_not.mpr hc)

end Tile.Construction.Select.CertNative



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

open Tile.Construction.Select.CertSel

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft cbp_native_class replace_keep replace_hit NoStartIn)

theorem BStem.lit {ℓ : String} (h : BSep ℓ) : BStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem BStem.append {ℓ : String} (h : BStem ℓ) (x : String) : BStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem BStem.not_BFNs {ℓ : String} (h : BStem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  rcases List.prefix_or_prefix_of_prefix hb (prefix_append_str p rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

theorem DigitBF.inj {k k' : Fin 4} {ℓ : String} (h : DigitBF k ℓ) (h' : DigitBF k' ℓ) :
    k = k' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  have h1 : (bfStem ++ toString k.val).toList <+: ℓ.toList := by
    rw [hr]; exact prefix_append_str _ _
  have h2 : (bfStem ++ toString k'.val).toList <+: ℓ.toList := by
    rw [hr']; exact prefix_append_str _ _
  have hlen : (bfStem ++ toString k.val).toList.length ≤
      (bfStem ++ toString k'.val).toList.length := by
    fin_cases k <;> fin_cases k' <;> decide
  have := List.prefix_of_prefix_length_le h1 h2 hlen
  revert this
  fin_cases k <;> fin_cases k' <;> decide

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

theorem noStart_BFk_FUP0 (k : Fin 4) : NoStartIn (bfStem ++ toString k.val) "FUP0" := by
  fin_cases k <;> decide

theorem lit_two_replace_b (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : BSep L) :
    BStem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

theorem sideSpell_class (k : Fin 4) (x : String) (hx : CBPNative x) :
    DigitBF k (sideSpell k x) ∨ BStem (sideSpell k x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · left
    have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString k.val ++ t1) =
        (bfStem ++ toString k.val) ++ t1 := by
      simp only [bfStem, ← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep (bfStem ++ toString k.val) t1 "FUP0"
      ("FUP" ++ toString k.val) (by decide) (noStart_BFk_FUP0 k)
    rw [h2]
    exact ⟨t2, rfl⟩
  · right
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString k.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString k.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString k.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    right
    exact lit_two_replace_b _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem invalid_class (k : Fin 4) (n : Nat) :
    BStem (sideSpell k ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString k.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString k.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- **Station spellings of side `k`** are in the side-`k` namespace or separated from it
(given the codebook certificate `CBPCodebookNamespaced`). -/
theorem spell_class (hcb : CBPCodebookNamespaced) (k : Fin 4) (l : Bool × Label) :
    DigitBF k (spell k l) ∨ BStem (spell k l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact Or.inr (invalid_class k l.2.1)
  | some x => exact sideSpell_class k x (cbp_native_class hcb l.1 l.2 x h)

/-- **Keyed-route spellings of side `k`** are in the side-`k` namespace or separated. -/
theorem route_class (k : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    DigitBF k (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) ∨
      BStem (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) := by
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
      Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key
    case align =>
      left; exact ⟨_, by simp only [bfStem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc]; rfl⟩
    case pace =>
      left; exact ⟨_, by simp only [bfStem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc]; rfl⟩
    case fup =>
      right
      simp only [Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc]
      rw [← String.append_assoc (s₁ := "c43-r1-") (s₂ := "FUP"),
        show ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" by decide]
      exact BStem.append (BStem.lit (by decide)) _
    case bterm =>
      right
      simp only [Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc,
          String.empty_append]
      rw [← String.append_assoc (s₁ := "c43-r1-") (s₂ := "north[north17[base,lo["),
        show ("c43-r1-" : String) ++ "north[north17[base,lo[" = "c43-r1-north[north17[base,lo["
          by decide]
      exact BStem.append (BStem.lit (by decide)) _
  all_goals
    left
    exact ⟨_, by simp only [Tile.Construction.Family.SelectKeyedRoute.spell, bfStem,
      Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc]; rfl⟩

end CBPGrammar

/-- **Every face label of the installed CBP family of side `k`** is in the side-`k`
namespace or separated from `c43-r1-BF` (frames only append). -/
theorem cbp_face_class (hcb : CBPCodebookNamespaced) (k : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).FaceLabelsIn
      (fun _ ℓ => DigitBF k ℓ ∨ BStem ℓ) := by
  intro i e l h
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound k i e l h
  have hcls : DigitBF k s ∨ BStem s := by
    rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
    · exact spell_class hcb k g
    · exact route_class k parity key p
  unfold Tile.Construction.Frames.Frozen.label
  rcases hcls with h1 | h1
  · exact Or.inl (h1.append _)
  · exact Or.inr (h1.append _)

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

theorem liftTile_comp {A B C : Type} (g : B → C) (h : A → B) (s : PhysicalTile 3 A) :
    GlueLift.liftTile g (GlueLift.liftTile h s) = GlueLift.liftTile (g ∘ h) s := by
  funext d; simp [GlueLift.liftTile, Option.map_map]

/-- The pinned renderer of an even tile is the installed even-leaf image. -/
theorem render_eq (k : Fin 4) (s : PTile) :
    renderSelect k false s = Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (GlueLift.liftTile (spell k) (GlueLift.liftTile (fun l => (false, l)) s)) := by
  rw [liftTile_comp]; rfl

/-- Rendered even tiles of the side-`k` data are installed. -/
theorem render_mem (k : Fin 4) (De Do : Data) (hcbp : Tile.Construction.Passes.Cbp.Elbow.cbp k =
    Tile.Construction.Passes.Cbp.Elbow.cbpFamily De Do)
    (s : PTile) (hs : s ∈ De.stock) :
    renderSelect k false s ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.cbp k)).stock := by
  change _ ∈ (Tile.Construction.Family.Select.physicalFamily k).stock
  rw [Tile.Construction.Family.Select.stock_physicalFamily, render_eq]
  apply Finset.mem_image_of_mem
  rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift, hcbp,
      Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
  exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem σk_opp (d : Direction 3) : (σk k d).opposite = σk k d.opposite :=
  (Geometry.QuarterTurn.rotateDirection_opposite _ d).symm

theorem render_face (s : PTile) (d : Direction 3) :
    renderSelect k false s (σk k d) =
      (s d).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) := by
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp [GlueLift.liftTile, Option.map_map, Function.comp_def]

/-- **The SELECT exhaustion for the even renderer of side `k`**, from the CBP grammar, the
outside census `hcen` (with its foreign-port set `FB`), and the named codebook facts
`H0`–`H4` on the labels of checked faces. The joint system enters only through `hinc`: the
receivers of a CBP-namespace (`BFNs`) label are the corresponding fibre of the v7g catalog
`r5Inventory`. `selExhaustion_even` (old stock) and `selExhaustion_even_installed` (the
P5-repaired installed stock) supply it. -/
theorem selExhaustion_even_of_fibre (Do : Data)
    (hcbp : Tile.Construction.Passes.Cbp.Elbow.cbp k =
        Tile.Construction.Passes.Cbp.Elbow.cbpFamily T.base.data Do)
    (U : System 3 String)
    (hinc : ∀ (u : PhysicalTile 3 String) (e : Direction 3) (L : String), u e = some L →
      BFNs L → incomingTiles U u e = Tile.Construction.Labels.Inventory.r5Inventory.fibre e.opposite
          (some L))
    (S0 : System 3 Label) (hS0 : S0.tileSet = T.base.data.stock) (hS0g : S0.glue = physics)
    (hcb : CBPCodebookNamespaced)
    (FB : Direction 3 → String → Prop)
    (hcen : ∀ f, (∀ s, f ≠ .cbp s) →
      (Tile.Construction.Labels.Inventory.r5Inventory.family f).FaceLabelsIn
          (fun d ℓ => BFNs ℓ → FB d ℓ))
    (H0 : ∀ l, CL T l → DigitBF k (spell k (false, l)))
    (H1 : ∀ l, CL T l → ∀ s ∈ T.base.data.stock, ∀ d l', s d = some l' →
      spell k (false, l') = spell k (false, l) → l' = l)
    (H2 : ∀ l, CL T l → ∀ s ∈ Do.elbow.stock, ∀ d l', s d = some l' →
      spell k (true, l') ≠ spell k (false, l))
    (H3 : ∀ l, CL T l → ∀ parity key p,
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠ spell k (false, l))
    (H4 : ∀ t e l, Checked T t e → t e = some l →
      ¬ FB (σk k e).opposite (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l)))) :
    SelExhaustion T S0 (renderSelect k false) (σk k) U := by
  intro t e hc
  have hsrc : ∀ v, v ∈ incomingTiles S0 t e ↔ v ∈ T.base.data.stock ∧ v e.opposite = t e ∧
      (t e).isSome := by
    intro v
    rw [mem_incomingTiles, hS0]
    constructor
    · rintro ⟨hv, hb⟩
      have hb' : 0 < S0.glue.bond (v e.opposite) (t e) := hb
      obtain ⟨g, h1, h2, -⟩ := (GluePhysics.bond_pos_iff _ _ _).1 hb'
      exact ⟨hv, h1.trans h2.symm, by rw [h2]; rfl⟩
    · rintro ⟨hv, he, hs⟩
      refine ⟨hv, ?_⟩
      show 0 < S0.glue.bond (v e.opposite) (t e)
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hs
      rw [he, hg]
      exact (GluePhysics.bond_pos_iff _ _ _).2 ⟨g, rfl, rfl, by rw [hS0g]; simp [physics]⟩
  cases hte : t e with
  | none =>
    have hft : renderSelect k false t (σk k e) = none := by rw [render_face, hte]; rfl
    ext u
    constructor
    · intro hu
      rw [mem_incomingTiles] at hu
      have hb : 0 < U.glue.bond (u (σk k e).opposite) (renderSelect k false t (σk k e)) := hu.2
      rw [hft] at hb
      obtain ⟨g, -, h2, -⟩ := (GluePhysics.bond_pos_iff _ _ _).1 hb
      cases h2
    · intro hu
      obtain ⟨v, hv, -⟩ := Finset.mem_image.mp hu
      have := ((hsrc v).1 hv).2.2
      rw [hte] at this
      cases this
  | some l =>
    have hcl : CL T l := ⟨t, e, hc, hte⟩
    set L := Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        k) (spell k (false, l)) with hL
    have hft : renderSelect k false t (σk k e) = some L := by rw [render_face, hte]; rfl
    have hLd : DigitBF k L := (H0 l hcl).append _
    rw [hinc _ _ _ hft hLd.BFNs]
    ext u
    rw [Tile.Construction.Family.Inventory.mem_fibre]
    constructor
    · rintro ⟨hus, hul⟩
      obtain ⟨fam, hfam⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hus
      by_cases hf : ∃ k', fam = .cbp k'
      · obtain ⟨k', rfl⟩ := hf
        by_cases hk : k' = k
        · subst hk
          change u ∈ (Tile.Construction.Family.Select.physicalFamily k').stock at hfam
          rw [Tile.Construction.Family.Select.stock_physicalFamily] at hfam
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hfam
          rw [σk_opp, Tile.Construction.Frames.Frozen.tile_apply, σk_symm] at hul
          rw [Tile.Construction.Family.Select.stringFamily,
              Tile.Construction.Family.Family.stock_union, Finset.mem_union] at hv
          rcases hv with hv | hv
          · rw [Tile.Construction.Family.Select.stationStringFamily,
              Tile.Construction.Family.Family.stock_lift, hcbp,
              Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily] at hv
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
            rcases Finset.mem_union.mp hw with hw | hw
            · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
              simp only [GlueLift.liftTile, Option.map_map, Option.map_eq_some_iff,
                Function.comp_apply] at hul
              obtain ⟨l', hl', hL'⟩ := hul
              have hsp := Tile.Construction.Frames.Frozen.label_injective _ hL'
              have hll := H1 l hcl s hs _ l' hl' hsp
              subst hll
              refine Finset.mem_image.mpr ⟨s, (hsrc s).2 ⟨hs, by rw [hl', hte], by rw [hte]; rfl⟩,
                  ?_⟩
              rw [render_eq]
            · exfalso
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
              simp only [GlueLift.liftTile, Option.map_map, Option.map_eq_some_iff,
                Function.comp_apply] at hul
              obtain ⟨l', hl', hL'⟩ := hul
              exact H2 l hcl s hs _ l' hl' (Tile.Construction.Frames.Frozen.label_injective _ hL')
          · exfalso
            obtain ⟨idx, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hv
            change (Tile.Construction.Family.SelectKeyedRoute.sourceTile k' idx _).map _ = _ at hul
            obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp hul
            obtain ⟨pt, -, rfl⟩ := Option.map_eq_some_iff.mp ha
            exact H3 l hcl _ _ _ (Tile.Construction.Frames.Frozen.label_injective _ hL')
        · exfalso
          obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hfam
          rcases cbp_face_class hcb k' i _ L hul with h1 | h1
          · exact hk (h1.inj hLd)
          · exact h1.not_BFNs hLd.BFNs
      · exfalso
        push_neg at hf
        obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hfam
        exact H4 t e l hc hte (hcen fam (fun s h => hf s h) i _ L hul hLd.BFNs)
    · intro hu
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hs1, hs2, -⟩ := (hsrc s).1 hs
      refine ⟨Tile.Construction.Family.Inventory.mem_stock.mpr
          ⟨.cbp k, render_mem k _ Do hcbp s hs1⟩, ?_⟩
      rw [σk_opp, render_face, hs2, hte]
      rfl

/-- CBP-namespace receivers in the P5-repaired installed stock are the v7g catalog fibre:
neither a deleted key nor an inserted seam key carries a `c43-r1-BF` label on any face
(`Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF`, `seamFork_face_not_BF`), so
`r5InventorySeam_fibre_eq` applies with both side conditions. -/
theorem installed_incoming_eq_oldFibre (U : System 3 String)
    (hU : U.tileSet = Tile.Construction.Platform.TileNumbering.installedInventory.stock)
        (hpos : ∀ g, 0 < U.glue.strength g)
    (u : PhysicalTile 3 String) (e : Direction 3) (L : String) (hu : u e = some L)
    (hL : BFNs L) :
    incomingTiles U u e = Tile.Construction.Labels.Inventory.r5Inventory.fibre e.opposite
        (some L) := by
  have hb : Tile.Construction.FrameZero.ApexSeamRepair.bfChars <+: L.toList := by
    have hs : bfStem.toList = Tile.Construction.FrameZero.ApexSeamRepair.bfChars := by
        unfold bfStem; decide +kernel
    rw [← hs]
    exact hL
  rw [Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.incomingTiles_eq_fibre U hU hpos u
      e L hu]
  apply Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
  · intro j p _ h
    exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j p _ L h hb
  · intro j p _ h
    exact Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF j p _ L h hb

/-- **The SELECT exhaustion, P5-repaired installed stock**
(`Tile.Construction.Platform.TileNumbering.installedInventory`). Same conclusion and same
census/codebook premises as `selExhaustion_even`; only the stock hypothesis differs. -/
theorem selExhaustion_even_installed (Do : Data)
    (hcbp : Tile.Construction.Passes.Cbp.Elbow.cbp k =
        Tile.Construction.Passes.Cbp.Elbow.cbpFamily T.base.data Do)
    (U : System 3 String)
        (hU : U.tileSet = Tile.Construction.Platform.TileNumbering.installedInventory.stock)
    (hpos : ∀ g, 0 < U.glue.strength g)
    (S0 : System 3 Label) (hS0 : S0.tileSet = T.base.data.stock) (hS0g : S0.glue = physics)
    (hcb : CBPCodebookNamespaced)
    (FB : Direction 3 → String → Prop)
    (hcen : ∀ f, (∀ s, f ≠ .cbp s) →
      (Tile.Construction.Labels.Inventory.r5Inventory.family f).FaceLabelsIn
          (fun d ℓ => BFNs ℓ → FB d ℓ))
    (H0 : ∀ l, CL T l → DigitBF k (spell k (false, l)))
    (H1 : ∀ l, CL T l → ∀ s ∈ T.base.data.stock, ∀ d l', s d = some l' →
      spell k (false, l') = spell k (false, l) → l' = l)
    (H2 : ∀ l, CL T l → ∀ s ∈ Do.elbow.stock, ∀ d l', s d = some l' →
      spell k (true, l') ≠ spell k (false, l))
    (H3 : ∀ l, CL T l → ∀ parity key p,
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠ spell k (false, l))
    (H4 : ∀ t e l, Checked T t e → t e = some l →
      ¬ FB (σk k e).opposite (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l)))) :
    SelExhaustion T S0 (renderSelect k false) (σk k) U :=
  selExhaustion_even_of_fibre T k Do hcbp U
    (fun u e L hu hL => installed_incoming_eq_oldFibre U hU hpos u e L hu hL)
    S0 hS0 hS0g hcb FB hcen H0 H1 H2 H3 H4

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

theorem cbp_tab (k : Fin 4) : Tile.Construction.Passes.Cbp.Elbow.cbp k =
    Tile.Construction.Passes.Cbp.Elbow.cbpFamily (tab k).base.data (oddD k) := by
  fin_cases k <;> rfl

theorem srcSys_obligations (T : BFSelectTable) :
    T.base.data.driver.Obligations (srcSys T) (selIndex (srcSys T)) :=
  T.base.data.driver_obligations T.base.wf (srcSys T) rfl (subset_refl _)
    (fun v hv => Or.inl hv)

/-- `pinnedCert` over the P5-repaired installed stock
(`Tile.Construction.Platform.TileNumbering.installedInventory`). -/
theorem pinnedCert_installed (k : Fin 4) (U : System 3 String) (hτ : U.temperature = 1)
    (hU : U.tileSet = Tile.Construction.Platform.TileNumbering.installedInventory.stock)
        (hpos : ∀ g, 0 < U.glue.strength g)
    (hcb : CBPCodebookNamespaced) (FB : Direction 3 → String → Prop)
    (hcen : ∀ f, (∀ s, f ≠ .cbp s) →
      (Tile.Construction.Labels.Inventory.r5Inventory.family f).FaceLabelsIn
          (fun d ℓ => BFNs ℓ → FB d ℓ))
    (H0 : ∀ l, CL (tab k) l → DigitBF k (spell k (false, l)))
    (H1 : ∀ l, CL (tab k) l → ∀ s ∈ (tab k).base.data.stock, ∀ d l', s d = some l' →
      spell k (false, l') = spell k (false, l) → l' = l)
    (H2 : ∀ l, CL (tab k) l → ∀ s ∈ (oddD k).elbow.stock, ∀ d l', s d = some l' →
      spell k (true, l') ≠ spell k (false, l))
    (H3 : ∀ l, CL (tab k) l → ∀ parity key p,
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠ spell k (false, l))
    (H4 : ∀ t e l, Checked (tab k) t e → t e = some l →
      ¬ FB (σk k e).opposite (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l)))) :
    CertSel (tab k) (srcSys (tab k)) (renderSelect k false) (σk k) U (X0 (tab k)) :=
  certSel_of_exhaustion _ _ _ _ _ hτ (srcSys_obligations _)
    (selExhaustion_even_installed (tab k) k (oddD k) (cbp_tab k) U hU hpos (srcSys (tab k)) rfl rfl
        hcb FB
      hcen H0 H1 H2 H3 H4)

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

/-- Every actual option is chosen by one of the two driver acts. This is a
structural consequence of the existing one-or-two-options WF theorem. -/
theorem pick_exists (D : Data) (hW : D.WF) (s : Nat) (hs : s < D.n)
    (b : Bool) (o : Bool × Nat) (ho : o ∈ D.opts s b) :
    ∃ a : Bool, D.pick s b a = o := by
  rcases hW.opts_cases s hs b with ⟨o₀, hopt⟩ | ⟨o₀, o₁, hopt⟩
  · have heq : o = o₀ := by simpa only [hopt, List.mem_singleton] using ho
    subst o
    exact ⟨false, by simp [Data.pick, hopt]⟩
  · have heq : o = o₀ ∨ o = o₁ := by
      simpa [hopt] using ho
    rcases heq with rfl | rfl
    · exact ⟨false, by simp [Data.pick, hopt]⟩
    · exact ⟨true, by simp [Data.pick, hopt]⟩

/-- Reindex an arbitrary actual row through the installed driver's rowOf.
There is no uniqueness assertion: duplicated choices need not be identified. -/
theorem rowOf_exists (D : Data) (hW : D.WF) (r : Row) (hr : r ∈ D.rows) :
    ∃ a : Bool, D.rowOf r.s r.b a = r := by
  obtain ⟨hs, ho⟩ := (D.mem_rows r).mp hr
  obtain ⟨a, ha⟩ := pick_exists D hW r.s hs r.b (r.bp, r.t) ho
  refine ⟨a, ?_⟩
  unfold Data.rowOf
  rw [ha]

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

/-- Exact source coverage: all actual station occurrences, plus the actual
extras. This does not remove the extras or replace them with a closure premise. -/
theorem stock_coverage (D : Data) (v : PTile) :
    v ∈ D.stock ↔ (∃ o : Occurrence D, v = o.sourceTile) ∨ v ∈ D.extras := by
  constructor
  · intro hv
    rcases (D.mem_stock v).mp hv with ⟨r, hr, x, hx, hvx⟩ | he
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      exact Or.inl ⟨⟨r, hr, j, x, hj⟩, hvx⟩
    · exact Or.inr he
  · rintro (⟨o, rfl⟩ | he)
    · exact o.source_mem
    · exact (D.mem_stock v).mpr (Or.inr he)

namespace EvenOccurrence

variable {k : Fin 4}

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence



end

-- source: Tile.Construction.Select.BondGraph
section

set_option autoImplicit false

namespace Tile.Construction.Select.BondGraph

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind Slot Sel pos xm xp ym yp zm zp)

open Tile.Construction.Native.SelectClassifier (installedData)

/-- The installed even leaf of every side has the station shapes of side `0`. -/
theorem installed_slots (i : Fin 4) :
    (installedData i false).slots = Tile.Construction.Select.Select.BF.data.slots :=
  Tile.Construction.Family.Select.evenData_slots i

/-- Every direction is one of the six. -/
theorem dir_mem_dirs (f : Direction 3) : f ∈ dirs := by
  obtain ⟨a, s⟩ := f
  fin_cases a <;> cases s <;> decide

theorem pathOK_cons (x y : Slot) (rest : List Slot) :
    PathOK (x :: y :: rest) = ((dirs.any fun e => bonded x y e) && PathOK (y :: rest)) := rfl

/-- Two slots meeting on face `o` with one symbolic face are bonded. -/
theorem bonded_of_faces {x y : Slot} {o : Direction 3} {F : ℕ × List Sel}
    (hpos : Tile.ATAM.nbr x.1 o = y.1) (hx : x.2.1.face o = some F)
    (hy : y.2.1.face o.opposite = some F) :
    (dirs.any fun e => bonded x y e) = true :=
  List.any_eq_true.mpr ⟨o, dir_mem_dirs o, by simp [bonded, hpos, hx, hy]⟩

theorem face_of_uniqueB (D : Tile.Construction.Select.Select.Data) {o : Direction 3}
    {κ κ' : Kind}
    (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Tile.Construction.Select.Select.Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem face_of_uniqueRowB (D : Tile.Construction.Select.Select.Data) {b bp : Bool}
    {o : Direction 3}
    {κ κ' : Kind} (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Tile.Construction.Select.Select.Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem face_of_choiceB (D : Tile.Construction.Select.Select.Data) {b : Bool}
    {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Tile.Construction.Select.Select.Data.choiceB at h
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

/-- **A checked route is a bonded path**: each step of `Data.routeB` meets the next slot on
the route direction with one symbolic face (`uniqueB`, `uniqueRowB`, or `choiceB` with the
choice slots carrying the choice kind). -/
theorem pathOK_of_routeB (D : Tile.Construction.Select.Select.Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Tile.Construction.Select.Select.Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → PathOK l = true
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | x :: y :: rest, occ, hch, h => by
    simp only [Tile.Construction.Select.Select.Data.routeB, Bool.and_eq_true, decide_eq_true_eq]
        at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    rw [pathOK_cons, Bool.and_eq_true]
    refine ⟨?_, pathOK_of_routeB D b bp final (y :: rest) (x.1 :: occ)
      (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · obtain ⟨F, hx, hy⟩ := face_of_uniqueB D hrecv
        exact bonded_of_faces hpos hx hy
      · obtain ⟨F, hx, hy⟩ := face_of_uniqueRowB D hrecv
        exact bonded_of_faces hpos hx hy
    | choice =>
      rw [hm] at hrecv
      obtain ⟨F, hx, hy⟩ := face_of_choiceB D hrecv bp
      rw [← hch y (by simp) hm] at hy
      exact bonded_of_faces hpos hx hy

/-- The choice slots of well-formed data carry the choice kind (`Data.WF.choice`). -/
theorem choice_kind_of_wf {D : Tile.Construction.Select.Select.Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Tile.Construction.Select.Select.Mode.choice → x.2.1 =
        D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

/-- The station shapes are bonded paths, by the route certificate of the BF data
(`BF.data_wf`, field `routes`). -/
theorem shape_path (i : Fin 4) (b bp : Bool) :
    PathOK ((installedData i false).slots b bp) = true := by
  rw [installed_slots i]
  exact pathOK_of_routeB _ b bp false _ _
    (choice_kind_of_wf Tile.Construction.Select.Select.BF.data_wf b bp)
    (Tile.Construction.Select.Select.BF.data_wf.routes b bp false)

theorem shape_dangling (i : Fin 4) (b bp : Bool) :
    dangling ((installedData i false).slots b bp) = expectedDangling b (shapeLen b - 1) := by
  rw [installed_slots i]
  cases b <;> cases bp <;> decide +kernel

/-- The last slot: `(31,1,0)`, class `37` with value `key` on `+y`, class `5` with value `t`
on `+z`. -/
theorem last_launch (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp)[shapeLen b - 1]?).map
        (fun x => (x.1, x.2.1.fyp, x.2.1.fzp)) =
      some (pos 31 1 0, some (37, [Sel.key]), some (5, [Sel.t])) := by
  rw [installed_slots i]
  cases b <;> cases bp <;> decide +kernel

end Tile.Construction.Select.BondGraph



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

/-- Extract a consecutive pair from the pre-existing symbolic path fact. -/
theorem path_pair : ∀ l : List Slot, PathOK l = true →
    ∀ (j : Nat) (x y : Slot), l[j]? = some x → l[j + 1]? = some y →
      ∃ e : Direction 3, bonded x y e = true := by
  intro l
  induction l with
  | nil => intro _ j x y hx _; cases hx
  | cons a rest ih =>
      intro hp j x y hx hy
      cases rest with
      | nil =>
          cases j with
          | zero => simp at hy
          | succ j => simp at hx
      | cons b rest =>
          change ((dirs.any fun e => bonded a b e) && PathOK (b :: rest)) = true at hp
          simp only [Bool.and_eq_true] at hp
          cases j with
          | zero =>
              have hax : a = x := Option.some.inj hx
              have hby : b = y := Option.some.inj hy
              subst a
              subst b
              obtain ⟨e, _, he⟩ := List.any_eq_true.mp hp.1
              exact ⟨e, he⟩
          | succ j =>
              exact ih hp.2 j x y
                (by simpa using hx) (by simpa using hy)

/-- The reverse source step returns to the preceding cell. -/
theorem bonded_receiver_position (x y : Slot) (e : Direction 3)
    (hb : bonded x y e = true) :
    nbr y.1 (routeDirection x.1 y.1).opposite = x.1 := by
  simp only [bonded, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hpos : y.1 = nbr x.1 e := hb.1.1
  rw [routeDirection_eq_of_nbr x.1 y.1 e hpos.symm, hpos]
  exact nbr_nbr_opposite x.1 e

/-- Four data constructors, without reducing any option list or source stock. -/
theorem tab_installed (k : Fin 4) :
    (tab k).base.data = installedData k false := by
  fin_cases k <;> rfl

/-- Every positive-index actual occurrence has its preceding shape bond. -/
theorem preceding_bond {k : Fin 4} (o : EvenOccurrence k) (hj : o.index ≠ 0) :
    ∃ e : Direction 3, bonded o.previous o.slot e = true := by
  have hp := shape_path k o.row.b o.row.bp
  rw [← tab_installed k] at hp
  have hnext : ((tab k).base.data.slots o.row.b o.row.bp)[o.index - 1 + 1]? =
      some o.slot := by
    have hi : o.index - 1 + 1 = o.index := by omega
    simpa only [hi] using o.slot_at
  exact path_pair _ hp (o.index - 1) o.previous o.slot (o.previous_at hj) hnext

/-- The designated input neighbour of every noninitial actual occurrence
is exactly its preceding source cell. -/
theorem sourcePred_neighbour {k : Fin 4} (o : EvenOccurrence k)
    (hj : o.index ≠ 0) : nbr o.slot.1 o.sourcePred = o.previous.1 := by
  obtain ⟨e, he⟩ := preceding_bond o hj
  simpa only [Occurrence.sourcePred, if_neg hj] using
    bonded_receiver_position o.previous o.slot e he

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

theorem mem_shapes (b bp : Bool) : (b, bp) ∈ shapes := by
  cases b <;> cases bp <;> decide

theorem extraAll_eq (i : Fin 4) : extraAll (Tile.Construction.Family.Select.evenData i) = true := by
  have h : extraAll (Tile.Construction.Family.Select.evenData i) =
      extraAll Tile.Construction.Select.Select.BF.data := by
    unfold extraAll
    rw [Tile.Construction.Family.Select.evenData_slots i,
        Tile.Construction.Family.Select.evenData_extras i]
  rw [h]
  decide +kernel

theorem launchAll_eq (i : Fin 4) : launchAll (Tile.Construction.Family.Select.evenData i) =
    true := by
  have h : launchAll (Tile.Construction.Family.Select.evenData i) =
      launchAll Tile.Construction.Select.Select.BF.data := by
    unfold launchAll
    rw [Tile.Construction.Family.Select.evenData_slots i,
        Tile.Construction.Family.Select.evenData_extras i]
  rw [h]
  decide +kernel

end Tile.Construction.Select.ShapeFacts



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

-- source: Tile.Construction.Select.ShapeIdx
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

open Tile.Construction.Select.ShapeFacts (shapes mem_shapes boundary after cls recvOK recvAll launchAll commitAll)

theorem mem_dirs (f : Direction 3) : f ∈ dirs := by
  obtain ⟨a, s⟩ := f
  fin_cases a <;> cases s <;> decide

theorem mem_zipIdx {l : List Slot} {j : ℕ} {y : Slot} (h : l[j]? = some y) : (y, j) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 h

/-- No extra receives a non-boundary glued face. -/
theorem recv_extra (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {f : Direction 3} {c : ℕ}
    {A : List Sel}
    (hy : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some y)
    (hf : y.2.1.face f = some (c, A)) (hnb : boundary bb j f = false)
    (t : PTile) (ht : t ∈ (Tile.Construction.Family.Select.evenData i).extras) :
    (t f.opposite).map (fun x => canon x.1) ≠ some (canon c) := by
  have h := Tile.Construction.Select.ShapeFacts.extraAll_eq i
  unfold Tile.Construction.Select.ShapeFacts.extraAll at h
  rw [List.all_eq_true] at h
  have h1 := h (bb, bp) (mem_shapes bb bp)
  rw [List.all_eq_true] at h1
  have h2 := h1 (y, j) (mem_zipIdx hy)
  rw [List.all_eq_true] at h2
  have h3 := h2 f (mem_dirs f)
  simp only [hf, hnb, Bool.false_or, List.all_eq_true] at h3
  simpa using h3 t ht

/-- Launch facts: class `5` on `+z` only at the last slot, on `-z` only at `LU`; no slot has
class `37` on `-y`; extras carry no class `5` on `±z`, and class `37` on `-y` only with one value
below `4`. -/
theorem launch_zm (i : Fin 4) {bb bp : Bool} {j : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some z)
        (hc : cls z.2.1 zm = some 5) :
    j = 0 ∧ z.1 = pos (-1) 1 1 := by
  have h := Tile.Construction.Select.ShapeFacts.launchAll_eq i
  unfold launchAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 (bb, bp) (mem_shapes bb bp) (z, j) (mem_zipIdx hz)
  simp only [hc, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h1
  exact h1.1.2

theorem no_ym37 (i : Fin 4) {bb bp : Bool} {j : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some z) : cls z.2.1 ym ≠
        some 37 := by
  have h := Tile.Construction.Select.ShapeFacts.launchAll_eq i
  unfold launchAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 (bb, bp) (mem_shapes bb bp) (z, j) (mem_zipIdx hz)
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at h1
  exact h1.2

theorem extra_launch (i : Fin 4) (t : PTile) (ht : t ∈
    (Tile.Construction.Family.Select.evenData i).extras) :
    (t zp).map (fun x => canon x.1) ≠ some 5 ∧ (t zm).map (fun x => canon x.1) ≠ some 5 ∧
      ∀ c A, t ym = some (c, A) → c = 37 → ∃ v, A = [v] ∧ v < 4 := by
  have h := Tile.Construction.Select.ShapeFacts.launchAll_eq i
  unfold launchAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.2 t ht
  obtain ⟨⟨a1, a2⟩, a3⟩ := h1
  refine ⟨by simpa using a1, by simpa using a2, ?_⟩
  intro c A hA hc
  rw [hA] at a3
  simp only [hc, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq] at a3
  obtain ⟨hl, hall⟩ := a3
  match A, hl with
  | [v], _ => exact ⟨v, rfl, hall v (by simp)⟩

end Tile.Construction.Select.ShapeIdx



end

-- source: Tile.Construction.Select.StaticProved
section

set_option autoImplicit false

namespace Tile.Construction.Select.StaticProved

open Tile.Construction.Select.Select (Data Row)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

theorem evenData_stockCheck (k : Fin 4) :
    Tile.Construction.Select.StoreSpelling.stockCheck (Tile.Construction.Family.Select.evenData k) =
        true :=
  match k with
  | 0 => Tile.Construction.Select.StoreSpelling.stockCheck_BF
  | 1 => Tile.Construction.Select.StoreSpelling.stockCheck_BF1e
  | 2 => Tile.Construction.Select.StoreSpelling.stockCheck_BF2e
  | 3 => Tile.Construction.Select.StoreSpelling.stockCheck_BF3e

section GateKinds

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Slot PTile)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp render_eq liftTile_comp)

open Tile.Construction.Native.SelectClassifier (renderSelect)

end GateKinds

section PathSep

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Slot Sel evalSel)

open Tile.Construction.Select.ShapeFacts (boundary)

end PathSep

end Tile.Construction.Select.StaticProved



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Select.SpellInjProved
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInjProved

/-- **H1 (`Facts.h1`).** -/
theorem h1 (k : Fin 4) : Tile.Construction.Select.Fibres.SpellInjCanon k := by
  intro l l' hl hl' h
  obtain ⟨hT, hv⟩ :=
    Tile.Construction.Select.StoreSpelling.stock_valid _
        (Tile.Construction.Select.StaticProved.evenData_stockCheck k) l hl
  obtain ⟨hT', hv'⟩ :=
    Tile.Construction.Select.StoreSpelling.stock_valid _
        (Tile.Construction.Select.StaticProved.evenData_stockCheck k) l' hl'
  exact Tile.Construction.Select.SpellInj.spellInjU k l l' hT hv hT' hv' h

end Tile.Construction.Select.SpellInjProved



end

-- source: Tile.Construction.Orientation.CertSelNativeProved
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.CertSelNativeProved

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling (spell nativeSpell? evenTemplates stationNames keyNames stationStateNames stationPositiveQOrder)

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Fibres (StockLabel)

open Tile.Construction.Select.CertNative (Checked X0 SelExhaustion exhaustion_of_certSel)

open Tile.Construction.Labels.SelExhaustion (CL tab oddD σk σk_opp pinnedCert_installed DigitBF)

open Tile.Construction.Labels.BFNamespaceCensus (BFNs ForeignBF bfTails Stem Pre)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.CertSel (CertSel)

section Checks

theorem mem_shapes4 (b bp : Bool) : (b, bp) ∈ shapes4 := by
  cases b <;> cases bp <;> decide

/-- `faceCheck` reads only the shapes. -/
theorem faceCheck_congr {D E : Data} (hs : D.slots = E.slots) : faceCheck D = faceCheck E := by
  unfold faceCheck
  rw [hs]

/-- `classCheck` reads only the shapes and the extras. -/
theorem classCheck_congr {D E : Data} (hs : D.slots = E.slots) (he : D.extras = E.extras) :
    classCheck D = classCheck E := by
  unfold classCheck
  rw [hs, he]

theorem faceCheck_BF : faceCheck BF.data = true := by decide +kernel

theorem faceCheck_BF1e : faceCheck BF1e.data = true :=
  (faceCheck_congr BF1e.slots_eq).trans faceCheck_BF

theorem faceCheck_BF2e : faceCheck BF2e.data = true :=
  (faceCheck_congr BF2e.slots_eq).trans faceCheck_BF

theorem faceCheck_BF3e : faceCheck BF3e.data = true :=
  (faceCheck_congr BF3e.slots_eq).trans faceCheck_BF

theorem classCheck_BF : classCheck BF.data = true := by decide +kernel

theorem classCheck_BF1e : classCheck BF1e.data = true :=
  (classCheck_congr BF1e.slots_eq BF1e.extras_eq).trans classCheck_BF

theorem classCheck_BF2e : classCheck BF2e.data = true :=
  (classCheck_congr BF2e.slots_eq BF2e.extras_eq).trans classCheck_BF

theorem classCheck_BF3e : classCheck BF3e.data = true :=
  (classCheck_congr BF3e.slots_eq BF3e.extras_eq).trans classCheck_BF

theorem readOneCheck_BF : readOneCheck BF.data = true := by decide +kernel

/-- Overwriting an entry by a one-option row keeps the predicate of `readOneCheck`. -/
theorem readOne_set (x : List (Bool × ℕ)) (hx : x.length = 1) :
    ∀ (n : ℕ) (l : List (List (Bool × ℕ))) (j : ℕ),
      allIdx (fun i l => decide (i % 2 = 0) || decide (l.length = 1)) n l = true →
      allIdx (fun i l => decide (i % 2 = 0) || decide (l.length = 1)) n (l.set j x) = true
  | _, [], _, h => by
      rw [List.set_nil]
      exact h
  | n, _ :: ys, 0, h => by
      rw [List.set_cons_zero]
      simp only [allIdx, Bool.and_eq_true] at h ⊢
      exact ⟨by simp [hx], h.2⟩
  | n, _ :: ys, j + 1, h => by
      rw [List.set_cons_succ]
      simp only [allIdx, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, readOne_set x hx (n + 1) ys j h.2⟩

/-- Overwrites by one-option rows keep the predicate of `readOneCheck`. -/
theorem readOne_setRows (rows : List (ℕ × List (Bool × ℕ)))
    (hr : rows.all (fun row => decide (row.2.length = 1)) = true) :
    ∀ t : List (List (Bool × ℕ)),
      allIdx (fun i l => decide (i % 2 = 0) || decide (l.length = 1)) 0 t = true →
      allIdx (fun i l => decide (i % 2 = 0) || decide (l.length = 1)) 0
        (BFSide.setRows t rows) = true := by
  induction rows with
  | nil => intro t h; exact h
  | cons row rows ih =>
      intro t h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
      exact ih hr.2 (t.set row.1 row.2) (readOne_set row.2 hr.1 0 t row.1 h)

theorem readOneCheck_BF1e : readOneCheck BF1e.data = true := by
  unfold readOneCheck
  rw [Tile.Construction.Select.ReachTable.optTable_BF1e]
  unfold BFSide.optTable
  exact readOne_setRows _ (by decide) _ (readOne_setRows _ (by decide) _ readOneCheck_BF)

theorem readOneCheck_BF2e : readOneCheck BF2e.data = true := by
  unfold readOneCheck
  rw [Tile.Construction.Select.ReachTable.optTable_BF2e]
  unfold BFSide.optTable
  exact readOne_setRows _ (by decide) _ (readOne_setRows _ (by decide) _ readOneCheck_BF)

theorem readOneCheck_BF3e : readOneCheck BF3e.data = true := by
  unfold readOneCheck
  rw [Tile.Construction.Select.ReachTable.optTable_BF3e]
  unfold BFSide.optTable
  exact readOne_setRows _ (by decide) _ (readOne_setRows _ (by decide) _ readOneCheck_BF)

theorem faceCheck_tab (k : Fin 4) : faceCheck (tab k).base.data = true :=
  match k with
  | 0 => faceCheck_BF
  | 1 => faceCheck_BF1e
  | 2 => faceCheck_BF2e
  | 3 => faceCheck_BF3e

theorem classCheck_tab (k : Fin 4) : classCheck (tab k).base.data = true :=
  match k with
  | 0 => classCheck_BF
  | 1 => classCheck_BF1e
  | 2 => classCheck_BF2e
  | 3 => classCheck_BF3e

theorem readOneCheck_tab (k : Fin 4) : readOneCheck (tab k).base.data = true :=
  match k with
  | 0 => readOneCheck_BF
  | 1 => readOneCheck_BF1e
  | 2 => readOneCheck_BF2e
  | 3 => readOneCheck_BF3e

theorem faceOK_of {D : Data} (hf : faceCheck D = true) (b bp : Bool) (x : Slot)
    (hx : x ∈ D.slots b bp) (e : Direction 3) : faceOK b x e = true := by
  unfold faceCheck at hf
  have h1 := List.all_eq_true.mp hf (b, bp) (mem_shapes4 b bp)
  have h2 := List.all_eq_true.mp h1 x hx
  exact List.all_eq_true.mp h2 e (mem_directions e)

theorem classOK_of {D : Data} (hc : classCheck D = true) (b bp : Bool) (x : Slot)
    (hx : x ∈ D.slots b bp) (e : Direction 3) : classOK b bp x.2.1 e = true := by
  simp only [classCheck, Bool.and_eq_true] at hc
  have h1 := List.all_eq_true.mp hc.1 (b, bp) (mem_shapes4 b bp)
  have h2 := List.all_eq_true.mp h1 x hx
  exact List.all_eq_true.mp h2 e (mem_directions e)

theorem extraOK_of {D : Data} (hc : classCheck D = true) (v : PTile) (hv : v ∈ D.extras)
    (e : Direction 3) : extraOK v e = true := by
  simp only [classCheck, Bool.and_eq_true] at hc
  have h1 := List.all_eq_true.mp hc.2 v hv
  exact List.all_eq_true.mp h1 e (mem_directions e)

theorem classOK_dup {b bp : Bool} {κ : Kind} {e : Direction 3} (h : classOK b bp κ e = true)
    {c : ℕ} {A : List Sel} (hf : κ.face e = some (c, A)) (hc : c ∈ dupList) :
    b = true ∧ bp = dupBp c ∧ A = [Sel.s] := by
  unfold classOK at h
  rw [hf] at h
  have h' : ((!(decide (c ∈ dupList)) || (b && decide (bp = dupBp c) && decide (A = [Sel.s]))) &&
      (decide (c ≠ 4) || decide (e ≠ zm))) = true := h
  rw [decide_eq_true hc] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.1.1.1, h'.1.1.2, h'.1.2⟩

theorem extraOK_spec {v : PTile} {d : Direction 3} (h : extraOK v d = true) {c : ℕ}
    {A : List ℕ} (hv : v d = some (c, A)) : c ∉ dupList := by
  unfold extraOK at h
  rw [hv] at h
  intro hc
  have h' : (!(decide (c ∈ dupList))) = true := h
  rw [decide_eq_true hc] at h'
  cases h'

theorem optTable_opts {D : Data} (hW : D.WF) (s : ℕ) (hs : s < D.n) (b : Bool) :
    D.optTable[2 * s + b.toNat]? = some (D.opts s b) := by
  have hi : 2 * s + b.toNat < D.optTable.length := by
    rw [hW.optLen]; cases b <;> simp [Bool.toNat] <;> omega
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Every state has one read-one option.** -/
theorem readOne {D : Data} (hW : D.WF) (h : readOneCheck D = true) (s : ℕ) (hs : s < D.n) :
    (D.opts s true).length = 1 := by
  have hidx := optTable_opts hW s hs true
  have h1 := allIdx_get _ 0 D.optTable (2 * s + Bool.toNat true) (D.opts s true) h hidx
  simp only [Nat.zero_add, Bool.toNat_true, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · omega
  · exact h1

/-- Two read-one rows of one state have the same written bit. -/
theorem row_bp_eq {D : Data} (hW : D.WF) (h1 : readOneCheck D = true) (r r' : Row)
    (hr : r ∈ D.rows) (hr' : r' ∈ D.rows) (hb : r.b = true) (hb' : r'.b = true)
    (hs : r'.s = r.s) : r.bp = r'.bp := by
  obtain ⟨hsn, hm⟩ := (D.mem_rows r).1 hr
  obtain ⟨-, hm'⟩ := (D.mem_rows r').1 hr'
  rw [hb] at hm
  rw [hb', hs] at hm'
  obtain ⟨o, ho⟩ := List.length_eq_one_iff.mp (readOne hW h1 r.s hsn)
  rw [ho, List.mem_singleton] at hm hm'
  exact (Prod.mk.inj (hm.trans hm'.symm)).1

end Checks

section Checked

set_option backward.isDefEq.respectTransparency false in
/-- **A checked face is a non-exempt slot face at a row of its shape**, carrying an internal
class, the fork head label or the fork launch label. -/
theorem checked_data (T : BFSelectTable) (hf : faceCheck T.base.data = true) (t : PTile)
    (e : Direction 3) (hc : Checked T t e) (l : Label) (hte : t e = some l) :
    ∃ (r : Row) (x : Slot) (c : ℕ) (A : List Sel), r ∈ T.base.data.rows ∧
      x ∈ T.base.data.slots r.b r.bp ∧ x.2.1.face e = some (c, A) ∧
      l = (c, A.map (evalSel T.base.data.keyOf r)) ∧ FaceKind c A e := by
  obtain ⟨s, σ, final, m, hm, rfl, hn⟩ := hc
  change m ∈ (T.base.data.slots σ.1 (T.base.data.pick s σ.1 σ.2).1).map
    (T.base.data.slotEntry (T.base.data.rowOf s σ.1 σ.2) (T.base.data.altOf s σ.1 σ.2)) at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have hr : T.base.data.rowOf s σ.1 σ.2 ∈ T.base.data.rows :=
    T.base.wf.rowOf_mem s s.isLt σ.1 σ.2
  change T.base.data.tile x.2.1 (T.base.data.rowOf s σ.1 σ.2) e = some l at hte
  rw [Data.tile_apply] at hte
  obtain ⟨⟨c, A⟩, hface, hl⟩ := Option.map_eq_some_iff.mp hte
  change Tile.ATAM.nbr x.1 e ∉
    ({Data.readGuard σ.1, Data.exitGuard final} : Finset (Position 3)) ∪ {pos (-1) 1 0} at hn
  have hnp : Tile.ATAM.nbr x.1 e ≠ pos (-1) 1 0 := fun h =>
    hn (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hng : Tile.ATAM.nbr x.1 e ≠ Data.readGuard σ.1 := fun h =>
    hn (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _))
  have hok := faceOK_of hf σ.1 (T.base.data.pick s σ.1 σ.2).1 x hx e
  unfold faceOK at hok
  rw [hface] at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨T.base.data.rowOf s σ.1 σ.2, x, c, A, hr, hx, hface, hl.symm, ?_⟩
  rcases hok with (((h1 | h2) | h3) | h4) | h5
  · exact absurd h1 hnp
  · exact absurd h2 hng
  · exact Or.inl h3
  · exact Or.inr (Or.inl ⟨h4.1.1, h4.1.2, h4.2⟩)
  · exact Or.inr (Or.inr ⟨h5.1.1, h5.1.2, h5.2⟩)

/-- `checked_data` for a checked label (`CL`). -/
theorem cl_data (T : BFSelectTable) (hf : faceCheck T.base.data = true) (l : Label)
    (hl : CL T l) :
    ∃ (r : Row) (x : Slot) (e : Direction 3) (c : ℕ) (A : List Sel), r ∈ T.base.data.rows ∧
      x ∈ T.base.data.slots r.b r.bp ∧ x.2.1.face e = some (c, A) ∧
      l = (c, A.map (evalSel T.base.data.keyOf r)) ∧ FaceKind c A e := by
  obtain ⟨t, e, hc, hte⟩ := hl
  obtain ⟨r, x, c, A, hr, hx, hface, hl, hk⟩ := checked_data T hf t e hc l hte
  exact ⟨r, x, e, c, A, hr, hx, hface, hl, hk⟩

/-- A checked label is a stock label. -/
theorem cl_stock (k : Fin 4) (l : Label) (hl : CL (tab k) l) : StockLabel k l := by
  obtain ⟨r, x, e, c, A, hr, hx, hface, rfl, -⟩ := cl_data (tab k) (faceCheck_tab k) l hl
  refine ⟨(tab k).base.data.tile x.2.1 r, ?_, e, ?_⟩
  · rw [← tab_data k]
    exact (tab k).base.data.tile_mem_stock r hr x hx
  · rw [Data.tile_apply, hface]
    rfl

end Checked

section H023

/-- **`H0`**: every checked label spells into the side-`k` namespace. -/
theorem H0 (k : Fin 4) : ∀ l, CL (tab k) l → DigitBF k (spell k (false, l)) :=
  fun l hl => Tile.Construction.Select.StaticProved.h0 k l (cl_stock k l hl)

end H023

section H1

/-- Two classes with one canonical class are equal or one of the three duplicate pairs. -/
theorem canon_cross {c c' : ℕ} (h : Tile.Construction.Select.Fibres.canon c' = Tile.Construction.Select.Fibres.canon c)
    (hne : c' ≠ c) :
    (c = 226 ∧ c' = 277) ∨ (c = 277 ∧ c' = 226) ∨ (c = 233 ∧ c' = 284) ∨
      (c = 284 ∧ c' = 233) ∨ (c = 234 ∧ c' = 285) ∨ (c = 285 ∧ c' = 234) := by
  unfold Tile.Construction.Select.Fibres.canon at h
  split_ifs at h <;> omega

/-- **No cross-duplicate bond**: two station faces carrying a duplicate pair with the same
values would need one state with both read-one options. -/
theorem dup_contra {D : Data} (hW : D.WF) (hcl : classCheck D = true) (h1 : readOneCheck D = true)
    {r r' : Row} {x x' : Slot} {e d : Direction 3} {c c' : ℕ} {A A' : List Sel}
    (hr : r ∈ D.rows) (hx : x ∈ D.slots r.b r.bp) (hface : x.2.1.face e = some (c, A))
    (hr' : r' ∈ D.rows) (hx' : x' ∈ D.slots r'.b r'.bp) (hface' : x'.2.1.face d = some (c', A'))
    (hval : A'.map (evalSel D.keyOf r') = A.map (evalSel D.keyOf r))
    (hdc : c ∈ dupList) (hdc' : c' ∈ dupList) (hbp : dupBp c ≠ dupBp c') : False := by
  obtain ⟨hb, hbp1, hA⟩ := classOK_dup (classOK_of hcl r.b r.bp x hx e) hface hdc
  obtain ⟨hb', hbp1', hA'⟩ := classOK_dup (classOK_of hcl r'.b r'.bp x' hx' d) hface' hdc'
  subst hA hA'
  have hs : r'.s = r.s := by simpa [evalSel] using hval
  have hbb := row_bp_eq hW h1 r r' hr hr' hb hb' hs
  exact hbp (by rw [← hbp1, ← hbp1', hbb])

/-- **`H1`**: a stock label spelling like a checked label is that label. -/
theorem H1 (k : Fin 4) : ∀ l, CL (tab k) l → ∀ s ∈ (tab k).base.data.stock, ∀ d l',
    s d = some l' → spell k (false, l') = spell k (false, l) → l' = l := by
  intro l hl s hs d l' hsd hsp
  have hsl : StockLabel k l := cl_stock k l hl
  have hsl' : StockLabel k l' := ⟨s, by rw [← tab_data k]; exact hs, d, hsd⟩
  obtain ⟨hcan, hval⟩ := Tile.Construction.Select.SpellInjProved.h1 k l l' hsl hsl' hsp
  by_cases hc1 : l'.1 = l.1
  · exact Prod.ext hc1 hval
  exfalso
  have hd3 : l.1 ∈ dupList ∧ l'.1 ∈ dupList ∧ dupBp l.1 ≠ dupBp l'.1 := by
    rcases canon_cross hcan hc1 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (rw [h1, h2]; decide)
  obtain ⟨r, x, e, c, A, hr, hx, hface, hleq, -⟩ := cl_data (tab k) (faceCheck_tab k) l hl
  have hcl : l.1 = c := by subst hleq; rfl
  have hlA : l.2 = A.map (evalSel (tab k).base.data.keyOf r) := by subst hleq; rfl
  rcases ((tab k).base.data.mem_stock s).1 hs with ⟨r', hr', x', hx', rfl⟩ | hex
  · rw [Data.tile_apply] at hsd
    obtain ⟨⟨c', A'⟩, hface', hl'⟩ := Option.map_eq_some_iff.mp hsd
    have hc' : l'.1 = c' := by subst hl'; rfl
    have hA' : l'.2 = A'.map (evalSel (tab k).base.data.keyOf r') := by subst hl'; rfl
    rw [hcl, hc'] at hd3
    rw [hA', hlA] at hval
    exact dup_contra (tab k).base.wf (classCheck_tab k) (readOneCheck_tab k) hr hx hface hr' hx'
      hface' hval hd3.1 hd3.2.1 hd3.2.2
  · obtain ⟨c', A'⟩ := l'
    exact extraOK_spec (extraOK_of (classCheck_tab k) s hex d) hsd hd3.2.1

end H1

section Strings

end Strings

section Fan

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Fan.Core (gateTile westTile)

end Fan

section H4

end H4

section Assembly

/-- **The pinned SELECT certificate at installed index `k`**, on every temperature-one system
over the installed stock (`Tile.Construction.Platform.TileNumbering.installedInventory`). -/
theorem certSel_installed (k : Fin 4) (U : System 3 String) (hτ : U.temperature = 1)
    (hU : U.tileSet = Tile.Construction.Platform.TileNumbering.installedInventory.stock) (hpos : ∀ g, 0 < U.glue.strength g) :
    CertSel (tab k) (Tile.Construction.Labels.SelExhaustion.srcSys (tab k)) (renderSelect k false) (σk k) U
      (X0 (tab k)) :=
  pinnedCert_installed k U hτ hU hpos Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced FBc
    (fun f hf i _e _ℓ h _ => ⟨f, hf, i, h⟩) (H0 k) (H1 k) (H2 k) (H3 k) (H4 k)

variable {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}

end Assembly

end Tile.Construction.Orientation.CertSelNativeProved



end

-- source: Tile.Construction.Orientation.SelectSourceContact
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectSourceContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Orientation.SelectOccurrence Tile.Construction.Orientation.SelectInput

open Tile.Construction.Select.ShapeFacts (boundary cls)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- Unit neighbour directions at one source cell are injective. -/
theorem neighbour_direction_injective (p : Position 3) (d e : Direction 3)
    (h : nbr p d = nbr p e) : d = e := by
  apply Direction.step_injective
  funext axis
  have he := congrFun h axis
  simp only [nbr, Position.translate_apply] at he
  omega

/-- A rendered symbolic face retains its canonical source class. -/
theorem class_of_tile_face (D : Data) (kind : Kind) (r : Row)
    (e : Direction 3) (l : Label) (h : D.tile kind r e = some l) :
    cls kind e = some (Tile.Construction.Select.Fibres.canon l.1) := by
  change (kind.face e).map _ = some l at h
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
  rw [cls, hg]
  exact congrArg (fun L : Label => some (Tile.Construction.Select.Fibres.canon L.1)) he

/-- Reindex the actual source lookup at the existing shape theorem's data. -/
theorem even_slot_at {k : Fin 4} (o : EvenOccurrence k) :
    ((Tile.Construction.Family.Select.evenData k).slots o.row.b o.row.bp)[o.index]? =
        some o.slot := by
  rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k]
  exact o.slot_at

/-- Exact actual label on the last source slot's head exit. -/
theorem last_yp {k : Fin 4} (o : EvenOccurrence k)
    (hj : o.index = Tile.Construction.Select.BondGraph.shapeLen o.row.b - 1) :
    o.sourceTile yp = some (37, [(tab k).base.data.keyOf o.row.t]) := by
  have hh := Tile.Construction.Select.BondGraph.last_launch k o.row.b o.row.bp
  rw [← Tile.Construction.Orientation.SelectInput.tab_installed k, ← hj, o.slot_at] at hh
  have hp : o.slot.2.1.fyp = some (37, [Sel.key]) :=
    congrArg (fun p => p.2.1) (Option.some.inj hh)
  change o.slot.2.1.fyp.map (fun f =>
    (f.1, f.2.map (evalSel (tab k).base.data.keyOf o.row))) = _
  rw [hp] <;> rfl

/-- Exact actual label on the last source slot's next-LU exit. -/
theorem last_zp {k : Fin 4} (o : EvenOccurrence k)
    (hj : o.index = Tile.Construction.Select.BondGraph.shapeLen o.row.b - 1) :
    o.sourceTile zp = some (5, [o.row.t]) := by
  have hh := Tile.Construction.Select.BondGraph.last_launch k o.row.b o.row.bp
  rw [← Tile.Construction.Orientation.SelectInput.tab_installed k, ← hj, o.slot_at] at hh
  have hp : o.slot.2.1.fzp = some (5, [Sel.t]) :=
    congrArg (fun p => p.2.2) (Option.some.inj hh)
  change o.slot.2.1.fzp.map (fun f =>
    (f.1, f.2.map (evalSel (tab k).base.data.keyOf o.row))) = _
  rw [hp] <;> rfl

/-- Forward and backward cross-shape source aliases are oriented by their
actual indexed predecessor, not by a uniqueness assumption on rows/tiles. -/
theorem internal_receiver_pred {k : Fin 4} (o z : EvenOccurrence k)
    (e : Direction 3) (c : ℕ) (A : List Sel)
    (hf : o.slot.2.1.face e = some (c, A))
    (hnb : boundary o.row.b o.index e = false)
    (hz : cls z.slot.2.1 e.opposite = some (Tile.Construction.Select.Fibres.canon c))
    (hne : e ≠ o.sourcePred) : e.opposite = z.sourcePred := by
  obtain ⟨hpos, _, _, horder⟩ := Tile.Construction.Select.ShapeIdx.recv k
    (even_slot_at o) hf hnb (even_slot_at z) hz
  rcases horder with ⟨hj, hp, _⟩ | ⟨hj, hp⟩
  · have hj0 : z.index ≠ 0 := by omega
    have hprev : z.previous.1 = o.slot.1 := by
      rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k, z.previous_at hj0] at hp
      exact Option.some.inj hp
    have hd : routeDirection z.previous.1 z.slot.1 = e := by
      rw [hprev, hpos]
      exact routeDirection_nbr o.slot.1 e
    simp only [Occurrence.sourcePred, if_neg hj0, hd]
  · have hj0 : o.index ≠ 0 := by omega
    have hprev : o.previous.1 = z.slot.1 := by
      rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k, o.previous_at hj0] at hp
      exact Option.some.inj hp
    have he : o.sourcePred = e := neighbour_direction_injective o.slot.1 _ _
      ((sourcePred_neighbour o hj0).trans (hprev.trans hpos))
    exact False.elim (hne he.symm)

/-- Complete source receiver orientation for a non-predecessor face.
The extra branch is exactly a genuine source extra with native ym input;
it does not supply or assume that extra's own outgoing closure. -/
theorem source_receiver_orientation {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hsource : o.sourceTile e = some l)
    (hne : e ≠ o.sourcePred) (v : PTile) (hv : v ∈ (tab k).base.data.stock)
    (hreceiver : v e.opposite = some l) :
    (∃ z : EvenOccurrence k, v = z.sourceTile ∧ e.opposite = z.sourcePred) ∨
      (v ∈ (tab k).base.data.extras ∧ e.opposite = ym ∧ v ym ≠ none) := by
  change (o.slot.2.1.face e).map _ = some l at hsource
  obtain ⟨⟨c, A⟩, hf, hlabel⟩ := Option.map_eq_some_iff.mp hsource
  have hlclass : l.1 = c := congrArg Prod.fst hlabel.symm
  have hsource' : o.sourceTile e = some l := by
    change (o.slot.2.1.face e).map _ = some l
    rw [hf]
    exact congrArg some hlabel
  cases hnb : boundary o.row.b o.index e with
  | false =>
      rcases (stock_coverage (tab k).base.data v).mp hv with ⟨z, rfl⟩ | hext
      · have hz := class_of_tile_face (tab k).base.data z.slot.2.1 z.row
          e.opposite l hreceiver
        rw [hlclass] at hz
        exact Or.inl ⟨z, rfl, internal_receiver_pred o z e c A hf hnb hz hne⟩
      · have hext' : v ∈ (Tile.Construction.Family.Select.evenData k).extras := by
          rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k]
          exact hext
        have hn := Tile.Construction.Select.ShapeIdx.recv_extra k (even_slot_at o) hf hnb v hext'
        apply False.elim
        apply hn
        rw [hreceiver]
        exact congrArg some (congrArg Tile.Construction.Select.Fibres.canon hlclass)
  | true =>
      simp only [boundary, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hnb
      rcases hnb with ⟨hj, he⟩ | ⟨hj, he | he⟩
      · exact False.elim (hne (he.trans (o.sourcePred_zero hj).symm))
      · subst e
        have hl : l = (37, [(tab k).base.data.keyOf o.row.t]) :=
          Option.some.inj (hsource'.symm.trans (last_yp o hj))
        have hopp : (yp : Direction 3).opposite = ym := rfl
        rw [hopp, hl] at hreceiver
        rcases (stock_coverage (tab k).base.data v).mp hv with ⟨z, rfl⟩ | hext
        · have hz := class_of_tile_face (tab k).base.data z.slot.2.1 z.row
            ym (37, [(tab k).base.data.keyOf o.row.t]) hreceiver
          have hz' : cls z.slot.2.1 ym = some 37 := hz
          exact False.elim (Tile.Construction.Select.ShapeIdx.no_ym37 k (even_slot_at z) hz')
        · refine Or.inr ⟨hext, hopp, ?_⟩
          rw [hreceiver]
          exact Option.some_ne_none _
      · subst e
        have hl : l = (5, [o.row.t]) :=
          Option.some.inj (hsource'.symm.trans (last_zp o hj))
        have hopp : (zp : Direction 3).opposite = zm := rfl
        rw [hopp, hl] at hreceiver
        rcases (stock_coverage (tab k).base.data v).mp hv with ⟨z, rfl⟩ | hext
        · have hz := class_of_tile_face (tab k).base.data z.slot.2.1 z.row
            zm (5, [o.row.t]) hreceiver
          have hz' : cls z.slot.2.1 zm = some 5 := hz
          have hj0 := (Tile.Construction.Select.ShapeIdx.launch_zm k (even_slot_at z) hz').1
          exact Or.inl ⟨z, rfl, hopp.trans (z.sourcePred_zero hj0).symm⟩
        · have hext' : v ∈ (Tile.Construction.Family.Select.evenData k).extras := by
            rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k]
            exact hext
          have hn := (Tile.Construction.Select.ShapeIdx.extra_launch k v hext').2.1
          apply False.elim
          apply hn
          rw [hreceiver] <;> rfl

end Tile.Construction.Orientation.SelectSourceContact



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

theorem cbp_not_E (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) : tile ∉ E := by
  intro hE
  obtain ⟨e, mode, parity, phase, bit, first, final, index, frame, hface⟩ :=
    Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx tile hE
  exact cbp_query_ne k tile ht e
    (.excursion mode parity phase bit first final index) frame hface

end Tile.Construction.Orientation.SelectHeader



end

-- source: Tile.Construction.Orientation.SelectChecked
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectChecked

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

section Route

variable {d : ℕ} {L : Type*} [DecidableEq L]

/-- Every later route entry is fresh for the original occupied set. -/
theorem route_tail_fresh {S : System d L} {I : PortIndex d L}
    (current : Entry d L) (rest : List (Entry d L))
    (occupied : Finset (Position d))
    (hroute : RouteOKC S I occupied (current :: rest))
    (m : Entry d L) (hm : m ∈ rest) : m.1.1 ∉ occupied := by
  induction rest generalizing current occupied with
  | nil => simp only [List.not_mem_nil] at hm
  | cons next tail ih =>
      obtain ⟨⟨out, hstep⟩, htail⟩ := hroute
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hstep.fresh
      · have hf := ih next (insert current.1.1 occupied) htail hm
        intro hmem
        exact hf (Finset.mem_insert_of_mem hmem)

/-- A nonempty certified route is fresh when its first entry is fresh.
The list is abstract here, so no installed driver projection is unfolded. -/
theorem route_template_fresh {S : System d L} {I : PortIndex d L}
    (template : List (Entry d L)) (first exit : Entry d L)
    (occupied : Finset (Position d))
    (hhead : template.head? = some first)
    (hfirst : first.1.1 ∉ occupied)
    (hroute : RouteOKC S I occupied (template ++ [exit]))
    (m : Entry d L) (hm : m ∈ template) : m.1.1 ∉ occupied := by
  cases template with
  | nil => cases hhead
  | cons current rest =>
      have he : current = first := Option.some.inj hhead
      rcases List.mem_cons.mp hm with rfl | hm
      · simpa only [he] using hfirst
      · exact route_tail_fresh current (rest ++ [exit]) occupied hroute m
          (List.mem_append.mpr (Or.inl hm))

end Route

/-- Template membership without enumerating the installed row table. -/
theorem slotEntry_mem (T : BFSelectTable) (s : Fin T.base.data.n)
    (b a : Bool) (x : Slot)
    (hx : x ∈ T.base.data.slots b (T.base.data.pick s b a).1) :
    T.base.data.slotEntry (T.base.data.rowOf s b a)
      (T.base.data.altOf s b a) x ∈ T.base.data.driver.template s (b, a) := by
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

/-- All actual template cells avoid carried/parent cells, with final=false.
Only the first coordinate and generic certified-route freshness are used. -/
theorem template_fresh (T : BFSelectTable) (s : Fin T.base.data.n)
    (b a : Bool) (m : Entry 3 Label)
    (hm : m ∈ T.base.data.driver.template s (b, a)) :
    m.1.1 ∉ T.base.data.driver.carried s (b, a) false ∪
      T.base.data.driver.parent s (b, a) false := by
  have hr := (srcSys_obligations T).route s (b, a) false (by intro h; cases h)
  have hh := (srcSys_obligations T).head_first s (b, a)
  apply route_template_fresh (T.base.data.driver.template s (b, a))
    (T.base.data.driver.first s (b, a), none)
    (T.base.data.driver.exit s (b, a) false, none) _ hh ?_ hr m hm
  change pos (-1) 1 1 ∉
    ({Data.readGuard b, Data.exitGuard false} ∪ {pos (-1) 1 0} :
      Finset (Position 3))
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  intro h
  rcases h with (h | h) | h
  · have he := congrFun h 0
    cases b <;> norm_num [Data.readGuard, pos] at he
  · have he := congrFun h 0
    norm_num [Data.exitGuard, pos] at he
  · have he := congrFun h 2
    norm_num [pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at he

/-- A face looking at another actual template cell is in the exact
installed certificate domain; no path-order or closure hypothesis occurs. -/
theorem checked_of_template_neighbour (T : BFSelectTable)
    (s : Fin T.base.data.n) (b a : Bool) (x : Slot)
    (hx : x ∈ T.base.data.slots b (T.base.data.pick s b a).1)
    (e : Direction 3)
    (hneighbour : ∃ m ∈ T.base.data.driver.template s (b, a), nbr x.1 e = m.1.1) :
    Checked T (T.base.data.tile x.2.1 (T.base.data.rowOf s b a)) e := by
  obtain ⟨m, hm, hpos⟩ := hneighbour
  refine ⟨s, (b, a), false,
    T.base.data.slotEntry (T.base.data.rowOf s b a)
      (T.base.data.altOf s b a) x, slotEntry_mem T s b a x hx, rfl, ?_⟩
  change nbr x.1 e ∉ _
  rw [hpos]
  exact template_fresh T s b a m hm

/-- No slot has this position: an Option lookup cannot report that position. -/
theorem lookup_any_false (l : List Slot) (q : Position 3)
    (hnone : ¬ ∃ y ∈ l, y.1 = q) (j : ℕ) :
    (l[j]?.any fun y => decide (y.1 = q)) = false := by
  cases hget : l[j]? with
  | none => rfl
  | some y =>
      obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hy : y ∈ l := he ▸ List.getElem_mem hj
      have hne : y.1 ≠ q := fun he => hnone ⟨y, hy, he⟩
      change decide (y.1 = q) = false
      exact decide_eq_false_iff_not.mpr hne

theorem slots_any_false (l : List Slot) (q : Position 3)
    (hnone : ¬ ∃ y ∈ l, y.1 = q) :
    (l.any fun y => decide (y.1 = q)) = false := by
  revert hnone
  induction l with
  | nil => intro _; rfl
  | cons y rest ih =>
      intro hnone
      have hy : y.1 ≠ q := fun he => hnone ⟨y, List.mem_cons_self, he⟩
      have hr : ¬ ∃ z ∈ rest, z.1 = q := by
        rintro ⟨z, hz, he⟩
        exact hnone ⟨z, List.mem_cons_of_mem _ hz, he⟩
      simp only [List.any_cons, show decide (y.1 = q) = false from
        decide_eq_false_iff_not.mpr hy, Bool.false_or]
      exact ih hr

/-- Decode the existing dangling-face equality, without generating or
checking a new table. The first branch is an actual source-slot witness. -/
theorem slot_support (k : Fin 4) (b bp : Bool) (j : ℕ) (x : Slot)
    (hx : ((installedData k false).slots b bp)[j]? = some x)
    (e : Direction 3) (c : ℕ) (A : List Sel) (hf : x.2.1.face e = some (c, A)) :
    (∃ y ∈ (installedData k false).slots b bp, y.1 = nbr x.1 e) ∨
      (j = 0 ∧ e = zm) ∨
      (j = 4 ∧ e = if b then ym else yp) ∨
      (j = Tile.Construction.Select.BondGraph.shapeLen b - 1 ∧ e = yp) ∨
      (j = Tile.Construction.Select.BondGraph.shapeLen b - 1 ∧ e = zp) := by
  classical
  let l := (installedData k false).slots b bp
  let q := nbr x.1 e
  by_cases hn : ∃ y ∈ l, y.1 = q
  · exact Or.inl hn
  · right
    have hnext := lookup_any_false l q hn (j + 1)
    have hprev := lookup_any_false l q hn (j - 1)
    have hall := slots_any_false l q hn
    dsimp only [q] at hnext hprev hall
    have hnear : ((l[j + 1]?.any fun y => decide (y.1 = nbr x.1 e)) ||
        (if j = 0 then false else
          l[j - 1]?.any fun y => decide (y.1 = nbr x.1 e))) = false := by
      simp only [hnext, hprev, ite_self, Bool.false_or]
    have hj : j < l.length := (List.getElem?_eq_some_iff.mp hx).1
    have hmem : (j, e, c, false) ∈ Tile.Construction.Select.BondGraph.dangling l := by
      simp only [Tile.Construction.Select.BondGraph.dangling, List.mem_flatMap]
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [hx]
      simp only [List.mem_filterMap]
      refine ⟨e, Tile.Construction.Select.ShapeIdx.mem_dirs e, ?_⟩
      simp only [hf]
      change (if ((l[j + 1]?.any fun y => decide (y.1 = nbr x.1 e)) ||
          (if j = 0 then false else
            l[j - 1]?.any fun y => decide (y.1 = nbr x.1 e))) then none
        else some (j, e, c, l.any fun y => decide (y.1 = nbr x.1 e))) =
        some (j, e, c, false)
      simp only [hnear, hall, Bool.false_eq_true, if_false]
    rw [Tile.Construction.Select.BondGraph.shape_dangling k b bp] at hmem
    simp only [Tile.Construction.Select.BondGraph.expectedDangling, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with h | h | h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1⟩))

/-- Identify the exact installed even data once, before dependent lookup use. -/
theorem tab_installed (k : Fin 4) :
    (tab k).base.data = installedData k false :=
  Tile.Construction.Orientation.CertSelNativeProved.tab_data k

/-- Projection of the literal prefix, not a new scan of any source stock. -/
theorem read_fork_at (k : Fin 4) (b bp : Bool) :
    ((tab k).base.data.slots b bp)[4]? =
      some (pos 2 1 0, readForkKind, Mode.plain) := by
  fin_cases k <;> cases b <;> cases bp <;> rfl

/-- The fork's complete tile is unchanged when read bit/option changes. -/
theorem read_fork_same_source (D : Data) (s : ℕ) (b a b' a' : Bool) :
    D.tile readForkKind (D.rowOf s b a) =
      D.tile readForkKind (D.rowOf s b' a') := by
  funext e
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- The blocked read output has a genuine opposite-read occurrence of the
same physical source tile; neither the row table nor its option is inspected. -/
theorem read_fork_checked (k : Fin 4) (s : Fin (tab k).base.data.n)
    (b a : Bool) :
    Checked (tab k) ((tab k).base.data.tile readForkKind
      ((tab k).base.data.rowOf s b a)) (if b then ym else yp) := by
  let x : Slot := (pos 2 1 0, readForkKind, Mode.plain)
  have hlookup := read_fork_at k (!b)
    ((tab k).base.data.pick s (!b) false).1
  have hx : x ∈ (tab k).base.data.slots (!b)
      ((tab k).base.data.pick s (!b) false).1 := by
    simpa only [x] using List.mem_of_getElem? hlookup
  refine ⟨s, (!b, false), false,
    (tab k).base.data.slotEntry ((tab k).base.data.rowOf s (!b) false)
      ((tab k).base.data.altOf s (!b) false) x,
    slotEntry_mem (tab k) s (!b) false x hx, ?_, ?_⟩
  · exact read_fork_same_source _ _ (!b) false b a
  · change nbr (pos 2 1 0) (if b then ym else yp) ∉
      ({Data.readGuard (!b), Data.exitGuard false} ∪ {pos (-1) 1 0} :
        Finset (Position 3))
    have hneighbour : nbr (pos 2 1 0) (if b then ym else yp) =
        Data.readGuard b := by
      cases b <;> funext axis <;> fin_cases axis <;> rfl
    rw [hneighbour]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    intro h
    rcases h with (h | h) | h
    · have he := congrFun h 1
      cases b <;> norm_num [Data.readGuard, pos] at he
    · have he := congrFun h 0
      cases b <;> norm_num [Data.readGuard, Data.exitGuard, pos] at he
    · have he := congrFun h 0
      cases b <;> norm_num [Data.readGuard, pos] at he

/-- Either terminal face can use the other guard; Checked does not require
that the final=true driver execution is live. -/
theorem last_face_checked (k : Fin 4) (s : Fin (tab k).base.data.n)
    (b a : Bool) (x : Slot)
    (hx : x ∈ (tab k).base.data.slots b ((tab k).base.data.pick s b a).1)
    (hp : x.1 = pos 31 1 0) (e : Direction 3) (he : e = yp ∨ e = zp) :
    Checked (tab k) ((tab k).base.data.tile x.2.1
      ((tab k).base.data.rowOf s b a)) e := by
  rcases he with rfl | rfl
  · refine ⟨s, (b, a), true,
      (tab k).base.data.slotEntry ((tab k).base.data.rowOf s b a)
        ((tab k).base.data.altOf s b a) x,
      slotEntry_mem (tab k) s b a x hx, rfl, ?_⟩
    change nbr x.1 yp ∉
      ({Data.readGuard b, Data.exitGuard true} ∪ {pos (-1) 1 0} :
        Finset (Position 3))
    have hneighbour : nbr (pos 31 1 0) yp = pos 31 2 0 := by
      funext axis
      fin_cases axis <;> rfl
    rw [hp, hneighbour]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    intro h
    rcases h with (h | h) | h
    · have hc := congrFun h 0
      cases b <;> norm_num [Data.readGuard, pos] at hc
    · have hc := congrFun h 1
      norm_num [Data.exitGuard, pos] at hc
    · have hc := congrFun h 0
      norm_num [pos] at hc
  · refine ⟨s, (b, a), false,
      (tab k).base.data.slotEntry ((tab k).base.data.rowOf s b a)
        ((tab k).base.data.altOf s b a) x,
      slotEntry_mem (tab k) s b a x hx, rfl, ?_⟩
    change nbr x.1 zp ∉
      ({Data.readGuard b, Data.exitGuard false} ∪ {pos (-1) 1 0} :
        Finset (Position 3))
    have hneighbour : nbr (pos 31 1 0) zp = pos 31 1 1 := by
      funext axis
      fin_cases axis <;> rfl
    rw [hp, hneighbour]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    intro h
    rcases h with (h | h) | h
    · have hc := congrFun h 0
      cases b <;> norm_num [Data.readGuard, pos] at hc
    · have hc := congrFun h 1
      norm_num [Data.exitGuard, pos] at hc
    · have hc := congrFun h 0
      norm_num [pos] at hc

/-- Every actual even station slot's nonblank face other than the initial
LU input belongs to certSel_installed's exact domain. Quantifies all states,
read bits and actual choices; no reachable/live/unique-row restriction. -/
theorem slot_checked (k : Fin 4) (s : Fin (tab k).base.data.n)
    (b a : Bool) (j : ℕ) (x : Slot)
    (hx : ((tab k).base.data.slots b ((tab k).base.data.pick s b a).1)[j]? = some x)
    (e : Direction 3)
    (hf : (tab k).base.data.tile x.2.1 ((tab k).base.data.rowOf s b a) e ≠ none)
    (hentry : ¬ (j = 0 ∧ e = zm)) :
    Checked (tab k) ((tab k).base.data.tile x.2.1
      ((tab k).base.data.rowOf s b a)) e := by
  have hxmem : x ∈ (tab k).base.data.slots b ((tab k).base.data.pick s b a).1 := by
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hx
    exact he ▸ List.getElem_mem hj
  have hs : x.2.1.face e ≠ none := by
    intro hn
    apply hf
    change (x.2.1.face e).map _ = none
    rw [hn] <;> rfl
  obtain ⟨⟨c, A⟩, hface⟩ := Option.ne_none_iff_exists'.mp hs
  have hx' : ((installedData k false).slots b
      ((tab k).base.data.pick s b a).1)[j]? = some x := by
    rw [← tab_installed k]
    exact hx
  rcases slot_support k b ((tab k).base.data.pick s b a).1 j x hx' e c A hface with
    hn | hfirst | hfork | hlast | hlast
  · obtain ⟨y, hy, hpos⟩ := hn
    rw [← tab_installed k] at hy
    apply checked_of_template_neighbour (tab k) s b a x hxmem e
    exact ⟨_, slotEntry_mem (tab k) s b a y hy, hpos.symm⟩
  · exact False.elim (hentry hfirst)
  · obtain ⟨rfl, rfl⟩ := hfork
    have he := read_fork_at k b ((tab k).base.data.pick s b a).1
    rw [hx] at he
    have hxeq := Option.some.inj he
    rw [hxeq]
    exact read_fork_checked k s b a
  all_goals
    obtain ⟨rfl, hdir⟩ := hlast
    have hl := Tile.Construction.Select.BondGraph.last_launch k b ((tab k).base.data.pick s b a).1
    rw [hx'] at hl
    have hp : x.1 = pos 31 1 0 := congrArg Prod.fst (Option.some.inj hl)
    apply last_face_checked k s b a x hxmem hp e
    first | exact Or.inl hdir | exact Or.inr hdir

end Tile.Construction.Orientation.SelectChecked



end

-- source: Tile.Construction.Orientation.SelectFibre
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectFibre

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.SelectHeader Tile.Construction.Orientation.SelectChecked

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

/-- Source-to-installed fibre transport on the precise Checked domain.
This helper's domain is discharged by the unconditional slot theorem below. -/
theorem checked_U5_fibre (k : Fin 4) (t : PTile) (e : Direction 3) (l : Label)
    (hface : t e = some l) (hchecked : Checked (tab k) t e) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre (σk k e).opposite
      (some (Tile.Construction.Select.Fibres.rlab k l)) =
      (incomingTiles (srcSys (tab k)) t e).image (renderSelect k false) := by
  have hc := Tile.Construction.Orientation.CertSelNativeProved.certSel_installed k reference rfl rfl
    (fun _ => Nat.one_pos)
  have hrecv := (exhaustion_of_certSel _ _ _ _ _ hc) t e hchecked
  have hphysical : renderSelect k false t (σk k e) =
      some (Tile.Construction.Select.Fibres.rlab k l) := by
    rw [render_face, hface] <;> rfl
  have hf := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.incomingTiles_eq_fibre
    reference rfl (fun _ => Nat.one_pos) (renderSelect k false t) (σk k e)
    (Tile.Construction.Select.Fibres.rlab k l) hphysical
  exact hf.symm.trans hrecv

/-- Set-valued transfer retains every actual source receiver, including
physical aliases and declared alternatives, without classifying its role. -/
theorem checked_star_fibre (k : Fin 4) (t : PTile)
    (ht : t ∈ (tab k).base.data.stock) (e : Direction 3) (l : Label)
    (hface : t e = some l) (hchecked : Checked (tab k) t e) :
    starInventory.fibre (σk k e).opposite (some (Tile.Construction.Select.Fibres.rlab k l)) =
      (incomingTiles (srcSys (tab k)) t e).image (renderSelect k false) := by
  have hown := render_mem k (tab k).base.data (oddD k) (cbp_tab k) t ht
  have hphysical : renderSelect k false t (σk k e) =
      some (Tile.Construction.Select.Fibres.rlab k l) := by
    rw [render_face, hface] <;> rfl
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre,
    checked_U5_fibre k t e l hface hchecked,
    new_fibre_empty_of_cbp_owned k _ hown _ _ hphysical,
    Finset.union_empty]
  ext u
  simp only [Finset.mem_sdiff]
  constructor
  · exact And.left
  · intro hu
    refine ⟨hu, ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hvstock : v ∈ (tab k).base.data.stock := (mem_incomingTiles.mp hv).1
    exact cbp_not_E k _
      (render_mem k (tab k).base.data (oddD k) (cbp_tab k) v hvstock)

end Tile.Construction.Orientation.SelectFibre



end

-- source: Tile.Construction.Orientation.SelectOccurrenceChecked
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOccurrenceChecked

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.SelectOccurrence

/-- Every outward nonblank face of an actual even source occurrence is in
certSel_installed's exact domain. No row uniqueness or reachability is used. -/
theorem occurrence_checked {k : Fin 4} (o : EvenOccurrence k) (e : Direction 3)
    (hf : o.sourceTile e ≠ none) (hne : e ≠ o.sourcePred) :
    Checked (tab k) o.sourceTile e := by
  obtain ⟨a, ha⟩ := rowOf_exists (tab k).base.data (tab k).base.wf
    o.row o.row_mem
  have hbp : ((tab k).base.data.pick o.row.s o.row.b a).1 = o.row.bp :=
    congrArg Row.bp ha
  have hx : ((tab k).base.data.slots o.row.b
      ((tab k).base.data.pick o.state o.row.b a).1)[o.index]? = some o.slot := by
    change ((tab k).base.data.slots o.row.b
      ((tab k).base.data.pick o.row.s o.row.b a).1)[o.index]? = some o.slot
    rw [hbp]
    exact o.slot_at
  have ht : (tab k).base.data.tile o.slot.2.1
      ((tab k).base.data.rowOf o.state o.row.b a) = o.sourceTile := by
    change (tab k).base.data.tile o.slot.2.1
      ((tab k).base.data.rowOf o.row.s o.row.b a) = o.sourceTile
    rw [ha] <;> rfl
  have hentry : ¬ (o.index = 0 ∧ e = zm) := by
    rintro ⟨hj, he⟩
    exact hne (he.trans (o.sourcePred_zero hj).symm)
  have hc := Tile.Construction.Orientation.SelectChecked.slot_checked k o.state o.row.b a
    o.index o.slot hx e (by simpa only [ht] using hf) hentry
  simpa only [ht] using hc

end Tile.Construction.Orientation.SelectOccurrenceChecked



end

-- source: Tile.Construction.Orientation.SelectContact
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Labels.SelExhaustion Tile.Construction.Native.SelectClassifier

open Tile.Construction.Orientation.SelectOccurrence

open Tile.Construction.Orientation.SelectOccurrenceChecked

open Tile.Construction.Orientation.SelectSourceContact Tile.Construction.Orientation.SelectFibre

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The exact source incoming set provides a stock witness and a matching
source face. The already proved source-index exactness is used symbolically. -/
theorem source_incoming_faces (k : Fin 4) (t v : PTile) (d : Direction 3)
    (l : Label) (ht : t d = some l)
    (hv : v ∈ incomingTiles (srcSys (tab k)) t d) :
    v ∈ (tab k).base.data.stock ∧ v d.opposite = some l := by
  have hi : v ∈ indexedIncoming (srcSys (tab k)) (selIndex (srcSys (tab k))) t d := by
    rw [exactAt_selIndex (srcSys (tab k)) rfl t d]
    exact hv
  exact (mem_indexedIncoming (srcSys (tab k)) rfl t d l ht v).mp hi

/-- Every positive contact of every actual even station occurrence is
classified over the entire repaired U* inventory. The final branch returns
real source extras with their correct input; their own outgoing law is not
assumed or asserted. -/
theorem positive_contact {k : Fin 4} (o : EvenOccurrence k)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (hstock : other ∈ starInventory.stock)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        o.tile other e) :
    (e = o.pred ∧ ∃ label : String,
      o.tile o.pred = some label ∧ other o.pred.opposite = some label) ∨
    (∃ z : EvenOccurrence k, other = z.tile ∧ e.opposite = z.pred) ∨
    (∃ v : PTile, v ∈ (tab k).base.data.extras ∧
      other = renderSelect k false v ∧ e.opposite = σk k ym ∧ v ym ≠ none) := by
  obtain ⟨label, hsource, hother⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpositive
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  let d : Direction 3 := perm.symm e
  have he : σk k d = e := by
    change perm (perm.symm e) = e
    exact Equiv.apply_symm_apply _ _
  by_cases hd : d = o.sourcePred
  · have heq : e = o.pred := he.symm.trans (congrArg (σk k) hd)
    refine Or.inl ⟨heq, label, ?_, ?_⟩
    · rw [← heq]
      exact hsource
    · rw [← heq]
      exact hother
  · right
    change renderSelect k false o.sourceTile e = some label at hsource
    rw [← he, render_face] at hsource
    obtain ⟨l, hl, hlabel⟩ := Option.map_eq_some_iff.mp hsource
    have hlabel' : label = Tile.Construction.Select.Fibres.rlab k l := hlabel.symm
    have hnonblank : o.sourceTile d ≠ none := by
      rw [hl]
      exact Option.some_ne_none l
    have hc := occurrence_checked o d hnonblank hd
    have hm : other ∈ starInventory.fibre (σk k d).opposite
        (some (Tile.Construction.Select.Fibres.rlab k l)) := by
      apply Tile.Construction.Family.Inventory.mem_fibre.mpr
      refine ⟨hstock, ?_⟩
      simpa only [he, hlabel'] using hother
    rw [checked_star_fibre k o.sourceTile o.source_mem d l hl hc] at hm
    obtain ⟨v, hv, hvphys⟩ := Finset.mem_image.mp hm
    obtain ⟨hvstock, hvface⟩ := source_incoming_faces k o.sourceTile v d l hl hv
    rcases source_receiver_orientation o d l hl hd v hvstock hvface with
      ⟨z, rfl, hpred⟩ | ⟨hextra, hpred, hin⟩
    · refine Or.inl ⟨z, hvphys.symm, ?_⟩
      change e.opposite = σk k z.sourcePred
      rw [← he, σk_opp, hpred]
    · refine Or.inr ⟨v, hextra, hvphys.symm, ?_, hin⟩
      rw [← he, σk_opp, hpred]

end Tile.Construction.Orientation.SelectContact



end

-- source: Tile.Construction.Orientation.SelectExtras
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectExtras

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Orientation.Projection Tile.Construction.Orientation.SelectHeader

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

/-- Projection of the literal extras constructor of each installed frame.
No row, shape, physical stock or generated catalogue is evaluated. -/
theorem extras_eq (k : Fin 4) :
    (tab k).base.data.extras =
      [sourceBlank, sourceHead .align, sourceHead .pace,
        sourceHead .fup, sourceHead .bterm] := by
  fin_cases k <;> rfl

theorem sourceBlank_face (e : Direction 3) : sourceBlank e = none := by
  simp [sourceBlank, Tile.Construction.Select.Select.mk]

/-- Every nonblank actual extra is one of the four semantic heads. -/
theorem source_coverage (k : Fin 4) (v : PTile)
    (hv : v ∈ (tab k).base.data.extras) (e : Direction 3) (hne : v e ≠ none) :
    ∃ key : Key, v = sourceHead key := by
  rw [extras_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne (sourceBlank_face e))
  · exact ⟨.align, rfl⟩
  · exact ⟨.pace, rfl⟩
  · exact ⟨.fup, rfl⟩
  · exact ⟨.bterm, rfl⟩

/-- The checked station contact law now names actual head roles, rather than
leaving its nonblank-extra branch as an unclassified source tile. -/
theorem station_contact {k : Fin 4}
    (o : Tile.Construction.Orientation.SelectOccurrence.EvenOccurrence k)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (hstock : other ∈ starInventory.stock)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        o.tile other e) :
    (e = o.pred ∧ ∃ label : String,
      o.tile o.pred = some label ∧ other o.pred.opposite = some label) ∨
    (∃ z : Tile.Construction.Orientation.SelectOccurrence.EvenOccurrence k,
      other = z.tile ∧ e.opposite = z.pred) ∨
    (∃ key : Key, other = tile k key ∧ e.opposite = pred k) := by
  rcases Tile.Construction.Orientation.SelectContact.positive_contact o other e hstock hpositive
      with
    hinput | hstation | ⟨v, hv, hphysical, hpred, hin⟩
  · exact Or.inl hinput
  · exact Or.inr (Or.inl hstation)
  · obtain ⟨key, rfl⟩ := source_coverage k v hv ym hin
    exact Or.inr (Or.inr ⟨key, hphysical, hpred⟩)

end Tile.Construction.Orientation.SelectExtras



end

-- source: Tile.Construction.Orientation.GateSelect
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.GateSelect

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Select.Select (Slot Label)

open Tile.Construction.Labels.SelExhaustion (tab σk σk_opp σk_symm)

open Tile.Construction.Family.SelectKeyedRoute (Index Role Port Key sourceFaces incoming outgoing serial_elim xp xm yp ym zp zm)

open Tile.Construction.Orientation.SelectOccurrence (EvenOccurrence Occurrence)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort)

open Tile.Construction.Return.KeyedFibre (keyedLabel)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem station_case (k : Fin 4) (o : EvenOccurrence k) : Case (.station k o) := by
  intro u e hu hp
  rcases Tile.Construction.Orientation.SelectExtras.station_contact o u e hu hp with
    h | ⟨o', ht, hd⟩ | ⟨key, ht, hd⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨.station k o', ht.symm, hd⟩
  · exact Or.inr ⟨.extra k key, ht.symm, hd⟩

end

end Tile.Construction.Orientation.GateSelect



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

/-- Embed a closed gate/SELECT clause without changing its actual source or child. -/
theorem of_gateSelect {s : Tile.Construction.Orientation.GateSelect.Src}
    (h : Tile.Construction.Orientation.GateSelect.Case s) : SumCase (.gateSelect s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨child,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.gateSelect child,ht,hi⟩

theorem selectStation_case_proof (k : Fin 4)
    (o : Tile.Construction.Orientation.SelectOccurrence.EvenOccurrence k) :
    SumCase (.gateSelect (.station k o)) :=
  of_gateSelect (Tile.Construction.Orientation.GateSelect.station_case k o)

end Tile.Construction.Orientation.OrientationCertificate



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.OrientationCertificate in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ (k : Fin 4)
    (o : Tile.Construction.Orientation.SelectOccurrence.EvenOccurrence k),
    SumCase (.gateSelect (.station k o)) :=
  @Tile.Construction.Orientation.OrientationCertificate.selectStation_case_proof
end
