-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.GateRegistration.raw_fan_gate_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:29:35.244625+00:00
-- url     : https://prove2.me/submissions/adcc3792-f2e2-418a-8608-364bc22b2c7b

import Definitions.hex_36.hex_e1.Def_Tile_Construction_Odd_AlignHeaderAndEntry
import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Theorems.hex_a1.hex_76.Thm_Tile_Construction_Passes_Out_FanOutEven_even_owned_inv
import Theorems.hex_51.hex_23.Thm_Tile_Construction_Passes_Out_FanOutOwner_star_owning
import Definitions.hex_21.hex_a7.Def_Tile_Construction_Passes_Out_LaunchForkUniform
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf
import Definitions.hex_08.hex_0f.Def_Tile_Construction_Transport_BayWord
import Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp
import Definitions.hex_b0.hex_76.Def_Tile_Construction_Native_SelectClassifierInverse
import Theorems.hex_ba.hex_15.Thm_Tile_Construction_Passes_Out_FanOutOddInverse_odd_out_rendered_inv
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
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.GetElem
import Init.PropLemmas
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.BasicAux
import Init.Data.Nat.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Sum.Basic
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Ext
import Init.SizeOf
import Mathlib
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.StringOrder
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Range
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Rat.Basic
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
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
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
import Mathlib.Logic.ExistsUnique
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
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Tactics
import Lean
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.RelClasses
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Batteries.Tactic.OpenPrivate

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

/-- The bounded substring check excludes every valid UTF-8 match position. -/
theorem noMatchRange_sound (s pattern : String) (hp : pattern ≠ "") (lo hi : Nat)
    (check : NoMatchRange s pattern lo hi) (p : s.toSlice.Pos)
    (hlo : lo ≤ p.offset.byteIdx) (hhi : p.offset.byteIdx < hi) :
    ¬ MatchesAt pattern p := by
  intro hm
  obtain ⟨q, hq⟩ := matchesAt_iff_exists_isLongestMatchAt.mp hm
  have hoff := ForwardStringSearcher.offset_of_isLongestMatchAt hp hq
  have heq := (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mp hq
  have hbound : p.offset.byteIdx < s.utf8ByteSize + 1 := by
    have h := p.le_endPos
    simp only [Slice.Pos.le_iff, Pos.Raw.le_iff, Slice.offset_endPos,
      Slice.byteIdx_rawEndPos, String.utf8ByteSize_toSlice] at h
    omega
  apply check ⟨p.offset.byteIdx, hbound⟩ hlo hhi
  simpa [hoff] using heq

/-- Replacing an absent nonempty pattern leaves a nonempty literal unchanged. -/
theorem replace_of_noMatch (s pattern replacement : String) (hp : pattern ≠ "")
    (hs : 0 < s.utf8ByteSize) (check : NoMatchRange s pattern 0 s.utf8ByteSize) :
    s.replace pattern replacement = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro p _ hhi
      apply noMatchRange_sound s pattern hp 0 s.utf8ByteSize check p (Nat.zero_le _)
      simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
    · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

theorem replace_of_oneMatch_raw (s pattern replacement beforeText afterText : String)
    (hp : pattern ≠ "") (cert : OneMatchCert s pattern beforeText afterText) :
    s.replace pattern replacement = beforeText ++ replacement ++ afterText := by
  obtain ⟨p, q, hpre, hpost, before, after, matchBytes, prefix_eq, suffix_eq⟩ := cert
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos p, .matched p q, .rejected q s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · intro x _ hhi
      apply noMatchRange_sound s pattern hp 0 p.offset.byteIdx before x (Nat.zero_le _)
      exact hhi
    · apply IsValidSearchFrom.matched
      · apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
        simpa using matchBytes
      · apply IsValidSearchFrom.mismatched hpost
        · intro x hlo hhi
          apply noMatchRange_sound s pattern hp q.offset.byteIdx s.utf8ByteSize after x hlo
          simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
        · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [prefix_eq, suffix_eq, String.append_assoc]

/-- One source substitution, stated only through its semantic certificate. -/
theorem replace_of_oneMatch (s pattern replacement beforeText afterText : String)
    (hp : pattern ≠ "") (cert : OneMatchCert s pattern beforeText afterText) :
    s.replace pattern replacement = beforeText ++ replacement ++ afterText :=
  replace_of_oneMatch_raw s pattern replacement beforeText afterText hp cert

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

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

end LocatedTree

end Tile.Checker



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

-- source: Tile.Construction.Passes.Fan.Core
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Core

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem gate_launcher_bond (p : Parity) (k : Bay) :
    gateTile p k zp = bfLauncherTile (!p) zm := by
  simp [gateTile, bfLauncherTile, zp, zm]

end Tile.Construction.Passes.Fan.Core

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralMachine

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStateCode

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralStateCode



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

end Tile.Construction.Family.SelectKeyedRoute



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

/-- **No match.** -/
theorem replace_none (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoStartIn s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      apply noMatch_of_noStartIn pat hpat s.toSlice s 0 hn _ q (Nat.zero_le _)
        (by simp only [String.size_toByteArray]; omega)
      intro i hi
      rw [String.copy_toSlice, Nat.zero_add]
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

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

-- source: Tile.Construction.Select.StoreSpellingGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

/-- The heads carry no `{`, `B` or `F` byte. -/
theorem qHeads_noByte : ∀ qc ∈ qHeads, NoByte 123 (String.ofList qc) ∧
    NoByte 66 (String.ofList qc) ∧ NoByte 70 (String.ofList qc) := by
  decide +kernel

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

-- source: Tile.Construction.Passes.Fan.OutLauncherSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutLauncherSpelling

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

theorem spell_launch (q : Bool) : spell (.bfLaunch q) = launchText q := by
  cases q <;> rfl

theorem launch_noFan (q : Bool) (replacement : String) :
    (launchText q).replace "FAN0" replacement = launchText q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · cases q <;> decide
  · cases q <;> decide +kernel

theorem template_launch (q : Bool) :
    (launchTemplate q).replace "{0}" "H.out" = launchText q := by
  let s := launchTemplate q
  let p : s.toSlice.Pos := s.toSlice.pos ⟨38⟩ (by cases q <;> decide)
  let r : s.toSlice.Pos := s.toSlice.pos ⟨41⟩ (by cases q <;> decide)
  let before := if q then "c43-r1-BF0:north[north17[base,lo[o,o:k"
    else "c43-r1-BF0:north[north17[base,lo[e,e:k"
  have cert : OneMatchCert s "{0}" before ",3]]]" :=
    ⟨p, r, by cases q <;> decide, by cases q <;> decide,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel⟩
  have h := replace_of_oneMatch s "{0}" "H.out" before ",3]]]" (by decide) cert
  rw [h]
  cases q <;> decide +kernel

theorem launch_header (q : Bool) (replacement : String) :
    (launchText q).replace "BF0" replacement =
      "c43-r1-" ++ replacement ++ launchTail q := by
  let s := launchText q
  let p : s.toSlice.Pos := s.toSlice.pos ⟨7⟩ (by cases q <;> decide)
  let r : s.toSlice.Pos := s.toSlice.pos ⟨10⟩ (by cases q <;> decide)
  have cert : OneMatchCert s "BF0" "c43-r1-" (launchTail q) :=
    ⟨p, r, by cases q <;> decide, by cases q <;> decide,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel⟩
  exact replace_of_oneMatch s "BF0" replacement "c43-r1-" (launchTail q) (by decide) cert

theorem side_noFup (side : Fin 4) (q : Bool) (replacement : String) :
    (sideText side q).replace "FUP0" replacement = sideText side q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · fin_cases side <;> cases q <;> decide
  · fin_cases side <;> cases q <;> decide +kernel

theorem launch_template_lookup (q : Bool) :
    (if q then Tile.Construction.Family.SelectSpelling.oddTemplates else
                Tile.Construction.Family.SelectSpelling.evenTemplates)[5]? =
      some (1, false, launchTemplate q) := by
  cases q <;> decide +kernel

theorem launch_station_lookup :
    Tile.Construction.Family.SelectSpelling.stationNames[1]? = some "H.out" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames,
      Tile.Construction.Family.SelectSpelling.stationStateNames]
  rw [Array.getElem?_map, Array.getElem?_append_left (by decide)]
  rfl

attribute [local irreducible] Tile.Construction.Family.SelectSpelling.evenTemplates
  Tile.Construction.Family.SelectSpelling.oddTemplates
      Tile.Construction.Family.SelectSpelling.stationNames
  Tile.Construction.Family.SelectSpelling.keyNames
      Tile.Construction.Family.SelectSpelling.evenPrivate
      Tile.Construction.Family.SelectSpelling.oddPrivate

/-- OUT's native template 5 at station 1 spells the source BF launch label. -/
theorem nativeSpell_launch (q : Bool) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? q (5, [1]) =
        some (spell (.bfLaunch q)) := by
  rw [spell_launch]
  simp only [Tile.Construction.Family.SelectSpelling.nativeSpell?, launch_template_lookup]
  simp only [Bool.false_eq_true, ↓reduceIte, launch_station_lookup]
  exact congrArg some (template_launch q)

/-- The two source renderers agree on the shared BF launch constructor for
all four sides and both parities. -/
theorem labelName_launch (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q) =
      Tile.Construction.Family.SelectSpelling.spell side (q, (5, [1])) := by
  simp only [Tile.Construction.Passes.Fan.String.labelName, spell_launch,
      Tile.Construction.Passes.Fan.String.sideSpell, launch_noFan,
    Tile.Construction.Family.SelectSpelling.spell, nativeSpell_launch, Option.getD_some,
    Tile.Construction.Family.SelectSpelling.sideSpell]
  simp only [launch_header]
  change sideText side q = (sideText side q).replace "FUP0" ("FUP" ++ toString side.val)
  exact (side_noFup side q _).symm

end Tile.Construction.Passes.Fan.OutLauncherSpelling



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

/-- `c43-r1-BF0` and a head `Q` without `B`, `F`: the side changes and the head is kept. -/
theorem side_bf (d : Fin 4) (Q R : String) (hB : NoByte 66 Q) (hF : NoByte 70 Q) :
    ∃ R', sideSpell d ("c43-r1-BF0" ++ Q ++ R) =
      "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold sideSpell
  have e : "c43-r1-BF0" ++ Q ++ R = "c43-r1-" ++ ("BF0" ++ (Q ++ R)) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide]
    simp only [String.append_assoc]
  rw [e]
  obtain ⟨T1, h1⟩ := replace_hit_keep "c43-r1-" "BF0" Q R ("BF" ++ toString d.val) (by decide)
    (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF hB)
  rw [h1]
  have e2 : "c43-r1-" ++ (("BF" ++ toString d.val) ++ (Q ++ T1)) =
      ("c43-r1-" ++ ("BF" ++ toString d.val) ++ Q) ++ T1 := by
    simp only [String.append_assoc]
  rw [e2]
  exact replace_keep _ T1 "FUP0" _ (by decide)
    (noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) hF)

theorem NoB.append {x y : String} (hx : NoB x) (hy : NoB y) : NoB (x ++ y) :=
  ⟨NoByte.append hx.1 hy.1, NoByte.append hx.2.1 hy.2.1, NoByte.append hx.2.2 hy.2.2⟩

theorem noB_store : NoB (String.ofList storeChars) := by decide +kernel

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellHead
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

/-- `nativeSpell?` at a template class returns one of its three substitution forms. -/
theorem nativeSpell_of_template (odd : Bool) (l : Label) (e : Nat × Bool × String) (v : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some e)
    (h : nativeSpell? odd l = some v) :
    v = e.2.2 ∨ (∃ x : String, v = e.2.2.replace "{0}" x) ∨
      ∃ x y : String, v = (e.2.2.replace "{0}" x).replace "{1}" y := by
  unfold nativeSpell? at h
  generalize (if odd then oddTemplates else evenTemplates) = T at h ht
  generalize (if odd then oddPrivate else evenPrivate) = P at h
  dsimp only at h
  rw [ht] at h
  obtain ⟨ar, km, t⟩ := e
  dsimp only at h ⊢
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, hx⟩ := h
    exact Or.inr (Or.inl ⟨x, (Option.some.inj hx).symm⟩)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, hv⟩ := h
    exact Or.inr (Or.inr ⟨x, y, (Option.some.inj hv).symm⟩)
  · cases h

end Tile.Construction.Select.StoreSpelling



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

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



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

/-- `spell_head` when `nativeSpell?` succeeds. -/
theorem spell_head_some (odd : Bool) (d : Fin 4) (l : Label) (Q R : String) (ar : Nat)
    (km : Bool) (ht : (if odd then oddTemplates else evenTemplates)[l.1]? =
      some (ar, km, "c43-r1-BF0" ++ Q ++ R))
    (hQ : NoB Q) (v : String) (hv : nativeSpell? odd l = some v) :
    ∃ R', spell d (odd, l) = "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold spell
  rw [hv, Option.getD_some]
  have hn : NoByte 123 ("c43-r1-BF0" ++ Q) := NoByte.append (by decide) hQ.1
  have n0 := noStartIn_of_noByte' 123 h0P0 hbP0 hn
  have n1 := noStartIn_of_noByte' 123 h0P1 hbP1 hn
  have hkeep : ∃ R1, v = "c43-r1-BF0" ++ Q ++ R1 := by
    rcases nativeSpell_of_template odd l _ v ht hv with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · exact ⟨R, rfl⟩
    · exact replace_keep _ R "{0}" x (by decide) n0
    · obtain ⟨R1, h1⟩ := replace_keep _ R "{0}" x (by decide) n0
      rw [h1]
      exact replace_keep _ R1 "{1}" y (by decide) n1
  obtain ⟨R1, rfl⟩ := hkeep
  exact side_bf d Q R1 hQ.2.1 hQ.2.2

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

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem stationName_noB (n : Nat) (h : n < stationNames.size) : NoB (stationNames[n]'h) := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_noByte _

/-- `nativeSpell_one` with station names. -/
theorem nativeSpell_one_station (odd : Bool) (c a : ℕ) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, false, t))
    (ha : a < stationNames.size) :
    nativeSpell? odd (c, [a]) = some (t.replace "{0}" (stationNames[a]'ha)) := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize stationNames = N at ha ⊢
  simp [Array.getElem?_eq_getElem ha]

/-- The side spelling of `c43-r1-BF0` + `P` + `y` (no `B`, `F` in `P`, `y`). -/
theorem side_exact (d : Fin 4) (P y : String) (hP : NoB P) (hy : NoB y)
    (hP0 : 0 < P.utf8ByteSize) :
    sideSpell d ("c43-r1-BF0" ++ (P ++ y)) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ y)) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" _ _ (by decide) (by decide) (pos_append_left _ hP0)
      (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF (hP.append hy).2.1)]
  apply replace_none _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) (hP.append hy).2.2

/-- The side spelling of an arity-one template `c43-r1-BF0` + `P` + `{0}` + `B` at `x`. -/
theorem spell_one_exact (d : Fin 4) (P B x : String) (hP : NoB P) (hB : NoB B) (hx : NoB x)
    (hP0 : 0 < P.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize) :
    sideSpell d ((("c43-r1-BF0" ++ P) ++ ("{0}" ++ B)).replace "{0}" x) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ (x ++ B))) := by
  rw [replace_one _ "{0}" B x (by decide) (pos_append_left _ (by decide)) hB0
    (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP.1))
    (noStartIn_of_noByte' 123 h0P0 hbP0 hB.1), String.append_assoc]
  exact side_exact d P (x ++ B) hP (hx.append hB) hP0

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Native.SelectClassifierInverse
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace

/-- Inverting physical family membership yields the actual source station
leaf or the actual symbolic keyed-return constructor, with no stock census. -/
theorem physical_source_inv (d : Fin 4) (τ : PhysicalTile 3 String)
    (ht : τ ∈ (Tile.Construction.Family.Select.physicalFamily d).stock) :
    (∃ (odd : Bool) (t : PTile), t ∈ (installedData d odd).stock ∧
      τ = renderSelect d odd t) ∨
    (∃ i : Tile.Construction.Family.SelectKeyedRoute.Index,
      τ = Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
        (Tile.Construction.Family.SelectKeyedRoute.sourceTile d i)) := by
  rw [Tile.Construction.Family.Select.stock_physicalFamily] at ht
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ht
  change σ ∈ ((Tile.Construction.Family.Select.stationStringFamily d).union
    (Tile.Construction.Family.SelectKeyedRoute.stringFamily d)).stock at hσ
  rw [Tile.Construction.Family.Family.stock_union] at hσ
  rcases Finset.mem_union.mp hσ with hs | hr
  · rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift] at hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    rw [Tile.Construction.Family.Select.cbp_data,
        Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily] at hu
    rcases Finset.mem_union.mp hu with he | ho
    · obtain ⟨t, hsource, rfl⟩ := Finset.mem_image.mp he
      left
      refine ⟨false, t, hsource, ?_⟩
      congr 1
      funext q
      simp only [GlueLift.liftTile_apply, Option.map_map]
      rfl
    · obtain ⟨t, hsource, rfl⟩ := Finset.mem_image.mp ho
      left
      refine ⟨true, t, hsource, ?_⟩
      congr 1
      funext q
      simp only [GlueLift.liftTile_apply, Option.map_map]
      rfl
  · obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact Or.inr ⟨i, congrArg (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)) hi.symm⟩

end Tile.Construction.Native.SelectClassifier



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

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

theorem cbpFrameIndex_eq_outerFrame (side : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side =
        Tile.Construction.Passes.Fup.String.outerFrame side := by
  fin_cases side <;> rfl

section Root

variable (root : Root)

end Root

end Tile.Construction.Passes.Fup.Links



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

-- source: Tile.Construction.Passes.Fan.OutGateString
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutGateString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.String

/-- The two source roles have the same actual String glue across the
vertical gate-to-LU bond, for every side, parity and bay. -/
theorem gate_launcher_string_bond (side : Fin 4) (p : Parity) (k : Bay) :
    installedGate side p k zp = sourceLauncher side (!p) zm := by
  simp only [installedGate, sourceLauncher, Tile.Construction.Frames.Frozen.tile_apply]
  have hp : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (outerFrame side).val)).symm zp = zp := by
    fin_cases side <;> rfl
  have hm : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (outerFrame side).val)).symm zm = zm := by
    fin_cases side <;> rfl
  rw [hp, hm]
  exact congrArg (Option.map (Tile.Construction.Frames.Frozen.label (outerFrame side)))
    (congrArg (Option.map (labelName side)) (gate_launcher_bond p k))

/-- The FAN launcher incoming face is the rendered shared BF launch constructor. -/
theorem sourceLauncher_zm_code (side : Fin 4) (q : Bool) :
    sourceLauncher side q zm = some (Tile.Construction.Frames.Frozen.label (outerFrame side)
      (labelName side (.bfLaunch q))) := by
  fin_cases side <;> rfl

end Tile.Construction.Passes.Fan.OutGateString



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

-- source: Tile.Construction.Passes.Out.LaunchForkUniform
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LaunchForkUniform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

section Launcher

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Fan.Core (bfLauncherTile)

theorem spell_reader (q : Bool) :
    Tile.Construction.Passes.Fan.Spelling.spell (.bfReaderStart q) = readerText q := by
  cases q <;> rfl

theorem reader_noFan (q : Bool) (r : String) :
    (readerText q).replace "FAN0" r = readerText q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · cases q <;> decide
  · cases q <;> decide +kernel

theorem reader_header (q : Bool) (r : String) :
    (readerText q).replace "BF0" r = "c43-r1-" ++ r ++ readerTail q := by
  let s := readerText q
  let p : s.toSlice.Pos := s.toSlice.pos ⟨7⟩ (by cases q <;> decide)
  let r' : s.toSlice.Pos := s.toSlice.pos ⟨10⟩ (by cases q <;> decide)
  have cert : OneMatchCert s "BF0" "c43-r1-" (readerTail q) :=
    ⟨p, r', by cases q <;> decide, by cases q <;> decide,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel⟩
  exact replace_of_oneMatch s "BF0" r "c43-r1-" (readerTail q) (by decide) cert

theorem reader_noFup (side : Fin 4) (q : Bool) (r : String) :
    ("c43-r1-" ++ ("BF" ++ toString side.val) ++ readerTail q).replace "FUP0" r =
      "c43-r1-" ++ ("BF" ++ toString side.val) ++ readerTail q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · fin_cases side <;> cases q <;> decide
  · fin_cases side <;> cases q <;> decide +kernel

/-- **The two source renderers agree on the BF reader-start label** (the `xp` face of the shared
launcher), for all four sides: the analogue of
`Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch`. -/
theorem labelName_readerStart (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfReaderStart q) =
      Tile.Construction.Family.SelectSpelling.sideSpell side
          (Tile.Construction.Passes.Fan.Spelling.spell (.bfReaderStart q)) := by
  simp only [Tile.Construction.Passes.Fan.String.labelName,
      Tile.Construction.Passes.Fan.String.sideSpell,
      Tile.Construction.Family.SelectSpelling.sideSpell,
    spell_reader, reader_noFan, reader_header, reader_noFup]

theorem frame_eq (side : Fin 4) : Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side =
    Tile.Construction.Passes.Fan.String.outerFrame side := by
  fin_cases side <;> rfl

end Launcher

end Tile.Construction.Passes.Out.LaunchForkUniform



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

-- source: Tile.Construction.Passes.Fan.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

end Tile.Construction.Passes.Fan.Links

namespace Tile.Construction.Passes.Fan.Links.HeaderLabel

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open _root_.String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

end Tile.Construction.Passes.Fan.Links.HeaderLabel

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

section Root

variable (root : Root)

theorem fanFrame_turn : root.fanFrame.turn = Tile.Construction.Passes.Fan.String.outerFrame
    root.side := by
  rw [show root.fanFrame.turn = root.frame.turn from rfl, root.frame_eq,
    Tile.Construction.Passes.Fup.Links.cbpFrameIndex_eq_outerFrame]
  rfl

end Root

end Tile.Construction.Passes.Fan.Links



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

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem template_of_list (templates : Array (Nat × Bool × String)) (i : Nat)
    (value : Nat × Bool × String) (h : templates.toList[i]? = some value) :
    templates[i]? = some value :=
  (Array.getElem?_toList (xs := templates) (i := i)).symm.trans h

end Spell

end Tile.Construction.Return.KeyedReturnLinks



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

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

end Tile.Construction.Passes.Cbp.StationLinks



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

/-- The corresponding fact for a new outgoing occurrence. -/
theorem outgoing_none_bound (d : OutOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Occurrence.ChoiceBinding, hs, hnone]
  · intro ref h
    rw [hnone] at h
    cases h

/-- **S3**: once the actual OUT source has been reified, its seam fields and fresh ref give a
registration (`OutgoingJoin` is the exact relation, including its full-tile launcher equation). -/
theorem s3_lift (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : DispatchOccurrence) (a : OutOccurrence)
    (hprev : (prev p hp).source = .dispatch before)
    (href : before.ref = .birth (history.rank p))
    (graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin before a)
    (self : a.ref = .birth (history.rank c))
    (parent : a.parent = before.ref) (pending : a.choice = none)
    (position : before.position = a.predecessorPosition)
    (adjacent : Tile.ATAM.nbr a.position a.inputFace = before.position)
    (port : ∃ g : String, a.tile a.inputFace = some g ∧
      before.tile a.inputFace.opposite = some g)
    (node : (a.position, a.tile) =
      ((history.placement c).position, (history.placement c).tile)) :
    Admitted raw c prev := by
  have edge : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor before a :=
    ⟨graph, parent, position, adjacent, port⟩
  apply admit_birth raw c p hp prev hpar (.outgoing a) node
    (outgoing_none_bound a c self pending) trivial (parent.trans href)
  · rw [hprev]
    exact AuthSourceEdge.dispatchOutgoing before a edge
  · intro d h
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

-- source: Tile.Construction.Odd.AlignHeaderAndEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

/-- Lookup transports an invariant of source constructors. This generic
induction does not inspect an array, a stock, or any station-state values. -/
theorem allGood_lookup {lo n : Nat}
    (tree : LocatedTree (Template false) lo n) :
    AllGood tree → ∀ {j : Nat} {value : Nat × Bool × String},
    (tree.render Template.render).get? j = some value →
    ∃ (i : Nat) (descriptor : Template false i),
      DescriptorGood descriptor ∧ value = Template.render i descriptor := by
  induction tree with
  | leaf =>
      intro _ j value h
      simp [LocatedTree.render, IndexTree.T.get?] at h
  | node left descriptor right ihl ihr =>
      intro hall j value h
      obtain ⟨hleft, hdescriptor, hright⟩ := hall
      simp only [LocatedTree.render, IndexTree.T.get?, LocatedTree.render_size] at h
      split_ifs at h with hlt heq
      · exact ihl hleft h
      · exact ⟨_, descriptor, hdescriptor, (Option.some.inj h).symm⟩
      · exact ihr hright h

/-- The original even descriptor constructors expose the required `n` or
`o[e` prefix. The eight constants are the existing source tree's subtrees,
not new certificate shards or a newly generated table. Only the `northl`
branches leave nontrivial goals, each discharged by its literal prefix. -/
theorem even_descriptors_good : AllGood evenTemplatesDescTree := by
  simp only [evenTemplatesDescTree,
    evenTemplatesDescBlock0, evenTemplatesDescBlock1,
    evenTemplatesDescBlock2, evenTemplatesDescBlock3,
    evenTemplatesDescBlock4, evenTemplatesDescBlock5,
    evenTemplatesDescBlock6, evenTemplatesDescBlock7,
    AllGood, DescriptorGood, true_and, and_true]
  repeat' apply And.intro
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem body_of_head_n (body : String)
    (h : body.toList.head? = some 'n') : ∃ rest, body = "n" ++ rest := by
  cases hbody : body.toList with
  | nil => simp [hbody] at h
  | cons c cs =>
      have hc : c = 'n' := Option.some.inj (by simpa [hbody] using h)
      subst c
      refine ⟨String.ofList cs, ?_⟩
      apply String.toList_injective
      simpa [String.toList_append] using hbody

theorem body_of_take_oe (body : String)
    (h : body.toList.take 3 = ['o', '[', 'e']) :
    ∃ rest, body = "o[e" ++ rest := by
  refine ⟨String.ofList (body.toList.drop 3), ?_⟩
  apply String.toList_injective
  simp only [String.toList_append, String.toList_ofList]
  change body.toList = ['o', '[', 'e'] ++ body.toList.drop 3
  rw [← h, List.take_append_drop]

/-- The finite alternatives here are the original semantic head constructors,
not class ordinals, template entries, source states, or physical tiles. -/
theorem nonNorthl_safe (head : Head) (hne : head ≠ .northl) :
    NoB head.text ∧
      ¬ head.text.toList <+: oddLaunchHead.toList ∧
      ¬ oddLaunchHead.toList <+: head.text.toList := by
  cases head <;> first | exact False.elim (hne rfl) | decide

/-- Reassociate symbolic strings before comparing their fixed literal heads.
The arbitrary payload is never reduced by definitional equality. -/
theorem append_head_merge (front head lead rest : String) :
    front ++ head ++ (lead ++ rest) = front ++ (head ++ lead) ++ rest := by
  simp only [String.append_assoc]

/-- Reuse the original grammar's byte theorem at its northl head. -/
theorem northl_noB : NoB (Head.text .northl) := by
  exact qHeads_noByte (Head.text .northl).toList (by decide)

/-- Factor the original store renderer uniformly in parity and all four
fields. Generalizing the field tuple keeps the role's indexed match out of
the string calculation; only append associativity remains. -/
theorem store_text_head {odd : Bool} (role : StoreRole odd) :
    ∃ rest, role.text = "c43-r1-BF0" ++ ":north[north17[base,store[" ++ rest := by
  unfold StoreRole.text StoreRole.body
  generalize role.fields = fields
  rcases fields with ⟨parity, readBit, writeBit, tail⟩
  dsimp only
  let rest : String :=
    parity ++ "," ++ parity ++ ":k{0}," ++
      (if readBit then "1" else "0") ++ "," ++
      (if writeBit then "1" else "0") ++ "," ++
      parity ++ ":k{1}," ++ tail ++ "]]]"
  refine ⟨rest, ?_⟩
  have hprefix : "c43-r1-BF0:" ++ "north[north17[base,store[" =
      "c43-r1-BF0" ++ ":north[north17[base,store[" := by rfl
  simpa only [rest, String.append_assoc] using
    congrArg (fun Q : String => Q ++ rest) hprefix

/-- Every good original descriptor has a literal separating head before
any placeholder, even when its arbitrary remainder is unrestricted. -/
theorem descriptor_separating_head {i : Nat}
    (descriptor : Template false i) (hgood : DescriptorGood descriptor) :
    ∃ Q R, NoB Q ∧
      (¬ Q.toList <+: oddLaunchHead.toList ∧
        ¬ oddLaunchHead.toList <+: Q.toList) ∧
      (Template.render i descriptor).2.2 = "c43-r1-BF0" ++ Q ++ R := by
  cases descriptor with
  | nonStore ar km head body =>
      by_cases hhead : head = .northl
      · subst head
        rcases hgood with hn | he
        · obtain ⟨rest, rfl⟩ := body_of_head_n body hn
          refine ⟨":north[north17[base,ln", rest,
            NoB.append (y := "n") northl_noB (by decide), by decide, ?_⟩
          exact (append_head_merge "c43-r1-BF0" (Head.text .northl) "n" rest).trans
            (congrArg (fun Q : String => "c43-r1-BF0" ++ Q ++ rest)
              (show Head.text .northl ++ "n" = ":north[north17[base,ln" from rfl))
        · obtain ⟨rest, rfl⟩ := body_of_take_oe body he
          refine ⟨":north[north17[base,lo[e", rest,
            NoB.append (y := "o[e") northl_noB (by decide), by decide, ?_⟩
          exact (append_head_merge "c43-r1-BF0" (Head.text .northl) "o[e" rest).trans
            (congrArg (fun Q : String => "c43-r1-BF0" ++ Q ++ rest)
              (show Head.text .northl ++ "o[e" = ":north[north17[base,lo[e" from rfl))
      · obtain ⟨hNoB, hsep⟩ := nonNorthl_safe head hhead
        exact ⟨head.text, body, hNoB, hsep, rfl⟩
  | store role =>
      obtain ⟨rest, htext⟩ := store_text_head role
      exact ⟨":north[north17[base,store[", rest, noB_store, by decide, htext⟩

/-- The actual array lookup is the erasure of the original good tree.
No private-label lookup is admitted here. -/
theorem even_template_separating_head (c ar : Nat) (km : Bool) (template : String)
    (h : evenTemplates[c]? = some (ar, km, template)) :
    ∃ Q R, NoB Q ∧
      (¬ Q.toList <+: oddLaunchHead.toList ∧
        ¬ oddLaunchHead.toList <+: Q.toList) ∧
      template = "c43-r1-BF0" ++ Q ++ R := by
  change (evenTemplatesDescTree.render Template.render).toList.toArray[c]? = _ at h
  rw [LocatedTree.array_lookup_eq] at h
  obtain ⟨i, descriptor, hgood, hvalue⟩ :=
    allGood_lookup evenTemplatesDescTree even_descriptors_good h
  obtain ⟨Q, R, hQ, hsep, htext⟩ := descriptor_separating_head descriptor hgood
  rw [← hvalue] at htext
  exact ⟨Q, R, hQ, hsep, htext⟩

/-- Reuse the installed stock-validity contract; no new stock check. -/
theorem even_stock_valid (side : Fin 4) :
    stockCheck (Tile.Construction.Family.Select.evenData side) = true := by
  fin_cases side
  · exact stockCheck_BF
  · exact stockCheck_BF1e
  · exact stockCheck_BF2e
  · exact stockCheck_BF3e

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

theorem odd_template_five :
    oddTemplates[5]? = some (1, false,
      ("c43-r1-BF0" ++ oddLaunchHead) ++ ("{0}" ++ ",3]]]")) := by
  exact Tile.Construction.Return.KeyedReturnLinks.template_of_list _ _ _ rfl

theorem odd_launch_exact (side : Fin 4) (s : Nat) (hs : s < stationNames.size) :
    spell side (true, (5, [s])) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (oddLaunchHead ++ (stationNames[s] ++ ",3]]]"))) := by
  unfold spell
  rw [nativeSpell_one_station true 5 s _ (by simpa using odd_template_five) hs,
    Option.getD_some]
  exact spell_one_exact side oddLaunchHead ",3]]]" _ (by decide) (by decide)
    (stationName_noB s hs) (by decide) (by decide)

end Tile.Construction.Odd.AlignSourceInverse

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The query face is unchanged by the actual fixed CBP frame. -/
theorem frame_zm (side : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side).val)).symm zm = zm := by
  fin_cases side <;> rfl

end Tile.Construction.Odd.AlignInventory

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory

set_option autoImplicit false

namespace Tile.Construction.Odd.InitialDispatchReification

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef cbpData cbpStationOrigin CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece Occurrence)

open Tile.Construction.Select.SeamReification (cbpHeader)

/-- Consume the original table WF certificate. The elbow changes only
slots and sites, so its LU kind, tile evaluator, and luTile are unchanged.
The finite split only exposes the side/parity selectors; it does not
traverse states, rows, stock, or station shapes. -/
theorem cbp_tile_lu (side : Fin 4) (odd : Bool) (row : Row) :
    (cbpData side odd).tile (cbpData side odd).luKind row =
      (cbpData side odd).luTile row.s := by
  have h := (Tile.Construction.Align.Chain.sideTable side odd).wf.tile_lu row
  fin_cases side <;> cases odd <;> exact h

end Tile.Construction.Odd.InitialDispatchReification

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Odd.AlignSourceInverse

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory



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

-- source: Tile.Construction.Passes.Out.WholeReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.FanOutGateWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.OutGateString

open Tile.Construction.Labels.StringReplaceCertificate

theorem spell_reader (q : Bool) :
    Tile.Construction.Passes.Fan.Spelling.spell (.bfReaderStart q) = readerText q := by
  cases q <;> rfl

theorem reader_template_lookup (q : Bool) :
    (if q then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[4]? =
        some (1, false, readerTemplate q) := by
  cases q <;>
    exact Tile.Construction.Return.KeyedReturnLinks.template_of_list _ _ _ rfl

theorem out_station_lookup :
    Tile.Construction.Family.SelectSpelling.stationNames[1]? = some "H.out" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames,
    Tile.Construction.Family.SelectSpelling.stationStateNames]
  rw [Array.getElem?_map, Array.getElem?_append_left (by decide)]
  rfl

theorem template_reader (q : Bool) :
    (readerTemplate q).replace "{0}" "H.out" = readerText q := by
  let s := readerTemplate q
  let p : s.toSlice.Pos := s.toSlice.pos ⟨38⟩ (by cases q <;> decide)
  let r : s.toSlice.Pos := s.toSlice.pos ⟨41⟩ (by cases q <;> decide)
  let before := if q then "c43-r1-BF0:north[north17[base,ln[o,o:k"
    else "c43-r1-BF0:north[north17[base,ln[e,e:k"
  have cert : OneMatchCert s "{0}" before ",0]]]" :=
    ⟨p, r, by cases q <;> decide, by cases q <;> decide,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel⟩
  have h := replace_of_oneMatch s "{0}" "H.out" before ",0]]]"
    (by decide) cert
  rw [h]
  cases q <;> decide +kernel

attribute [local irreducible] Tile.Construction.Family.SelectSpelling.evenTemplates
  Tile.Construction.Family.SelectSpelling.oddTemplates
      Tile.Construction.Family.SelectSpelling.stationNames
  Tile.Construction.Family.SelectSpelling.keyNames
      Tile.Construction.Family.SelectSpelling.evenPrivate
  Tile.Construction.Family.SelectSpelling.oddPrivate

theorem nativeSpell_readerStart (q : Bool) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? q (4, [1]) =
      some (Tile.Construction.Passes.Fan.Spelling.spell (.bfReaderStart q)) := by
  rw [spell_reader]
  simp only [Tile.Construction.Family.SelectSpelling.nativeSpell?, reader_template_lookup]
  simp only [Bool.false_eq_true, ↓reduceIte, out_station_lookup]
  exact congrArg some (template_reader q)

theorem labelName_readerStart_code (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfReaderStart q) =
      Tile.Construction.Family.SelectSpelling.spell side (q, (4, [1])) := by
  rw [Tile.Construction.Passes.Out.LaunchForkUniform.labelName_readerStart]
  simp only [Tile.Construction.Family.SelectSpelling.spell, nativeSpell_readerStart,
    Option.getD_some]

/-- Only the original side/parity selectors and the six faces of one LU
kind are unfolded; no rows, words or stock lists are traversed. -/
theorem nativeOutLU_faces (side : Fin 4) (q : Bool) :
    nativeOutLU side q = fun e =>
      if e = zm then some (5, [1])
      else if e = xp then some (4, [1])
      else none := by
  funext e
  rcases e with ⟨i, sg⟩
  fin_cases side <;> cases q <;> fin_cases i <;> cases sg <;> rfl

/-- Equality of the actual source launcher and installed OUT LU, including
its outgoing LN0 face and all four blank faces. -/
theorem sourceLauncher_eq_installedOutLU (side : Fin 4) (q : Bool) :
    sourceLauncher side q = installedOutLU side q := by
  unfold sourceLauncher installedOutLU
  rw [Tile.Construction.Passes.Out.LaunchForkUniform.frame_eq]
  apply congrArg (Tile.Construction.Frames.Frozen.tile
      (Tile.Construction.Passes.Fan.String.outerFrame side))
  funext e
  simp only [taggedOutLU, GlueLift.liftTile_apply, nativeOutLU_faces]
  by_cases hz : e = zm
  · subst e
    simp only [bfLauncherTile, if_true, Option.map_some]
    exact congrArg some (Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch side q)
  · by_cases hx : e = xp
    · subst e
      simp only [bfLauncherTile, if_neg hz, if_true, Option.map_some]
      exact congrArg some (labelName_readerStart_code side q)
    · simp only [bfLauncherTile, if_neg hz, if_neg hx, Option.map_none]

end Tile.Construction.Passes.Out.FanOutGateWhole

namespace Tile.Construction.Passes.Out.FanOutOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Labels.Inventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.FanOutOwner

namespace Tile.Construction.Passes.Out.FanOutEven

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Select.Select

open Tile.Construction.Labels.SelExhaustion (tab σk)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)

open Tile.Construction.Select.Fibres (StockLabel)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

end Tile.Construction.Passes.Out.FanOutEven

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Odd.AlignSourceInverse

/-- One original header lookup; the inverse below keeps arbitrary states symbolic. -/
theorem stationNames_out :
    stationNames[1]? = some "H.out" := by
  simp only [stationNames, stationStateNames]
  rw [Array.getElem?_map, Array.getElem?_append_left (by decide)]
  rfl

theorem odd_out_exact (side : Fin 4) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (oddLaunchHead ++ ("H.out" ++ ",3]]]"))) := by
  have hs : 1 < stationNames.size := by rw [stationNames_size]; omega
  have hn : stationNames[1]'hs = "H.out" := by
    have h := stationNames_out
    rw [Array.getElem?_eq_getElem hs] at h
    exact Option.some.inj h
  rw [Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch,
    odd_launch_exact side 1 hs, hn]

end Tile.Construction.Passes.Out.FanOutOddInverse

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

theorem odd_out_launch_exact (side : Fin 4) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true) =
      "c43-r1-" ++ ("BF" ++ toString side.val) ++ oddLaunchHead ++
        ",o:kH.out,3]]]" := by
  rw [Tile.Construction.Passes.Out.FanOutOddInverse.odd_out_exact]
  simp only [Tile.Construction.Odd.AlignSourceInverse.oddLaunchHead,
    oddLaunchHead, String.append_assoc] <;> rfl

theorem valid_even_spell_ne_odd_out (side : Fin 4) (l : Label)
    (ht : ∃ value, evenTemplates[l.1]? = some value)
    (hv : ∃ value, nativeSpell? false l = some value) :
    spell side (false, l) ≠ Tile.Construction.Passes.Fan.String.labelName side
        (.bfLaunch true) := by
  intro heq
  obtain ⟨⟨ar, km, template⟩, htemplate⟩ := ht
  obtain ⟨value, hvalue⟩ := hv
  obtain ⟨Q, R, hQ, hsep, htext⟩ :=
    even_template_separating_head l.1 ar km template htemplate
  subst template
  obtain ⟨R', hspell⟩ := spell_head_some false side l Q R ar km
    (by simpa only [Bool.false_eq_true, if_false] using htemplate) hQ value hvalue
  have hchars := congrArg String.toList
    (hspell.symm.trans (heq.trans (odd_out_launch_exact side)))
  simp only [String.toList_append, List.append_assoc] at hchars
  have htail : Q.toList ++ R'.toList =
      oddLaunchHead.toList ++ (",o:kH.out,3]]]" : String).toList :=
    List.append_cancel_left
      (List.append_cancel_left (List.append_cancel_left hchars))
  exact prefix_contra htail hsep.1 hsep.2

theorem even_stock_face_ne_odd_out (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock)
    (e : Direction 3) (l : Label) (hface : t e = some l) :
    spell side (false, l) ≠ Tile.Construction.Passes.Fan.String.labelName side
        (.bfLaunch true) := by
  obtain ⟨htemplate, hspell⟩ := stock_valid (Tile.Construction.Family.Select.evenData side)
    (even_stock_valid side) l ⟨t, ht, e, hface⟩
  exact valid_even_spell_ne_odd_out side l htemplate hspell

theorem even_stock_zm_ne_odd_out (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock) :
    (t Tile.Construction.Family.SelectKeyedRoute.zm).map (fun l => spell side (false, l)) ≠
      some (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)) := by
  intro h
  obtain ⟨l, hface, hspell⟩ := Option.map_eq_some_iff.mp h
  exact even_stock_face_ne_odd_out side t ht _ l hface hspell

end Tile.Construction.Passes.Out.EvenAlignExclusion

namespace Tile.Construction.Passes.Out.FanOutOddKeyed

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

/-- Unchanged symbolic Port-constructor body from the checked OddAlign private
helper. All port indices remain arbitrary. -/
theorem nonlaunch_prefix (side : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (h : p ≠ .launch) :
    (∃ rest, spell side parity key p = ("c43-r1-BF" ++ toString side.val ++ ":e") ++ rest) ∨
    (∃ rest, spell side parity key p = ("c43-r1-BF" ++ toString side.val ++ ":r") ++ rest) := by
  cases p with
  | launch => exact (h rfl).elim
  | tailEdge i =>
    left
    refine ⟨(((((((toString "dge[tail,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[tail,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[tail,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[tail," = ":edge[tail," by decide,
      show (":e" : String) ++ "dge[tail," = ":edge[tail," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | lowerEdge phase i =>
    left
    refine ⟨(((((((((toString "dge[lower,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (phaseName phase))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[lower,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[lower,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[lower," = ":edge[lower," by decide,
      show (":e" : String) ++ "dge[lower," = ":edge[lower," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | westEdge i =>
    left
    refine ⟨(((((((toString "dge[west,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[west,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[west,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[west," = ":edge[west," by decide,
      show (":e" : String) ++ "dge[west," = ":edge[west," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | headEdge i =>
    left
    refine ⟨(((((((toString "dge[head,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[head,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[head,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[head," = ":edge[head," by decide,
      show (":e" : String) ++ "dge[head," = ":edge[head," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | tailFork =>
    right
    refine ⟨(((((toString "eset-tail-fork[") ++ (toString (parityName parity))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-tail-fork["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-tail-fork["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-tail-fork[" = ":reset-tail-fork[" by decide,
      show (":r" : String) ++ "eset-tail-fork[" = ":reset-tail-fork[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetLower phase =>
    right
    refine ⟨(((((((toString "eset-lower[") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (phaseName phase))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-lower["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-lower["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-lower[" = ":reset-lower[" by decide,
      show (":r" : String) ++ "eset-lower[" = ":reset-lower[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetWestIn =>
    right
    refine ⟨(((((toString "eset-west-in[") ++ (toString (parityName parity))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-west-in["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-west-in["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-west-in[" = ":reset-west-in[" by decide,
      show (":r" : String) ++ "eset-west-in[" = ":reset-west-in[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetArrive =>
    right
    refine ⟨(((((toString "eset-arrive[") ++ (toString (parityName parity))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-arrive["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-arrive["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-arrive[" = ":reset-arrive[" by decide,
      show (":r" : String) ++ "eset-arrive[" = ":reset-arrive[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetUpper =>
    right
    refine ⟨(((((toString "eset-upper[") ++ (toString (parityName parity))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-upper["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-upper["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-upper[" = ":reset-upper[" by decide,
      show (":r" : String) ++ "eset-upper[" = ":reset-upper[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl

theorem char_append (s t : String) (i : Nat) (c : Char)
    (h : s.toList[i]? = some c) : (s ++ t).toList[i]? = some c := by
  have hi : i < s.toList.length := (List.getElem?_eq_some_iff.mp h).1
  rw [String.toList_append, List.getElem?_append_left hi]
  exact h

theorem spell_eq_out_port (side : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (h : spell side parity key p =
      Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)) : p = .launch := by
  by_contra hn
  have ha : (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)).toList[11]? =
      some 'n' := by
    rw [Tile.Construction.Passes.Out.FanOutOddInverse.odd_out_exact]
    fin_cases side <;> rfl
  rcases nonlaunch_prefix side parity key p hn with ⟨rest, hp⟩ | ⟨rest, hp⟩
  · have he : (spell side parity key p).toList[11]? = some 'e' := by
      rw [hp]
      apply char_append
      fin_cases side <;> rfl
    rw [h, ha] at he
    cases he
  · have hr : (spell side parity key p).toList[11]? = some 'r' := by
      rw [hp]
      apply char_append
      fin_cases side <;> rfl
    rw [h, ha] at hr
    cases hr

theorem keyed_out_impossible (side : Fin 4) (i : Index) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (sourceTile side i) zm ≠
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)
        (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true))) := by
  intro h
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Odd.AlignInventory.frame_zm]
      at h
  change ((sourceTile side i) zm).map (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) =
    (some (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true))).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)) at h
  have hsource := Option.map_injective
    (Tile.Construction.Frames.Frozen.label_injective
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hsource
  have hport := spell_eq_out_port side i.parity i.key p he
  subst p
  have hdir := sourceFaces_portFace i.role zm .launch hp
  exact (show zm ≠ zp from by decide) hdir

end Tile.Construction.Passes.Out.FanOutOddKeyed

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

/-- Physical ownership is a derived intermediate of the whole-U* theorem. -/
theorem odd_owned_inv (side : Fin 4) (t : PhysicalTile 3 String)
    (own : t ∈ (Tile.Construction.Family.Select.physicalFamily side).stock)
    (face : t zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Fan.String.outerFrame side)
      (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)))) :
    t = Tile.Construction.Passes.Fan.OutGateString.installedOutLU side true := by
  have hframe : Tile.Construction.Passes.Fan.String.outerFrame side =
      Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
    fin_cases side <;> rfl
  rw [hframe] at face
  rcases Tile.Construction.Native.SelectClassifier.physical_source_inv side t own with
      ⟨odd, source, hsource, rfl⟩ | ⟨i, rfl⟩
  · cases odd with
    | false =>
        exfalso
        change source ∈ (Tile.Construction.Family.Select.evenData side).stock at hsource
        change Tile.Construction.Native.SelectClassifier.renderSelect side false source
          Tile.Construction.Family.SelectKeyedRoute.zm = _ at face
        unfold Tile.Construction.Native.SelectClassifier.renderSelect at face
        rw [Tile.Construction.Frames.Frozen.tile_apply,
            Tile.Construction.Odd.AlignInventory.frame_zm,
          GlueLift.liftTile_apply] at face
        change ((source zm).map
            (fun l => Tile.Construction.Family.SelectSpelling.spell side (false, l))).map
              (Tile.Construction.Frames.Frozen.label
                  (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) =
          (some (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true))).map
            (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
                side)) at face
        have h := Option.map_injective
          (Tile.Construction.Frames.Frozen.label_injective
              (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) face
        exact EvenAlignExclusion.even_stock_zm_ne_odd_out side source hsource h
    | true =>
        exact odd_out_rendered_inv side source hsource face
  · exact (Tile.Construction.Passes.Out.FanOutOddKeyed.keyed_out_impossible side i face).elim

end Tile.Construction.Passes.Out.FanOutOddInverse

namespace Tile.Construction.Passes.Out.FanOutWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The requested whole-U* inverse. The actual receiver and actual incoming
-z face are retained; source ownership and parity are derived internally. -/
theorem star_launcher_receiver (side : Fin 4) (q : Bool)
    (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Fan.String.outerFrame side)
      (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q)))) :
    u = Tile.Construction.Passes.Fan.OutGateString.installedOutLU side q := by
  have own := Tile.Construction.Passes.Out.FanOutOwner.star_owning side q u stock face
  cases q with
  | false => exact Tile.Construction.Passes.Out.FanOutEven.even_owned_inv side u own face
  | true => exact Tile.Construction.Passes.Out.FanOutOddInverse.odd_owned_inv side u own face

/-- A positive contact on the gate's actual output fixes the entire actual
child. This remains a physical seam theorem, not raw registration. -/
theorem gate_output_receiver (side : Fin 4) (p : Bool)
    (bay : Tile.Construction.Passes.Fan.Core.Bay) (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Fan.OutGateString.installedGate side p bay) u zp) :
    u = Tile.Construction.Passes.Fan.OutGateString.installedOutLU side (!p) := by
  obtain ⟨L, hgate, hu⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  have hout : Tile.Construction.Passes.Fan.OutGateString.installedGate side p bay zp =
      some (launchLabel side (!p)) :=
    (Tile.Construction.Passes.Fan.OutGateString.gate_launcher_string_bond side p bay).trans
      (Tile.Construction.Passes.Fan.OutGateString.sourceLauncher_zm_code side (!p))
  have hL : L = launchLabel side (!p) :=
    Option.some.inj (hgate.symm.trans hout)
  change u Tile.Checker.TreeStock.zm = some L at hu
  apply star_launcher_receiver side (!p) u stock
  change u zm = some (launchLabel side (!p))
  simpa only [hL] using hu

end Tile.Construction.Passes.Out.FanOutWhole



end

-- source: Tile.Construction.Passes.Fan.GateRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.GateRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem gate_index (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (r : Dispatch.Occurrence) (source : r.source=.fanGate root live bay) : r.index.val=0 := by
  have h:=r.index.isLt
  simp only [source,Dispatch.SourcePiece.moves,List.length_singleton] at h
  omega

theorem gate_move (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (r : Dispatch.Occurrence) (source : r.source=.fanGate root live bay) :
    r.localMove=(pos (-1) 18 (bayZ bay),Tile.Construction.Passes.Fan.OutGateString.installedGate
        root.side root.fanParity bay) := by
  simp only [Dispatch.Occurrence.localMove,source,Dispatch.SourcePiece.moves,
    gate_index root live bay r source,List.getElem_cons_zero]
  rfl

theorem gate_frame (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (r : Dispatch.Occurrence) (source : r.source=.fanGate root live bay) :
        r.frame=root.fanFrame := by
  simp only [Dispatch.Occurrence.frame,source,Dispatch.SourcePiece.frame]

theorem gate_predecessor (root : Dispatch.Root) (live : root.fanFinalState=.done)
    (bay : Bay)
    (r : Dispatch.Occurrence) (source : r.source=.fanGate root live bay) :
    r.predecessorLocal=pos (-1) 18 (bayZ bay-1) := by
  simp only [Dispatch.Occurrence.predecessorLocal,gate_index root live bay r source,
    dite_true,source,Dispatch.SourcePiece.producer]

theorem gate_face_direction (side : Fin 4) (p : Bool) (bay : Bay)
    (e : Direction 3) (label : String)
    (face : Tile.Construction.Passes.Fan.OutGateString.installedGate side p bay e=some label) :
        e=zm ∨ e=zp := by
  rcases e with ⟨axis,sign⟩
  fin_cases side <;> fin_cases axis <;> cases sign
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | (change none=some label at face;cases
                                                              face)

/-- Only the original source table's state-count fields are exposed.
No station rows, stock or arbitrary controls are enumerated. -/
theorem row_one_mem (side : Fin 4) (odd b : Bool) :
    (cbpData side odd).rowOf 1 b false∈(cbpData side odd).rows := by
  cases odd with
  | false =>
    exact (Tile.Construction.Passes.Cbp.StationLinks.even_wf side).rowOf_mem 1
      (by fin_cases side <;> decide +kernel) b false
  | true =>
    exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).rowOf_mem 1
      (by fin_cases side <;> decide +kernel) b false

theorem outer_zm (side : Fin 4) :
    Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)
        zm=zm := by
  fin_cases side <;> rfl

theorem outer_zp (side : Fin 4) :
    Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)
        zp=zp := by
  fin_cases side <;> rfl

theorem native_lu (side : Fin 4) (odd : Bool) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l=>Tile.Construction.Family.SelectSpelling.spell side (odd,l))
        ((cbpData side odd).luTile 1))=Tile.Construction.Passes.Fan.OutGateString.installedOutLU
            side odd := by
  unfold Tile.Construction.Passes.Fan.OutGateString.installedOutLU
      Tile.Construction.Passes.Fan.OutGateString.taggedOutLU
  apply congrArg (Tile.Construction.Frames.Frozen.tile
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side))
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map]
  cases odd <;> rfl

theorem out_target (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (r : Dispatch.Occurrence) (source : r.source=.fanGate root live bay) (ref : EntryRef) :
    ∃after : Occurrence,Dispatch.OutgoingJoin r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=root.bayFrame bay ∧
      after.localMove=(pos (-1) 1 1,Tile.Construction.Passes.Fan.OutGateString.installedOutLU
          root.side (!root.fanParity)) ∧
      after.predecessorLocal=pos (-1) 1 0 := by
  let word:=root.bayWord bay r.parent
  have positive : 0<word.bits.length := by
    rw [show word.bits=(root.bayWord bay r.parent).bits from rfl,
        Tile.Construction.Transport.BayWord.bayWord_bits]
    exact Nat.zero_lt_succ _
  let column : Fin word.bits.length:=⟨0,positive⟩
  let row:=(cbpData root.side (!root.fanParity)).rowOf 1 (word.bits[0]'positive) false
  let trace : OutColumn root.side (!root.fanParity) word.bits column:=
    {writtenPrefix:=[],state:=1,path:=Tile.Construction.Select.PrefixEffect.OutputPath.nil 1,
      row:=row,row_mem:=row_one_mem _ _ _,source_eq:=rfl,read_eq:=rfl}
  obtain ⟨rest,slots⟩:=List.head?_eq_some_iff.mp
    (Tile.Construction.Return.KeyedReturnLinks.slots_head root.side (!root.fanParity) row.b row.bp)
  let piece : SourcePiece:=.outStation word root.side (!root.fanParity) column trace
  have length : 0<(piece.moves (root.bayFrame bay).turn).length := by
    simp only [piece,SourcePiece.moves,List.length_map]
    rw [slots]
    exact Nat.zero_lt_succ _
  let after : Occurrence:=⟨ref,r.ref,piece,root.bayFrame bay,by
      change root.fanFrame.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side
      rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn,
          Tile.Construction.Passes.Out.LaunchForkUniform.frame_eq],
    List.ne_nil_of_length_pos positive,⟨0,length⟩,none,by
      change false=(((cbpData root.side (!root.fanParity)).slots row.b row.bp).take 1).any
        (fun slot=>decide (slot.2.2=Tile.Construction.Select.Select.Mode.choice))
      rw [slots];rfl⟩
  have move :
      after.localMove=(pos (-1) 1 1,Tile.Construction.Passes.Fan.OutGateString.installedOutLU
      root.side (!root.fanParity)) := by
    have head : (piece.moves (root.bayFrame bay).turn).head?=some
        (pos (-1) 1 1,Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side
            (!root.fanParity)) := by
      simp only [piece,SourcePiece.moves,List.head?_map]
      rw [slots]
      simp only [List.head?_cons,Option.map_some]
      apply congrArg some
      simp only [Prod.fst,Prod.snd,column,Tile.Construction.Tower.PredCell.cbpStationOrigin_zero]
      apply Prod.ext
      · funext axis;fin_cases axis <;> rfl
      · rw [Tile.Construction.Odd.InitialDispatchReification.cbp_tile_lu]
        exact native_lu root.side (!root.fanParity)
    have get : (piece.moves (root.bayFrame bay).turn)[0]?=some
        (pos (-1) 1 1,Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side
            (!root.fanParity)) := by
      simpa only [List.head?_eq_getElem?] using head
    rw [List.getElem?_eq_getElem length] at get
    exact Option.some.inj get
  refine ⟨after,?_,rfl,rfl,rfl,rfl,move,?_⟩
  · change Dispatch.OutgoingJoin r after
    simp only [Dispatch.OutgoingJoin,source]
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    change after.localMove.2=Dispatch.fanTile root.side (bfLauncherTile (!root.fanParity))
    rw [move]
    exact (Tile.Construction.Passes.Out.FanOutGateWhole.sourceLauncher_eq_installedOutLU root.side
        (!root.fanParity)).symm
  · change (if h : (0 : Nat)=0 then piece.producer else _)=_
    rw [dif_pos rfl]
    change Position.translate (cbpStationOrigin root.side (!root.fanParity) word.bits.length 0)
        (pos (-1) 1 0)=_
    rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_zero]
    funext axis;fin_cases axis <;> rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Every original FAN gate fixes the actual OUT entry, full source word
and fork anchor. The gate's occupied predecessor blocks its input. -/
theorem raw_fan_gate_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source=.dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (source : r.source=.fanGate root live bay) :
    ∃after : Occurrence,Dispatch.OutgoingSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have move:=gate_move root live bay r source
  have frame:=gate_frame root live bay r source
  have tile : r.tile=Tile.Construction.Passes.Fan.OutGateString.installedGate root.side
      root.fanParity bay:=congrArg Prod.snd move
  obtain ⟨label,parentFace,childFace⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _
      positive
  have face : Tile.Construction.Passes.Fan.OutGateString.installedGate root.side root.fanParity bay
      e=some label:=
    tile ▸ parentFace
  have forward : e=zp := by
    rcases gate_face_direction root.side root.fanParity bay e label face with back | top
    · exfalso
      apply fresh
      have old:=Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.dispatch r : AuthSource code hcode hseed)
      have pred : nbr r.position zm=r.predecessorPosition := by
        change nbr (r.frame.place r.localMove.1) zm=r.frame.place r.predecessorLocal
        rw [move,gate_predecessor root live bay r source]
        have rz : (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn) zm=zm := by
          rw [frame,Tile.Construction.Passes.Fan.Links.fanFrame_turn]
          exact outer_zm root.side
        rw [←rz,Tile.Construction.Return.KeyedReturnContact.place_nbr]
        congr 1
        funext axis
        fin_cases axis <;> simp [nbr,Position.translate_apply,pos,zm,Direction.step,
          AxisSign.coefficient,Pi.single_apply] <;> omega
      rw [position,back,pred]
      exact old
    · exact top
  have childTile :
      (history.placement c).tile=Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side
      (!root.fanParity) := by
    apply Tile.Construction.Passes.Out.FanOutWhole.gate_output_receiver root.side root.fanParity bay
        _ stock
    rwa [tile,forward] at positive
  obtain ⟨after,graph,href,hpar,hnone,afterFrame,afterMove,afterPred⟩:=
    out_target root live bay r source (.birth (history.rank c))
  have edge : nbr r.position zp=after.position := by
    change nbr (r.frame.place r.localMove.1) zp=after.frame.place after.localMove.1
    rw [move,frame,afterMove,afterFrame]
    have rz : (Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn) zp=zp := by
      rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn]
      exact outer_zp root.side
    rw [←rz,Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change root.fanFrame.place (nbr (pos (-1) 18 (bayZ bay)) zp)=
      (root.fanFrame.shift (pos 0 17 (bayZ bay))).place (pos (-1) 1 1)
    rw [Tile.Construction.Tower.PredCell.shift_place]
    congr 1
    funext axis
    fin_cases axis <;> simp [nbr,Position.translate_apply,pos,zp,Direction.step,
      AxisSign.coefficient,Pi.single_apply] <;> omega
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [afterFrame,afterPred,move,frame]
    change (root.fanFrame.shift (pos 0 17 (bayZ bay))).place (pos (-1) 1 0)=_
    rw [Tile.Construction.Tower.PredCell.shift_place]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate_apply,pos]
  have input : after.inputFace=zm := by
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal)=_
    rw [afterMove,afterPred]
    have eq : Tile.Construction.Select.Select.routeDirection (pos (-1) 1 1) (pos (-1) 1 0)=zm:=by
        decide +kernel
    rw [eq,afterFrame]
    change (Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn) zm=zm
    rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn]
    exact outer_zm root.side
  have nodeTile : (history.placement c).tile=after.tile:=
    childTile.trans (congrArg Prod.snd afterMove).symm
  have actualEdge : nbr r.position e=after.position := by rw [forward];exact edge
  refine ⟨after,⟨graph,hpar,predecessor.symm,?_,?_⟩,href,hpar,hnone,
    Prod.ext (position.trans actualEdge) nodeTile⟩
  · rw [input,←edge]
    exact nbr_nbr_opposite _ zp
  · refine ⟨label,?_,?_⟩
    · rw [input,←nodeTile]
      rw [forward] at childFace
      exact childFace
    · rw [input]
      change r.tile zp=some label
      rwa [forward] at parentFace

/-- Complete original FAN-gate admission with no caller receiver, input,
row, word or handoff hypothesis. -/
theorem raw_fan_gate_admitted_proof (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source=.dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (source : r.source=.fanGate root live bay) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hpar,none,node⟩:=raw_fan_gate_node T c hc a ha parent r registered
      root live bay source
  have bound:=(prevOf T c hc a ha).choice_bound
  rw [registered] at bound
  exact s3_lift raw c a ha (prevOf T c hc) parent r after registered bound.1 successor.graph href
      hpar none
    successor.position successor.adjacent successor.port node.symm

end

end Tile.Construction.Passes.Fan.GateRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.GateRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source=.dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (source : r.source=.fanGate root live bay),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Passes.Fan.GateRegistration.raw_fan_gate_admitted_proof
end
