-- Prove2me | solution 1 for Tile.Construction.Select.TakeUnique.take_role_eq
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T23:42:35.270888+00:00
-- url     : https://prove2.me/submissions/a8cc543d-5dae-428d-b491-8290f607c5c3

import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Definitions.hex_c9.hex_fd.Def_Tile_Construction_Select_Take
import Definitions.hex_93.hex_77.Def_Tile_Construction_Select_Station
import Theorems.hex_f6.hex_98.Thm_Tile_Construction_Transport_SenderCommit_take_commit
import Definitions.hex_6a.hex_b2.Def_Tile_Construction_Intake_SourceSelection_grp
import Theorems.hex_64.hex_96.Thm_Tile_Construction_Take_PrimeRecognition_prefixEffectFact_even
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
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
import Mathlib.Tactic.Ring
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
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.String.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Std.Data.String.ToNat
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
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
import Batteries.Data.Fin.Lemmas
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
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.SDiff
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem signedStep_injective (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint ab cd hab)⟩

theorem notMem_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs) {e : Pt}
    (h : PointOff e bs) : e ∉ L := by
  intro he
  obtain ⟨bx, hbx, hin⟩ := hc e he
  exact h bx hbx hin

theorem nodup_append_single {L : List Pt} {e : Pt} (hL : L.Nodup) (he : e ∉ L) :
    (L ++ [e]).Nodup := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.nodup_cons] at hL ⊢
    simp only [List.mem_cons, not_or] at he
    refine ⟨?_, ih hL.2 he.2⟩
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hL.1, fun h => he.1 h.symm⟩

/-- **A polyline has no repeated cell** if its segment boxes are pairwise apart and its first
corner lies in none of them. -/
theorem nodup_polyline {a : Pt} {rest : List Pt} (h : (segPairs a rest).Pairwise SegmentApart)
    (ha : PointOff a ((segPairs a rest).map (fun ab => (firstStep ab.1 ab.2, ab.2)))) :
    (polyline (a :: rest)).Nodup := by
  simp only [polyline]
  refine List.nodup_cons.mpr ⟨notMem_of_covers (covers_polyFrom a rest) ha, ?_⟩
  rw [polyFrom_eq_flatMap]
  exact pairSegments_nodup _ h

end Tile.Geometry.Segments



end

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

-- source: Tile.Construction.Passes.Out.CarriedWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

end Scan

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

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

end ScanO

end Tile.Construction.Passes.Out.CarriedWord



end

-- source: Tile.Construction.Select.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Select.Sites

open Tile.Geometry Tile.ATAM Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Race.Generated (pos)

theorem siteBit_strictMono (n w : ℕ) : StrictMono (siteBit n w) := by
  intro j k hjk
  unfold siteBit
  have h1 : j / n ≤ k / n := Nat.div_le_div_right hjk.le
  have h2 : j / (4 * n) ≤ k / (4 * n) := Nat.div_le_div_right hjk.le
  omega

variable {T : Type*} {code : CanonicalTargetCode 2}

end Tile.Construction.Select.Sites

namespace Tile.Construction.Select.Sites

end Tile.Construction.Select.Sites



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

-- source: Tile.Construction.Select.Station
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFStation

open Tile.Geometry

open Tile.Geometry.Segments (Pt polyline polyFrom segPairs pieceBoxes InBox Covers covers_polyline nodup_polyline)

open Tile.Checker.TreeStock (tripleKey)

/-- **The installed shapes are the rule**: the cells are the corner polyline, the modes are
`modeRule`. The one comparison with the installed literal shapes. -/
theorem station_rule (odd b bp : Bool) :
    (((stock odd).slots b bp).map Prod.fst).map tripleKey = polyline (stationCorners odd b bp) ∧
      ((stock odd).slots b bp).map (fun s => s.2.2) = modeRule odd b bp := by
  cases odd <;> cases b <;> cases bp <;> exact ⟨rfl, by decide +kernel⟩

/-- **No shape repeats a cell**: the half-open segment boxes are pairwise apart and the first
corner lies in none of them. -/
theorem station_nodup (odd b bp : Bool) : (polyline (stationCorners odd b bp)).Nodup := by
  cases odd <;> cases b <;> cases bp <;>
    exact nodup_polyline (by decide +kernel) (by decide +kernel)

theorem geomBox_sound {bx : Pt × Pt} {q : Pt} (hq : InBox bx.1 bx.2 q)
    (h : geomBox bx = true) : geomPt q = true := by
  obtain ⟨⟨ax, ay, az⟩, ⟨bvx, bvy, bvz⟩⟩ := bx
  obtain ⟨qx, qy, qz⟩ := q
  simp only [InBox] at hq
  simp only [geomBox, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  simp only [geomPt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Prod.mk.injEq]
  omega

/-- **Every cell of a shape passes the extent test**: so does every segment box. -/
theorem station_geom (odd b bp : Bool) :
    ∀ q ∈ polyline (stationCorners odd b bp), geomPt q = true := by
  have hb : ∀ bx ∈ pieceBoxes (stationCorners odd b bp), geomBox bx = true := by
    apply List.all_eq_true.mp
    cases odd <;> cases b <;> cases bp <;> decide +kernel
  intro q hq
  obtain ⟨bx, hbx, hin⟩ := covers_polyline _ q hq
  exact geomBox_sound hin (hb bx hbx)

/-- Neither exit cell lies on a shape (it fails the extent test). -/
theorem exit_not_mem (odd b bp final : Bool) :
    tripleKey (Data.exitPos final) ∉ polyline (stationCorners odd b bp) := by
  intro h
  have hg := station_geom odd b bp _ h
  cases final <;> revert hg <;> decide

/-- No shape repeats a cell, and the exit cell is not on it (`Data.WF.nodup`). -/
theorem data_nodup (odd : Bool) : ∀ b bp final : Bool,
    ((((stock odd).slots b bp).map Prod.fst) ++ [Data.exitPos final]).Nodup := by
  intro b bp final
  apply List.Nodup.of_map tripleKey
  rw [List.map_append, List.map_cons, List.map_nil, (station_rule odd b bp).1]
  exact Tile.Geometry.Segments.nodup_append_single (station_nodup odd b bp)
    (exit_not_mem odd b bp final)

end Tile.Construction.Select.Select.BFStation



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- No shape repeats a cell and no exit cell lies on a shape: the shapes are corner polylines
(`BFStation.station_rule`, `BFStation.data_nodup`). -/
theorem data_nodup : ∀ b bp final : Bool,
    (((data.slots b bp).map Prod.fst) ++ [exitPos final]).Nodup :=
  BFStation.data_nodup false

end Tile.Construction.Select.Select.BF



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

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

end Tile.Construction.Family.Select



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

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

theorem semTakeB_spec (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ Tile.Construction.Take.Prime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,Tile.Construction.Take.Prime.SemTake]

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : Tile.Construction.Native.CommonSelectSourceDecoder.StateName)
    (hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧
        Tile.Construction.Take.Prime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_nodup polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

theorem toPt_pos (x y z : ℤ) : toPt (pos x y z) = (x, y, z) := by
  simp [toPt, pos]

theorem toPt_inj {p q : Position 3} (h : toPt p = toPt q) : p = q := by
  simp only [toPt, Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end Tile.Construction.Select.SlotGeometry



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

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

/-- The station polyline begins with the reader points (a computation on the corners only). -/
theorem reader_take (b bp : Bool) :
    (Tile.Geometry.Segments.polyline (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners false
        b bp)).take 10 =
      readerPts b := by
  cases b <;> cases bp <;> decide

/-- Slot `j < 10` of an even shape sits at reader point `j`
(`Tile.Construction.Select.SlotGeometry.even_points`). -/
theorem slot_pt (i : Fin 4) (b bp : Bool) (j : ℕ) (hj : j < 10) :
    (((Tile.Construction.Family.Select.evenData i).slots b bp)[j]?).map
        (fun z => Tile.Construction.Passes.Cbp.Level.toPt z.1) =
      (readerPts b)[j]? := by
  rw [Tile.Construction.Family.Select.evenData_slots i, ← List.getElem?_map,
      Tile.Construction.Select.SlotGeometry.even_points,
    ← reader_take b bp, List.getElem?_take_of_lt hj]

/-- A slot position below index `10`, from the reader points. -/
theorem slot_any (i : Fin 4) (b bp : Bool) (j : ℕ) (hj : j < 10) (x y w : ℤ)
    (h : (readerPts b)[j]? = some (x, y, w)) :
    (((Tile.Construction.Family.Select.evenData i).slots b bp)[j]?).any
        (fun z => decide (z.1 = pos x y w)) =
      true := by
  have h1 := slot_pt i b bp j hj
  rw [h] at h1
  cases hz : ((Tile.Construction.Family.Select.evenData i).slots b bp)[j]? with
  | none => rw [hz] at h1; simp at h1
  | some z =>
      rw [hz] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      have hz1 : z.1 = pos x y w :=
        Tile.Construction.Select.SlotGeometry.toPt_inj (h1.trans
            (Tile.Construction.Select.SlotGeometry.toPt_pos x y w).symm)
      simp [hz1]

/-- The commit slot `8` of a read-zero shape: the installed choice slot
(`Tile.Construction.Native.SelectClassifier.even_commit_getElem`). -/
theorem commit_slot (i : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).any (fun z =>
      decide (z.1 = pos 0 (-1) 0) &&
        decide (z.2.1 = Tile.Construction.Native.SelectClassifier.commitKind i false bp)) =
            true := by
  rw [Tile.Construction.Native.SelectClassifier.even_commit_getElem i bp]
  simp

/-- The commit, its parents, the fork and the read-one choice: the commit slot is the installed
choice slot `8` (`Tile.Construction.Native.SelectClassifier.even_commit_getElem`), the other cells
are reader points of the station corners. -/
theorem commitAll_eq (i : Fin 4) : commitAll i (Tile.Construction.Family.Select.evenData i) =
    true := by
  have h8 := commit_slot i
  unfold commitAll
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_assoc]
  refine ⟨h8 false, slot_any i false false 7 (by omega) 1 (-1) 0 rfl,
    slot_any i false false 9 (by omega) 0 (-1) 1 rfl,
    h8 true, slot_any i false true 7 (by omega) 1 (-1) 0 rfl,
    slot_any i false true 9 (by omega) 0 (-1) 1 rfl, ?_,
    slot_any i true false 5 (by omega) 2 2 0 rfl, slot_any i true true 5 (by omega) 2 2 0 rfl⟩
  intro bb _
  cases hb : bb.1
  · exact slot_any i false bb.2 4 (by omega) 2 1 0 rfl
  · exact slot_any i true bb.2 4 (by omega) 2 1 0 rfl

end Tile.Construction.Select.ShapeFacts



end

-- source: Tile.Construction.Select.ShapeIdx
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

open Tile.Construction.Select.ShapeFacts (shapes boundary after cls recvOK recvAll launchAll commitAll)

/-- The commit layout of the read-zero shapes, the fork and the read-one choice. -/
theorem commit_pos (i : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).map Prod.fst =
        some (pos 0 (-1) 0) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).map (fun z => z.2.1) =
      some (Tile.Construction.Native.SelectClassifier.commitKind i false bp) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[7]?).map Prod.fst =
        some (pos 1 (-1) 0) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[9]?).map Prod.fst =
        some (pos 0 (-1) 1) := by
  have h := Tile.Construction.Select.ShapeFacts.commitAll_eq i
  unfold commitAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1 bp (by cases bp <;> simp)
  obtain ⟨⟨a, b⟩, c⟩ := h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · cases hz8 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[8]? <;>
    cases hz7 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[7]? <;>
    cases hz9 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[9]? <;>
    simp_all

end Tile.Construction.Select.ShapeIdx



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

/-- A prefix of a concatenation is a prefix of the first part, or extends it. -/
theorem prefix_append_cases {l l₁ l₂ : List Bool} (h : l <+: l₁ ++ l₂) :
    (∃ k, k ≤ l₁.length ∧ l = l₁.take k) ∨ ∃ l', l = l₁ ++ l' ∧ l' <+: l₂ := by
  by_cases hle : l.length ≤ l₁.length
  · left
    refine ⟨l.length, hle, ?_⟩
    have h1 : l <+: l₁ := List.prefix_of_prefix_length_le h (List.prefix_append l₁ l₂) hle
    exact List.prefix_iff_eq_take.mp h1
  · right
    have h1 : l₁ <+: l :=
      List.prefix_of_prefix_length_le (List.prefix_append l₁ l₂) h (by omega)
    obtain ⟨l', rfl⟩ := h1
    refine ⟨l', rfl, ?_⟩
    obtain ⟨r, hr⟩ := h
    rw [List.append_assoc] at hr
    exact ⟨r, List.append_cancel_left hr⟩

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem effectPath_of_outputPath {D : Data} (edge : Nat → Bool → Bool → Nat → Bool)
    {s t : Nat} {input out : List Bool} (h : OutputPath D s input out t) :
    ∃ events, EffectPath D edge s input out events t := by
  induction h with
  | nil s => exact ⟨[],.nil s⟩
  | cons s b bs out t r hr hs hb hk h ih =>
    obtain ⟨events,he⟩ := ih
    exact ⟨edge s b r.bp r.t :: events,.cons s b bs out events t r hr hs hb hk he⟩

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

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.PrefixEffect

/-- A true edge annotation exposes the actual two entries of the shared
source-name array together with both bit fields. -/
theorem namedTake_names (s t : Nat) (b bp : Bool) (h : namedTakeB s b bp t = true) :
    ∃ a z : StateName, Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a ∧
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z ∧
      b = false ∧ bp = true ∧ Tile.Construction.Take.Prime.SemTake a z := by
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? with
  | none => simp [namedTakeB,hs] at h
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | none => simp [namedTakeB,hs,ht] at h
    | some z => exact ⟨a,z,rfl,rfl,(namedTakeB_spec s t b bp a z hs ht).mp h⟩

/-- The semantic TAKE guard is a live, still untaken y/f flag and the
TAKE action. The installed written bit does not define this guard. -/
theorem semanticTake_spec (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) :
    semanticTake g s a = true ↔ g.2.1 = true ∧ g.2.2.2 = false ∧ a = .take ∧
      ∃ m em t, s = .flag m em t ∧ (m = .y ∨ m = .f) := by
  cases s with
  | flag m em t => cases m <;> cases a <;> simp [semanticTake,isTake,and_assoc]
  | _ => cases a <;> simp [semanticTake,isTake]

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

/-- The representative-state check lifts back to the actual semantic state,
retaining its ordinal and its successor signature. -/
theorem step_of_canon (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) (canon (sig q)) s =
        some (s',q')) :
    ∃ r, Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',r) ∧
        sig r = sig q' := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z,r⟩,hr,he⟩ := Option.map_eq_some_iff.mp hh
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,hsig⟩ := he
  exact ⟨r,hr,hsig⟩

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

/-- An arbitrary actual body/E prefix determines a legal sequence of
semantic symbol steps and a final cut, retaining both complete histories. -/
theorem body_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Tile.Construction.Passes.Out.CarriedWord.Sym) (p : Ph)
        (q : Tile.Construction.Passes.Out.CarriedWord.SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body →
      body.foldl phStep p = phFin → lookupCode ct (p,sig q) = some c →
      ∀ (input out events : List Bool) (t : Nat),
        input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF →
        EffectPath D namedTakeB c input out events t →
        SemanticPrefix q (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) input out
            events := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hfin hc input out events t hpre hpath
    have hp : p = phFin := hfin
    subst p
    have hpre' : input <+: encF Tile.Construction.Passes.Out.CarriedWord.Sym.E := by simpa only [List.nil_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using hpre
    have hi := List.prefix_iff_eq_take.mp hpre'
    have hk := hpre'.length_le
    have hpath' :
        EffectPath D namedTakeB c ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take
        input.length)
        out events t := by rw [← hi]; exact hpath
    obtain ⟨ho,he⟩ := hFact.terminal_reverse ((phFin,sig q),c)
      (mem_of_lookupCode hc) rfl input.length hk t out events hpath'
    rw [hi,ho,he]
    exact .terminal q input.length hk
  | cons s body ih =>
    intro p q c halpha hph hfin hc input out events t hpre hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    have hpre' : input <+: encF s ++
        (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
      simpa only [List.cons_append,List.flatMap_cons] using hpre
    rcases Tile.Construction.Select.WordTrace.prefix_append_cases hpre' with
        ⟨k,hk,hi⟩ | ⟨rest,hi,hrest⟩
    · subst input
      obtain ⟨a,s',q',hstep,ho,he,_⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 k hk t out events hpath
      obtain ⟨qnext,hactual,_⟩ := step_of_canon q s a s' q' hstep
      rw [ho,he]
      exact .cut q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext k hk
          hactual
    · subst input
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ :=
        effectPath_split (encF s) rest c t out events hpath
      have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) o₁ e₁ u := by
        simpa only [List.take_length] using h₁
      obtain ⟨a,s',q',hstep,ho₁,he₁,hcode⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u o₁ e₁ h₁'
      obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q' hstep
      have hnext : lookupCode ct (phStep p s,sig qnext) = some u := by
        rw [hsig]
        exact hcode rfl
      have hout : o₁ = encF s' := by
        simpa only [← step_encoding_length q s s' a qnext hactual,List.take_length] using ho₁
      have htail := ih (phStep p s) qnext u
        (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hfin hnext
        rest o₂ e₂ t hrest h₂
      rw [ho,he,hout,he₁]
      exact .next q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext rest o₂
          e₂ hactual htail

/-- Header authenticity and the local body correspondence apply to every
actual H.sel history; no chosen pass schedule or completion is required. -/
theorem hsel_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) (body : List Tile.Construction.Passes.Out.CarriedWord.Sym)
    (halpha : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (input out events : List Bool) (t : Nat)
    (hpre : input <+: true :: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF)
    (hpath : EffectPath D namedTakeB start input out events t) :
    HselSemanticPrefix body input out events := by
  cases input with
  | nil => cases hpath; exact .empty
  | cons b input =>
    obtain ⟨suffix,hfull⟩ := hpre
    have hb : b = true := (List.cons.inj hfull).1
    have hinput : input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF :=
      ⟨suffix,(List.cons.inj hfull).2⟩
    subst b
    cases hpath with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      have hhead : EffectPath D namedTakeB start [true] [r.bp]
          [namedTakeB start true r.bp r.t] r.t :=
        .cons start true [] [] [] r.t r hr hs hb hk (.nil r.t)
      obtain ⟨ho,he,hcode⟩ := hFact.header_reverse r.t [r.bp]
        [namedTakeB start true r.bp r.t] hhead
      have hw : r.bp = true := (List.cons.inj ho).1
      have hev : namedTakeB start true r.bp r.t = false := (List.cons.inj he).1
      have hbody := body_prefix_effect D ct start hFact body ph0 Data.q0 r.t
        halpha hph hfin hcode input out events t hinput hrest
      rw [hev,hw]
      exact .header input out events hbody

theorem encF_length_ne_five (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : (encF s).length ≠
    5 := by
  cases s <;> simp [encF,enc]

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

theorem SemanticTakePrefix.last {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {word : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticTakePrefix q word input out events) :
    events.getLast? = some true := by
  induction h with
  | here q s rest a s' q' hk step ht =>
    exact (expectedEvents_last_true _ _ _ 5).mpr ⟨rfl,ht⟩
  | next q s rest a s' q' input out events step tail ih =>
    simp only [List.getLast?_append,ih,Option.some_or]

/-- A true last event localizes the legal semantic derivation to one fifth
flag-bit cut. A full six/twelve-bit symbol or E cannot be that last cut. -/
theorem semantic_take_of_last {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {word : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticPrefix q word input out events) :
    events.getLast? = some true → SemanticTakePrefix q word input out events := by
  induction h with
  | cut q s rest a s' q' k hk step =>
    intro hl
    obtain ⟨rfl,ht⟩ := (expectedEvents_last_true _ _ _ k).mp hl
    exact .here q s rest a s' q' hk step ht
  | next q s rest a s' q' input out events step tail ih =>
    intro hl
    cases he : events.getLast? with
    | none =>
      have hnil : events = [] := List.getLast?_eq_none_iff.mp he
      subst events
      simp only [List.append_nil] at hl
      exact False.elim (encF_length_ne_five s ((expectedEvents_last_true _ _ _ _).mp hl).1)
    | some b =>
      have hb : b = true := by
          simpa only [List.getLast?_append,he,Option.some_or,Option.some.injEq] using hl
      subst b
      exact .next q s rest a s' q' input out events step (ih he)
  | terminal q k hk =>
    intro hl
    by_cases hz : k = 0 <;> simp only [List.getLast?_replicate,hz,if_true,if_false]
                                at hl <;> cases hl

theorem last_false_cons_iff (events : List Bool) :
    (false :: events).getLast? = some true ↔ events.getLast? = some true := by
  cases he : events.getLast? with
  | none =>
    simp only [List.getLast?_cons,he,Option.getD_none,Option.some.injEq,Bool.false_eq_true,
        iff_false]
    constructor <;> intro h <;> cases h
  | some b => cases b <;> simp only [List.getLast?_cons,he,Option.getD_some,Option.some.injEq]

theorem HselTakePrefix.last {body : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool}
    (h : HselTakePrefix body input out events) : events.getLast? = some true := by
  cases h with
  | header input out events tail => exact (last_false_cons_iff events).mpr tail.last

theorem hsel_take_of_last {body : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool}
    (h : HselSemanticPrefix body input out events) (hl : events.getLast? = some true) :
    HselTakePrefix body input out events := by
  cases h with
  | empty => cases hl
  | header input out events tail =>
    exact .header input out events (semantic_take_of_last tail ((last_false_cons_iff events).mp hl))

/-- Canonical source semantics for any actual prefix, at the source index
of the physical side. The installed tables supply the entire Fact premise. -/
theorem encodes_prefix_effect (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    (input out events : List Bool) (t : Nat) (hpre : input <+: v)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 input out events t) :
    ∃ dig cb probe,
      Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe) ∧
      (∀ x ∈ cb, x.length = W) ∧ v = Tile.Construction.Select.Payload.rowWord code hcode dig cb
          probe p s ∧
      HselSemanticPrefix
        (rowF (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
            (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)))
        input out events := by
  obtain ⟨_,dig,cb,probe,hfr,hw,hv⟩ := hEnc
  let c := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  have hv' : v = true :: (rowF c (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)) ++
      [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun c hfr (Tile.Construction.Passes.Out.CarriedWord.selInMarks
      (p,s)) rfl
  refine ⟨dig,cb,probe,hfr,hw,hv,?_⟩
  apply hsel_prefix_effect (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
    (evenCode (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) 3 (prefixEffectFact_even _)
    (rowF c (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s))) (rowF_sel c (p,s)) hph hfin
        input out events t
  · rw [← hv']
    exact hpre
  · exact hpath

theorem CanonicalTakePrefix.last {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {W : Nat} {v : List Bool} {p : Nat} {s : Fin 4} {input out events : List Bool}
    (h : CanonicalTakePrefix code hcode W v p s input out events) : events.getLast? =
        some true := by
  obtain ⟨dig,cb,probe,_,_,_,ht⟩ := h
  exact ht.last

/-- The current actual row is appended to its actual prefix before semantic
extraction. Both bit fields, endpoint and complete histories are preserved. -/
theorem canonical_current_iff_named (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s) (st : Nat) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows)
    (hbit : v[st]? = some r.b)
    (hk : 4 ≤ (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf r.s)
    (out events : List Bool)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 (v.take st) out events r.s) :
    CanonicalTakePrefix code hcode W v p s (v.take st ++ [r.b]) (out ++ [r.bp])
      (events ++ [namedTakeB r.s r.b r.bp r.t]) ↔ namedTakeB r.s r.b r.bp r.t = true := by
  constructor
  · intro ht
    have hl := ht.last
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] using
        hl
  · intro hn
    have hrow : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
        r.s [r.b] [r.bp] [namedTakeB r.s r.b r.bp r.t] r.t :=
      .cons r.s r.b [] [] [] r.t r hr rfl rfl hk (.nil r.t)
    have hfull := hpath.append hrow
    have ht : v.take st ++ [r.b] = v.take (st+1) := by
      rw [List.take_add_one,hbit,Option.toList_some]
    have hpre : v.take st ++ [r.b] <+: v := by
      rw [ht]
      exact ⟨v.drop (st+1),List.take_append_drop _ _⟩
    obtain ⟨dig,cb,probe,hfr,hw,hv,hsem⟩ := encodes_prefix_effect code hcode d W v p s hEnc
      _ _ _ r.t hpre hfull
    refine ⟨dig,cb,probe,hfr,hw,hv,hsel_take_of_last hsem ?_⟩
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,hn]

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

/-- A semantic TAKE prefix of `l₁ ++ l₂` is one of `l₁`, or follows a legal run of all
of `l₁`, consuming its bits first. -/
theorem stp_append : ∀ (l₁ l₂ : List Sym) (q : SState) (i o e : List Bool),
    SemanticTakePrefix q (l₁ ++ l₂) i o e →
    SemanticTakePrefix q l₁ i o e ∨
      ∃ (q' : SState) (i' o' e' : List Bool), Run q l₁ q' ∧
        SemanticTakePrefix q' l₂ i' o' e' ∧ i = bits l₁ ++ i'
  | [], _, q, i, o, e, h => Or.inr ⟨q, i, o, e, .nil q, h, rfl⟩
  | x :: l₁, l₂, q, i, o, e, h => by
      rw [List.cons_append] at h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          exact Or.inl (.here q x l₁ a s' q' hk step take)
      | next _ _ _ a s' q' input out events step tail =>
          rcases stp_append l₁ l₂ q' input out events tail with h1 |
              ⟨q'', i', o', e', hrun, h2, hi⟩
          · exact Or.inl (.next q x l₁ a s' q' input out events step h1)
          · refine Or.inr ⟨q'', i', o', e', .cons q x l₁ a s' q' q'' step hrun, h2, ?_⟩
            rw [hi, bits_cons, List.append_assoc]

theorem semanticTake_dead {q : SState} (hq : q.live = false) (x : Sym) (a : Act) :
    semanticTake (sig q) x a = false := by
  simp [semanticTake, sig, hq]

theorem semanticTake_nonflag (g : Bool × Bool × Bool × Bool) (x : Sym)
    (hx : ∀ m e t, x ≠ Sym.flag m e t) (a : Act) : semanticTake g x a = false := by
  cases x with
  | flag m e t => exact absurd rfl (hx m e t)
  | _ => simp [semanticTake]

/-- A dead SELECT stays dead on every symbol other than `SEG true`. -/
theorem step_dead {q : SState} {x : Sym} {a : Act} {x' : Sym} {q' : SState}
    (hq : q.live = false) (hx : x ≠ Sym.SEG true)
    (h : selectStep (fun _ => a) q x = some (x', q')) : q'.live = false := by
  cases x with
  | B st dg =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
  | SEG l =>
      cases l with
      | false =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
      | true => exact absurd rfl hx
  | flag m e t =>
      simp only [selectStep, hq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | _ =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq

/-- **No TAKE while SELECT is dead**, on a list without `SEG true`. -/
theorem no_take_dead : ∀ (l : List Sym) (q : SState) (i o e : List Bool),
    (∀ x ∈ l, x ≠ Sym.SEG true) → q.live = false → ¬ SemanticTakePrefix q l i o e
  | [], _, _, _, _, _, _, h => by cases h
  | x :: l, q, i, o, e, hl, hq, h => by
      cases h with
      | here _ _ _ a s' q' hk step take =>
          rw [semanticTake_dead hq] at take
          exact absurd take (by simp)
      | next _ _ _ a s' q' input out events step tail =>
          exact no_take_dead l q' input out events (fun y hy => hl y (List.mem_cons_of_mem x hy))
            (step_dead hq (hl x List.mem_cons_self) step) tail

theorem killer_nonflag {x : Sym} (hx : Killer x) : ∀ m e t, x ≠ Sym.flag m e t := by
  intro m e t h; subst h; exact hx

theorem inert_nonflag {x : Sym} (hx : Inert x) : ∀ m e t, x ≠ Sym.flag m e t := by
  intro m e t h; subst h; exact hx

theorem step_killer {q : SState} {x : Sym} {a : Act} {x' : Sym} {q' : SState}
    (hk : Killer x) (hx : x ≠ Sym.SEG true)
    (h : selectStep (fun _ => a) q x = some (x', q')) : q'.live = false := by
  cases x with
  | B st dg =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
  | SEG l =>
      cases l with
      | false =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
      | true => exact absurd rfl hx
  | _ => exact hk.elim

/-- **No TAKE on a guarded list without `SEG true`**, from any SELECT state. -/
theorem no_take_guarded : ∀ (l : List Sym), Guarded l → ∀ (q : SState) (i o e : List Bool),
    (∀ x ∈ l, x ≠ Sym.SEG true) → ¬ SemanticTakePrefix q l i o e := by
  intro l hg
  induction hg with
  | nil => intro q i o e _ h; cases h
  | kill x l hx =>
      intro q i o e hl h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          rw [semanticTake_nonflag _ x (killer_nonflag hx)] at take
          exact absurd take (by simp)
      | next _ _ _ a s' q' input out events step tail =>
          exact no_take_dead l q' input out events (fun y hy => hl y (List.mem_cons_of_mem x hy))
            (step_killer hx (hl x List.mem_cons_self) step) tail
  | skip x l hx _ ih =>
      intro q i o e hl h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          rw [semanticTake_nonflag _ x (inert_nonflag hx)] at take
          exact absurd take (by simp)
      | next _ _ _ a s' q' input out events step tail =>
          exact ih q' input out events (fun y hy => hl y (List.mem_cons_of_mem x hy)) tail

/-- **A TAKE inside a flag list** is at a `y` or `f` flag of list index `j`, after
`6j + 5` bits. -/
theorem stp_flags : ∀ (ms : List Mark) (i : ℕ) (q : SState) (inp o e : List Bool),
    SemanticTakePrefix q (flagSyms true none none i ms) inp o e →
    ∃ j, j < ms.length ∧ inp.length = 6 * j + 5 ∧
      (ms[j]? = some Mark.y ∨ ms[j]? = some Mark.f)
  | [], _, _, _, _, _, h => by simp only [flagSyms] at h; cases h
  | m :: ms, i, q, inp, o, e, h => by
      simp only [flagSyms] at h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          obtain ⟨-, -, -, m', em, t, hflag, hm⟩ :=
            (Tile.Construction.Take.PrimeRecognition.semanticTake_spec _ _ _).mp take
          simp only [Sym.flag.injEq] at hflag
          refine ⟨0, by simp, ?_, ?_⟩
          · simp [encF, enc]
          · rw [hflag.1]; simpa using hm
      | next _ _ _ a s' q' input out events step tail =>
          obtain ⟨j, hj, hlen, hm⟩ := stp_flags ms (i + 1) q' input out events tail
          refine ⟨j + 1, by simp; omega, ?_, by simpa using hm⟩
          rw [List.length_append, hlen]
          simp [encF, enc]
          omega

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

/-- **A semantic TAKE on a rendered word with LIVE `(p, s)`** is at a `y`/`f` flag of
ordinal `j` of segment `(p, s)`, after exactly the bits before that flag plus five. -/
theorem render_take (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (p : ℕ) (hp : 1 ≤ p ∧ p ≤ c.n) (s : Fin 4)
    (hlive : mk.live = some (p, s)) (hem : mk.em = none) (ht : mk.t = none)
    (inp o e : List Bool)
    (h : SemanticTakePrefix Tile.Construction.Select.Select.Data.q0 (render c mk) inp o e) :
    ∃ j, j < c.n ∧
      inp.length = 126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) +
        6 * j + 5 ∧
      ((c.tab p s)[j]? = some Mark.y ∨ (c.tab p s)[j]? = some Mark.f) := by
  obtain ⟨A, R, hAR, hA, hR⟩ := render_live_split c hwf w hcb hw mk p hp s hlive
  have hcount := render_count_live c mk p s hlive hp.1 hp.2
  rw [hAR] at h hcount
  rw [hem, ht] at h
  simp only [List.count_append, List.count_cons, count_live_flagSyms, beq_self_eq_true,
    if_true] at hcount
  have hA0 : ∀ x ∈ A, x ≠ Sym.SEG true := fun x hx hxe =>
    by subst hxe; have := List.count_pos_iff.mpr hx; omega
  have hR0 : ∀ x ∈ R, x ≠ Sym.SEG true := fun x hx hxe =>
    by subst hxe; have := List.count_pos_iff.mpr hx; omega
  rcases stp_append A _ _ inp o e h with h1 | ⟨q', i', o', e', hrun, h2, hi⟩
  · exact absurd h1 (no_take_dead A _ inp o e hA0 rfl)
  · cases h2 with
    | here _ _ _ a s' q'' hk step take =>
        rw [semanticTake_nonflag _ _ (fun m e t h => by cases h)] at take
        exact absurd take (by simp)
    | next _ _ _ a s' q'' input out events step tail =>
        rcases stp_append _ R q'' input out events tail with h3 | ⟨q₃, i₃, o₃, e₃, -, h4, -⟩
        · obtain ⟨j, hj, hlen, hm⟩ := stp_flags (c.tab p s) 0 q'' input out events h3
          refine ⟨j, by rw [hwf p s hp.1 hp.2] at hj; exact hj, ?_, hm⟩
          rw [hi, List.length_append, List.length_append, hlen]
          have h6 : (encF (Sym.SEG true)).length = 6 := rfl
          rw [h6]
          omega
        · exact absurd h4 (no_take_guarded R hR q₃ i₃ o₃ e₃ hR0)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Select.Take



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

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

/-- **Every registered SELECT station has a receiver C′/D′ ancestor** whose SELECT data it
carries. -/
theorem select_station_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        Anc raw src child ∧ (ancestry.registration src).source = .receiver context (.cd index) ∧
        role.word = context.selectWord ∧ role.side = context.selectSide ∧ role.odd = false ∧
        role.frame = context.selectFrame hcode hseed := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, Relation.ReflTransGen.single hpc, hps, word, side,
          parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := stationEdge_facts edge
        obtain ⟨src, context, index, hanc, hreg, hw', hs', ho', hf'⟩ :=
          ih _ hlt parent rfl before oldChoice hps
        exact ⟨src, context, index, hanc.tail hpc, hreg, hw.symm.trans hw', hs.symm.trans hs',
          ho.symm.trans ho', hf.symm.trans hf'⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Invariant.StationTake
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationTake

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Prefix.Source

open Tile.Construction.Tower.History

open Tile.Construction.Select.Select (Row)

/-- **A TAKE source state is not keyed.**  Its source name is a `SemTake` source, while
every installed state with key id `< 4` carries one of the four live key names. -/
theorem take_source_keyed (side : Fin 4) (odd : Bool) (s : Nat) (b bp : Bool) (t : Nat)
    (hn : Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t = true) :
    4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s := by
  obtain ⟨a, z, hs, -, -, -, hsem⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names s t b
      bp hn
  have hlt : s < 2904 := by
    have := (Array.getElem?_eq_some_iff.mp hs).1
    rwa [Tile.Construction.Family.SelectSpelling.stationStateNames_size] at this
  obtain ⟨hnD, -, -, -, hkey, hname, -⟩ := Tile.Construction.Passes.Cbp.Keys.liveKeyTables side odd
  have hsD : s < (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).n := by
      rw [hnD]; exact hlt
  by_contra hcon
  have hk : ∃ key : Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey,
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = key.id := by
    have h4 : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s < 4 := by omega
    rcases (by omega : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 0 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 1 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 2 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s =
            3) with h | h | h | h
    · exact ⟨.align, h⟩
    · exact ⟨.fup, h⟩
    · exact ⟨.pace, h⟩
    · exact ⟨.bterm, h⟩
  obtain ⟨key, hkid⟩ := hk
  have hidx : s = key.index := ((hkey s hsD key).mp hkid)
  have hnm : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some key.name := by
    rw [hidx]; exact (hname key).1
  rw [hs] at hnm
  have ha : a = key.name := Option.some.inj hnm
  subst ha
  cases key <;> simp [Tile.Construction.Take.Prime.SemTake,
                  Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.name] at hsem

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **The actual prefix of a TAKE station is a canonical current TAKE.** -/
theorem station_canonical_take (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (d : Fin 4) (hside : role.side =
        Tile.Construction.Seed.MacroSeedLane.sideIdx d)
    (W p : Nat) (s : Fin 4) (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W
        role.word.bits p s) :
    ∃ out events, Tile.Construction.Take.PrimeRecognition.CanonicalTakePrefix code hcode W
        role.word.bits p s
      (role.word.bits.take role.column.val ++ [role.trace.row.b]) out events := by
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd =
      Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) := by
    rw [hodd, hside]; rfl
  have hpath := role.trace.path
  rw [hD] at hpath
  obtain ⟨events, hev⟩ := Tile.Construction.Select.PrefixEffect.effectPath_of_outputPath
    Tile.Construction.Select.PrefixEffect.namedTakeB hpath
  have hr : role.trace.row ∈ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows := by
    have := role.trace.row_mem
    rwa [hD] at this
  have hbit : role.word.bits[role.column.val]? = some role.trace.row.b := by
    rw [role.trace.read_eq, List.getElem?_eq_getElem role.column.isLt]
  have hk : 4 ≤ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf role.trace.row.s := by
    have := take_source_keyed role.side role.odd role.trace.row.s role.trace.row.b
      role.trace.row.bp role.trace.row.t htake.2
    rwa [hD] at this
  have hpath' : Tile.Construction.Select.PrefixEffect.EffectPath
      (Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
      Tile.Construction.Select.PrefixEffect.namedTakeB 3 (role.word.bits.take role.column.val)
      role.trace.writtenPrefix events role.trace.row.s := by
    rw [role.trace.source_eq]; exact hev
  exact ⟨_, _, (Tile.Construction.Take.PrimeRecognition.canonical_current_iff_named code hcode d W
      role.word.bits
    p s hEnc role.column.val role.trace.row hr hbit hk role.trace.writtenPrefix events hpath').mpr
    htake.2⟩

end Tile.Construction.Invariant.StationTake



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- Every choice slot of an even read-zero CBP row is the cell `(0, -1, 0)`. -/
theorem choice_slot_pos (side : Fin 4) (odd b bp : Bool) (hodd : odd = false) (hb : b = false)
    (x : Tile.Construction.Select.Select.Slot) (hx : x ∈
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)
    (hc : x.2.2 = Tile.Construction.Select.Select.Mode.choice) : x.1 =
        Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  subst hodd hb
  have hall : ∀ (side : Fin 4) (bp : Bool),
      ((Tile.Construction.Family.Select.evenData side).slots false bp).all (fun x =>
        !(decide (x.2.2 = Tile.Construction.Select.Select.Mode.choice)) ||
          decide (x.1 = Tile.Construction.Select.Select.pos 0 (-1) 0)) = true := by
    intro side bp
    rw [Tile.Construction.Family.Select.evenData_slots side]
    cases bp <;> decide +kernel
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false =
      Tile.Construction.Family.Select.evenData side := rfl
  rw [hD] at hx
  have := List.all_eq_true.mp (hall side bp) x hx
  simpa [hc] using this

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Invariant.FirstDecodeChronology
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeChronology

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Native.CommitLegal

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Invariant.FirstDecodeLocal

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

theorem sideIdx_injective : Function.Injective Tile.Construction.Seed.MacroSeedLane.sideIdx := by
  intro a b h
  revert h
  fin_cases a <;> fin_cases b <;> decide

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Invariant.FirstDecodeChronology



end

-- source: Tile.Construction.Progress.CaseClaimNoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseClaimNoEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Seed.Interior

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

/-- The centre depends only on the receiver block. -/
theorem centre_eq {c₁ c₂ : ReceiverContext code} (h : c₁.receiver = c₂.receiver) :
    c₁.centre hcode hseed = c₂.centre hcode hseed := by
  unfold ReceiverContext.centre
  rw [h]

end

end Tile.Construction.Progress.CaseClaimNoEntry



end

-- source: Tile.Construction.Take.Decode
section

set_option autoImplicit false

namespace Tile.Construction.Take.Decode

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Invariant.SourceAncestry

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

/-- The only choice slot of an even read-zero row is slot 8. -/
theorem choice_index_eight (side : Fin 4) (bp : Bool) (i : Nat)
    (hi : i < ((Tile.Construction.Family.Select.evenData side).slots false bp).length)
    (hc : (((Tile.Construction.Family.Select.evenData side).slots false bp)[i]'hi).2.2 =
        Tile.Construction.Select.Select.Mode.choice) :
    i = 8 := by
  -- A choice slot sits on the commit cell `(0,-1,0)` (`choice_slot_pos`), slot `8` sits there
  -- (`commit_pos`), and the cells of a shape are distinct (`BF.data_nodup`).
  have hx := Tile.Construction.Take.Address.choice_slot_pos side false false bp rfl rfl _
    (List.getElem_mem hi) hc
  have h8 := (Tile.Construction.Select.ShapeIdx.commit_pos side bp).1
  have hnd : (((Tile.Construction.Family.Select.evenData side).slots false bp).map
      Prod.fst).Nodup := by
    rw [Tile.Construction.Family.Select.evenData_slots side]
    exact (List.nodup_append.mp (Tile.Construction.Select.Select.BF.data_nodup false bp false)).1
  have hi' : i < (((Tile.Construction.Family.Select.evenData side).slots false bp).map
      Prod.fst).length := by
    rw [List.length_map]
    exact hi
  apply (List.getElem?_inj hi' hnd).mp
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, h8]
  exact congrArg some hx

/-- A semantic TAKE station sits at slot 8. -/
theorem take_slot (role : SelectStationRole) (hodd : role.odd = false) (htake : role.IsTake) :
    role.slot.val = 8 := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  have key : ∀ (o b : Bool) (i : Nat)
      (hi : i < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).slots b
          role.trace.row.bp).length),
      o = false → b = false →
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).slots b
          role.trace.row.bp)[i]'hi).2.2 =
        Tile.Construction.Select.Select.Mode.choice → i = 8 := by
    intro o b i hi ho hb' hc
    subst ho; subst hb'
    exact choice_index_eight role.side role.trace.row.bp i hi hc
  exact key role.odd role.trace.row.b role.slot.val role.slot.isLt hodd hb htake.1

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Take.Decode



end

-- source: Tile.Construction.Return.Take
section

set_option autoImplicit false

namespace Tile.Construction.Return.Take

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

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

/-- The choice slot 8 of an even read-zero row. -/
theorem slot_eight (side : Fin 4) (odd b bp : Bool) (ho : odd = false) (hb : b = false) :
    ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)[8]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind side false bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
  subst ho; subst hb
  exact Tile.Construction.Native.SelectClassifier.even_commit_getElem side bp

end

end Tile.Construction.Return.Take



end

-- source: Tile.Construction.Transport.SenderCommit
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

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

/-- The positional candidate of site `k` is the record `k % n + 1`. -/
theorem cand_eq_recTile {n : Nat} (hn : n = code.tiles.length) (d : Fin 4) {k : Nat}
    (hk : k < Tile.Construction.Select.Sites.siteCount n) {t : TileType 2 (GluePort code.Label)}
    (h : Tile.Construction.Select.Sites.cand code n d k = some t) :
    ∃ hr : 1 ≤ k % n + 1 ∧ k % n + 1 ≤ code.tiles.length,
      t = Tile.Construction.Select.CarriedWordSelection.recTile code (k % n + 1) hr := by
  subst hn
  have hn0 : 0 < code.tiles.length := by
    rcases Nat.eq_zero_or_pos code.tiles.length with h0 | h0
    · rw [h0] at hk; simp [Tile.Construction.Select.Sites.siteCount] at hk
    · exact h0
  have hmod : k % code.tiles.length < code.tiles.length := Nat.mod_lt _ hn0
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  unfold Tile.Construction.Select.Sites.cand at h
  rw [if_pos hk, List.getElem?_eq_getElem hmod] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [← h]
  unfold Tile.Construction.Select.CarriedWordSelection.recTile
      Tile.Construction.Encoding.SideEncoder.tileAt
  simp only [Nat.add_sub_cancel]

end

end Tile.Construction.Transport.SenderCommit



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

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Invariant.ReceiverInput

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

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Labels.ForeignIntakeCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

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

section History

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

end History

include hcode in
/-- Canonical inventory records identify their index under the original
code validity condition; no uniqueness of raw tile encodings is assumed. -/
theorem recTile_injective (a b : Nat)
    (ha : 1≤a ∧ a≤code.tiles.length) (hb : 1≤b ∧ b≤code.tiles.length)
    (h : Tile.Construction.Select.CarriedWordSelection.recTile code a
        ha=Tile.Construction.Select.CarriedWordSelection.recTile code b hb) : a=b := by
  have he : (code.tiles.map code.decodeTile)[a-1]'(by simp only [List.length_map]; omega) =
      (code.tiles.map code.decodeTile)[b-1]'(by simp only [List.length_map]; omega) := by
    simpa only [List.getElem_map,Tile.Construction.Select.CarriedWordSelection.recTile,
        Tile.Construction.Encoding.SideEncoder.tileAt] using h
  have hi := (List.Nodup.getElem_inj_iff hcode.tiles_nodup).mp he
  omega

end

end Tile.Construction.Labels.ForeignIntakeCoupling



end

-- source: Tile.Construction.Intake.ProspectiveWordCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveWordCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Actual claims at one receiver centre have the same complete context,
including in an omega history. -/
theorem claim_context_unique_any
    {history : SourceHistory code hcode hseed G} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {q₁ q₂ : history.NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code}
    (h₁ : (ancestry.registration q₁).source=.receiver c₁ .claim)
    (h₂ : (ancestry.registration q₂).source=.receiver c₂ .claim)
    (hr : c₁.receiver=c₂.receiver) : c₁=c₂ := by
  have n₁ := (ancestry.registration q₁).node_eq
  have n₂ := (ancestry.registration q₂).node_eq
  rw [h₁] at n₁
  rw [h₂] at n₂
  have p₁ := congrArg Prod.fst n₁
  have p₂ := congrArg Prod.fst n₂
  simp only [AuthSource.move,ReceiverRole.move] at p₁ p₂
  have hq : q₁=q₂ := Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position history
    (p₁.symm.trans ((Tile.Construction.Progress.CaseClaimNoEntry.centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  exact (AuthSource.receiver.inj h₂).1

end

end Tile.Construction.Intake.ProspectiveWordCoupling



end

-- source: Tile.Construction.Select.TakeUnique
section

set_option autoImplicit false

namespace Tile.Construction.Select.TakeUnique

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (render_eq_rowF)

open Tile.Construction.Take.PrimeRecognition (HselTakePrefix CanonicalTakePrefix)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **A semantic TAKE station of an encoded even row sits at a LIVE site.** -/
theorem take_live_site (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s) :
    ∃ j, j < code.tiles.length ∧
      role.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length W
        (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin 4, Tile.Construction.Seed.MacroSeedLane.sideIdx d = role.side :=
    (Finite.surjective_of_injective
        Tile.Construction.Invariant.FirstDecodeChronology.sideIdx_injective) role.side
  obtain ⟨out, events, hc⟩ :=
    Tile.Construction.Invariant.StationTake.station_canonical_take code hcode role hodd htake d
        hd.symm W p s hEnc
  have hlen0 : (role.word.bits.take role.column.val ++ [role.trace.row.b]).length =
      role.column.val + 1 := by
    rw [List.length_append, List.length_take, List.length_singleton,
      Nat.min_eq_left (Nat.le_of_lt role.column.isLt)]
  generalize role.word.bits.take role.column.val ++ [role.trace.row.b] = input at hc hlen0
  obtain ⟨dig, cb, probe, hfr, hw, -, ht⟩ := hc
  have hp : 1 ≤ p ∧ p ≤ code.tiles.length := hEnc.1
  set c := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with
      hcdef
  have hwf := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe
  have hn : c.n = code.tiles.length := rfl
  cases ht with
  | header input' out' events' tail =>
      rw [← render_eq_rowF] at tail
      obtain ⟨j, hj, hlen, -⟩ := Tile.Construction.Select.Take.render_take c hwf W hfr.1 hw
          (selInMarks (p, s))
        p (by rw [hn]; exact hp) s rfl rfl rfl input' out' events' tail
      rw [hn] at hj hlen
      have hpos : 0 < code.tiles.length := by omega
      set k := 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j with hk
      have hk1 : k / code.tiles.length = 4 * (p - 1) + s.val := by
        rw [hk, show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j =
            j + code.tiles.length * (4 * (p - 1) + s.val) by ring,
          Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
      have hk2 : k / (4 * code.tiles.length) = p - 1 := by
        have hs := s.isLt
        rw [hk, show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j =
            (code.tiles.length * s.val + j) + 4 * code.tiles.length * (p - 1) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
      refine ⟨j, hj, ?_⟩
      rw [List.length_cons, hlen] at hlen0
      unfold Tile.Construction.Select.Sites.siteBit
      rw [hk1, hk2]
      have hsv := s.isLt
      nlinarith

/-- The site index of a live site determines its record ordinal. -/
theorem live_site_mod (n p : Nat) (s : Fin 4) (j : Nat) (hj : j < n) :
    (4 * n * (p - 1) + n * s.val + j) % n = j := by
  rw [show 4 * n * (p - 1) + n * s.val + j = j + n * (4 * (p - 1) + s.val) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- **The decoded record of a registered TAKE station of an encoded row.** Its
column is the live site of the record decoded at the sender. -/
theorem take_decoded_site (cert : LineageCertificate code hcode hseed G alpha)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole}
    {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (htake : r.IsTake) (hodd : r.odd = false) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      r.word.bits p s) :
    ∃ j, ∃ hj : j < code.tiles.length,
      r.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1
        (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j) ∧
      alpha.1 r.word.sender = some (Tile.Construction.Select.CarriedWordSelection.recTile code
          (j + 1) ⟨by omega, by omega⟩) := by
  obtain ⟨j, hj, hcolj⟩ := take_live_site r hodd htake _ p s hEnc
  obtain ⟨ctx, hw, -, -, k, hk, t, hcol, hcand, -, w, -⟩ :=
    Tile.Construction.Transport.SenderCommit.take_commit cert.ancestry hreg htake hodd hEnc
  have hkk : k = 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j :=
    (Tile.Construction.Select.Sites.siteBit_strictMono _ _).injective (hcol.symm.trans hcolj)
  obtain ⟨hr, htr⟩ := Tile.Construction.Transport.SenderCommit.cand_eq_recTile (code := code) rfl
      (2 + ctx.side) hk hcand
  have hmod : k % code.tiles.length = j := by rw [hkk]; exact live_site_mod _ p s j hj
  have hrecv : ctx.receiver = r.word.sender := by
    calc ctx.receiver = ctx.selectWord.sender := rfl
      _ = r.word.sender := (congrArg WordVersion.sender hw).symm
  have hd := w.represented_eq
  rw [cert.decode_eq, hrecv, htr] at hd
  refine ⟨j, hj, hcolj, ?_⟩
  simpa only [Tile.Construction.Select.CarriedWordSelection.recTile,
      Tile.Construction.Encoding.SideEncoder.tileAt, hmod] using hd

/-- The local position of a semantic TAKE station: choice slot 8 of read zero. -/
theorem take_localPosition (r : SelectStationRole) (hodd : r.odd = false) (htake : r.IsTake) :
    r.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  have h8 := Tile.Construction.Take.Decode.take_slot r hodd htake
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      r.trace.row.s
    r.trace.row.t r.trace.row.b r.trace.row.bp htake.2
  have hget := Tile.Construction.Return.Take.slot_eight r.side r.odd r.trace.row.b r.trace.row.bp
      hodd hb
  have h : ((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind r.side false r.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    rw [h8]; exact hget
  rw [List.getElem?_eq_getElem r.slot.isLt] at h
  have h' := congrArg Prod.fst (Option.some.inj h)
  exact h'

/-- **TAKE uniqueness.** Every registered even semantic TAKE station of the
selection's sender is the selection's own TAKE occurrence. -/
theorem take_eq (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
        (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (htake : r.IsTake) (hodd : r.odd = false) (hsender : r.word.sender = x) :
    o = sel.take := by
  -- the same receiver context, hence the same word, side and frame
  obtain ⟨cdA, ctxA, idxA, -, hcdA, hwordA, hsideA, -, hframeA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry o r c hreg
  obtain ⟨claimA, -, hclaimA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry cdA ctxA (.cd idxA) hcdA
        trivial
  obtain ⟨cdP, ctxP, idxP, -, hcdP, hwordP, hsideP, -, hframeP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry sel.take
        sel.role sel.choice
      sel.take_reg
  obtain ⟨claimP, -, hclaimP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry cdP ctxP (.cd idxP) hcdP
        trivial
  have hsenderP : sel.role.word.sender = x := by
    rw [sel.word_eq]; exact sel.receiver_eq
  have hrA : ctxA.receiver = x := by
    calc ctxA.receiver = ctxA.selectWord.sender := rfl
      _ = r.word.sender := (congrArg WordVersion.sender hwordA).symm
      _ = x := hsender
  have hrP : ctxP.receiver = x := by
    calc ctxP.receiver = ctxP.selectWord.sender := rfl
      _ = sel.role.word.sender := (congrArg WordVersion.sender hwordP).symm
      _ = x := hsenderP
  have hctx : ctxA = ctxP :=
    Tile.Construction.Intake.ProspectiveWordCoupling.claim_context_unique_any cert.ancestry hclaimA
        hclaimP
      (hrA.trans hrP.symm)
  subst hctx
  have hword : r.word = sel.role.word := hwordA.trans hwordP.symm
  have hside : r.side = sel.role.side := hsideA.trans hsideP.symm
  have hframe : r.frame = sel.role.frame := hframeA.trans hframeP.symm
  -- the encoded row
  have hEncP : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      sel.role.word.bits sel.p sel.s :=
    ⟨sel.hp, sel.dig, Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length,
      Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length,
      Tile.Construction.Transport.SenderPrime.framed_seed sel.dig,
          Tile.Construction.Transport.SenderPrime.seedCB_widths code.tiles.length,
      sel.input⟩
  have hEncA : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      r.word.bits sel.p sel.s := by rw [hword]; exact hEncP
  obtain ⟨jA, hjA, hcolA, hdA⟩ := take_decoded_site cert hreg htake hodd sel.p sel.s hEncA
  obtain ⟨jP, hjP, hcolP, hdP⟩ :=
    take_decoded_site cert sel.take_reg sel.is_take sel.even sel.p sel.s hEncP
  rw [hsender] at hdA
  rw [hsenderP] at hdP
  have hrec := Option.some.inj (hdA.symm.trans hdP)
  have hj : jA = jP := by
    have := Tile.Construction.Labels.ForeignIntakeCoupling.recTile_injective (hcode := hcode)
        (jA + 1) (jP + 1)
      _ _ hrec
    omega
  have hcol : r.column.val = sel.role.column.val := by rw [hcolA, hcolP, hj]
  -- equal station positions
  have hloc : r.station.localPosition = sel.role.station.localPosition := by
    rw [take_localPosition r hodd htake, take_localPosition sel.role sel.even sel.is_take]
  have hlen : r.word.bits.length = sel.role.word.bits.length := by rw [hword]
  have hpos : r.position = sel.role.position := by
    unfold SelectStationRole.position SelectStationRole.localPosition
    rw [hframe, hloc, hside, hodd, sel.even, hcol, hlen]
  have nA := (cert.ancestry.registration o).node_eq
  have nP := (cert.ancestry.registration sel.take).node_eq
  rw [hreg] at nA
  rw [sel.take_reg] at nP
  have pA := congrArg Prod.fst nA
  have pP := congrArg Prod.fst nP
  change r.position = _ at pA
  change sel.role.position = _ at pP
  exact Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position cert.history
    (pA.symm.trans (hpos.trans pP))

/-- The registered role and choice of any such TAKE are the selection's. -/
theorem take_role_eq_proof (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
        (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (htake : r.IsTake) (hodd : r.odd = false) (hsender : r.word.sender = x) :
    r = sel.role ∧ c = sel.choice := by
  have ho := take_eq cert sel hreg htake hodd hsender
  subst ho
  rw [sel.take_reg] at hreg
  cases hreg
  exact ⟨rfl, rfl⟩

end

end Tile.Construction.Select.TakeUnique



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.TakeUnique in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Out.CarriedWord in
open Tile.Construction.Select.Select (render_eq_rowF) in
open Tile.Construction.Take.PrimeRecognition (HselTakePrefix CanonicalTakePrefix) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
        (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (htake : r.IsTake) (hodd : r.odd = false) (hsender : r.word.sender = x),
    r = sel.role ∧ c = sel.choice :=
  @Tile.Construction.Select.TakeUnique.take_role_eq_proof
end
