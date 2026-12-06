-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.Level.cbpLevel_ok
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:35:36.509929+00:00
-- url     : https://prove2.me/submissions/15c33a84-a27f-45d5-be1c-4393f506f641

import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Mathlib.Tactic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Id
import Init.Core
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
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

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

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

/-- A half-open source segment never repeats its starting waypoint. This is
needed at adjacent segment cuts, where closed endpoint boxes can intersect. -/
theorem axisSegment_ne_start (a b q : Pt) (hq : q ∈ axisSegment a b) : q ≠ a := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    intro heq
    exact (signedStep_bounds a.1 (b.1 - a.1) i hi).2.2 (congrArg Prod.fst heq)
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      intro heq
      exact (signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi).2.2
        (congrArg (fun q : Pt => q.2.1) heq)
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      intro heq
      exact (signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi).2.2
        (congrArg (fun q : Pt => q.2.2) heq)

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

/-- The polyline through `a, b, …`: `a`, the segment to `b`, then the polyline from `b` without
its first cell (the recursive form of the source geometries' `polyline`). -/
theorem polyline_cons_cons (a b : Pt) (rest : List Pt) :
    polyline (a :: b :: rest) = a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 := rfl

theorem notMem_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs) {e : Pt}
    (h : PointOff e bs) : e ∉ L := by
  intro he
  obtain ⟨bx, hbx, hin⟩ := hc e he
  exact h bx hbx hin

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

-- source: Tile.Construction.Passes.Cbp.GridNodup
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.GridNodup

theorem LevelData.ok_sound {D : LevelData} (h : D.ok = true) : D.OK := by
  simp only [LevelData.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bL, bN⟩, bF⟩, nL⟩, nN⟩, nF⟩, LF⟩, NF⟩, NN1⟩, NL1⟩, FN1⟩, FL1⟩, hS⟩ := h
  exact ⟨bL, bN, bF, nL, nN, nF, LF, NF, NN1, NL1, FN1, FL1,
    fun d hd => (hS d hd).1.1.1.1.1.1.1.1.1, fun d hd => (hS d hd).1.1.1.1.1.1.1.1.2,
    fun d hd => (hS d hd).1.1.1.1.1.1.1.2, fun d hd => (hS d hd).1.1.1.1.1.1.2,
    fun d hd => (hS d hd).1.1.1.1.1.2, fun d hd => (hS d hd).1.1.1.1.2,
    fun d hd => (hS d hd).1.1.1.2, fun d hd => (hS d hd).1.1.2,
    fun d hd => (hS d hd).1.2, fun d hd => (hS d hd).2⟩

theorem LevelData.ok_eq_parts (D : LevelData) :
    D.ok = (D.okBase && D.dom.all fun d => D.okOwn d && D.okCross d) := rfl

theorem LevelData.ok_of_parts {D : LevelData} (h0 : D.okBase = true)
    (h : ∀ d ∈ D.dom, D.okOwn d = true ∧ D.okCross d = true) : D.ok = true := by
  rw [LevelData.ok_eq_parts, h0, Bool.true_and, List.all_eq_true]
  intro d hd
  rw [(h d hd).1, (h d hd).2]
  rfl

end Tile.Construction.Passes.Cbp.GridNodup



end

-- source: Tile.Geometry.SegmentBoxes
section

set_option autoImplicit false

namespace Tile.Checker.SegmentBoxes

/-- `inBoxB` as six inequalities (proved on variables; callers state the components of a
concrete box or cell by `show`, so no tuple projection is left to `simp`). -/
theorem inBoxB_iff (b : Box) (c : Pt3) :
    inBoxB b c = true ↔
      ((((b.1.1 ≤ c.1 ∧ c.1 ≤ b.2.1) ∧ b.1.2.1 ≤ c.2.1) ∧ c.2.1 ≤ b.2.2.1) ∧
        b.1.2.2 ≤ c.2.2) ∧ c.2.2 ≤ b.2.2.2 := by
  simp only [inBoxB, Bool.and_eq_true, decide_eq_true_eq, iff_self]

theorem boxApartB_sound {s t : Box} {v : Pt3} (h : boxApartB s t v = true) {a b : Pt3}
    (ha : inBoxB s a = true) (hb : inBoxB t b = true) : a ≠ shift b v := by
  intro hab
  have ha' := (inBoxB_iff s a).1 ha
  have hb' := (inBoxB_iff t b).1 hb
  have e1 : a.1 = b.1 + v.1 := by
    have h' := congrArg (fun x : Pt3 => x.1) hab
    exact h'
  have e2 : a.2.1 = b.2.1 + v.2.1 := by
    have h' := congrArg (fun x : Pt3 => x.2.1) hab
    exact h'
  have e3 : a.2.2 = b.2.2 + v.2.2 := by
    have h' := congrArg (fun x : Pt3 => x.2.2) hab
    exact h'
  simp only [boxApartB, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- **No cell of `A` is a cell of `B` shifted by `v`**, from covers and apart boxes. -/
theorem ne_shift_of_covers {A B : List Pt3} {S T : List Box} {v : Pt3} (hA : Cover A S)
    (hB : Cover B T) (h : apartAllB S T v = true) {a b : Pt3} (ha : a ∈ A) (hb : b ∈ B) :
    a ≠ shift b v := by
  obtain ⟨s, hs, has⟩ := hA a ha
  obtain ⟨t, ht, hbt⟩ := hB b hb
  exact boxApartB_sound (List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht) has hbt

export Tile.Geometry.Segments (axisSegment polyline)

theorem inBoxB_segBox {a b c : Pt3}
    (hx : (a.1 ≤ c.1 ∧ c.1 ≤ b.1) ∨ (b.1 ≤ c.1 ∧ c.1 ≤ a.1))
    (hy : (a.2.1 ≤ c.2.1 ∧ c.2.1 ≤ b.2.1) ∨ (b.2.1 ≤ c.2.1 ∧ c.2.1 ≤ a.2.1))
    (hz : (a.2.2 ≤ c.2.2 ∧ c.2.2 ≤ b.2.2) ∨ (b.2.2 ≤ c.2.2 ∧ c.2.2 ≤ a.2.2)) :
    inBoxB (segBox a b) c = true := by
  have h1 := Int.min_le_left a.1 b.1
  have h2 := Int.min_le_right a.1 b.1
  have h3 := Int.le_max_left a.1 b.1
  have h4 := Int.le_max_right a.1 b.1
  have h5 := Int.min_le_left a.2.1 b.2.1
  have h6 := Int.min_le_right a.2.1 b.2.1
  have h7 := Int.le_max_left a.2.1 b.2.1
  have h8 := Int.le_max_right a.2.1 b.2.1
  have h9 := Int.min_le_left a.2.2 b.2.2
  have h10 := Int.min_le_right a.2.2 b.2.2
  have h11 := Int.le_max_left a.2.2 b.2.2
  have h12 := Int.le_max_right a.2.2 b.2.2
  refine (inBoxB_iff _ _).2 ?_
  show ((((min a.1 b.1 ≤ c.1 ∧ c.1 ≤ max a.1 b.1) ∧ min a.2.1 b.2.1 ≤ c.2.1) ∧
      c.2.1 ≤ max a.2.1 b.2.1) ∧ min a.2.2 b.2.2 ≤ c.2.2) ∧ c.2.2 ≤ max a.2.2 b.2.2
  omega

/-- An end coordinate lies between the ends. -/
theorem between_left (u v : Int) : (u ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ u) := by omega

theorem segBox_left (a b : Pt3) : inBoxB (segBox a b) a = true :=
  inBoxB_segBox (between_left _ _) (between_left _ _) (between_left _ _)

/-- A unit step `i + 1 ≤ |b - a|` from `a` towards `b` stays between `a` and `b`. -/
theorem step_between (a b : Int) (i : Nat) (hi : i < (b - a).natAbs) :
    (a ≤ a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ∧
        a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ≤ b) ∨
      (b ≤ a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ∧
        a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ≤ a) := by
  have hi' : (i : Int) < ((b - a).natAbs : Int) := by omega
  by_cases hp : 0 < b - a
  · rw [if_pos hp]
    have hn : (((b - a).natAbs : Nat) : Int) = b - a := Int.natAbs_of_nonneg (Int.le_of_lt hp)
    omega
  · rw [if_neg hp]
    have hn : (((b - a).natAbs : Nat) : Int) = a - b := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      omega
    omega

/-- **An axis segment lies in the box of its ends.** -/
theorem axisSegment_inBox {a b q : Pt3} (hq : q ∈ axisSegment a b) :
    inBoxB (segBox a b) q = true := by
  simp only [axisSegment] at hq
  split at hq
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact inBoxB_segBox (step_between _ _ i (List.mem_range.mp hi)) (between_left _ _)
      (between_left _ _)
  · split at hq
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact inBoxB_segBox (between_left _ _) (step_between _ _ i (List.mem_range.mp hi))
        (between_left _ _)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact inBoxB_segBox (between_left _ _) (between_left _ _)
        (step_between _ _ i (List.mem_range.mp hi))

/-- **A polyline lies in the boxes of its corner segments.** -/
theorem cover_polyline : ∀ xs : List Pt3, Cover (polyline xs) (cornerBoxes xs)
  | [] => fun c hc => by simp [polyline] at hc
  | [a] => fun c hc => by
    simp only [Tile.Geometry.Segments.polyline, Tile.Geometry.Segments.polyFrom,
      List.mem_singleton] at hc
    refine ⟨segBox a a, by simp [cornerBoxes], ?_⟩
    rw [hc]
    exact segBox_left a a
  | a :: b :: rest => fun c hc => by
    -- `a :: axisSegment a b ++ L` is `(a :: axisSegment a b) ++ L`
    rw [Tile.Geometry.Segments.polyline_cons_cons] at hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · refine ⟨segBox a b, by simp [cornerBoxes], ?_⟩
      rw [hc]
      exact segBox_left a b
    · exact ⟨segBox a b, by simp [cornerBoxes], axisSegment_inBox hc⟩
    · obtain ⟨s, hs, hcs⟩ := cover_polyline (b :: rest) c (List.mem_of_mem_drop hc)
      exact ⟨s, by simp only [cornerBoxes, List.mem_cons]; exact Or.inr hs, hcs⟩

end Tile.Checker.SegmentBoxes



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

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline cover_polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_nodup axisSegment_inBox axisSegment_ne_start polyFrom)

/-- A one-cell eastward source run consists only of its new endpoint. -/
theorem unit_east_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x + 1, y, z)) :
    q = (x + 1, y, z) := by
  have hbox := axisSegment_inBox (x, y, z) (x + 1, y, z) q hq
  have hne := axisSegment_ne_start (x, y, z) (x + 1, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (by omega : x ≤ x + 1)] at hxlo
  rw [max_eq_right (by omega : x ≤ x + 1)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hx : q.1 = x + 1 := by
    by_cases hneq : q.1 = x + 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · change q.2.1 = y
    omega
  · change q.2.2 = z
    omega

/-- A one-cell westward source run consists only of its new endpoint. -/
theorem unit_west_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x - 1, y, z)) :
    q = (x - 1, y, z) := by
  have hbox := axisSegment_inBox (x, y, z) (x - 1, y, z) q hq
  have hne := axisSegment_ne_start (x, y, z) (x - 1, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (by omega : x - 1 ≤ x)] at hxlo
  rw [max_eq_left (by omega : x - 1 ≤ x)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hx : q.1 = x - 1 := by
    by_cases hneq : q.1 = x - 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · change q.2.1 = y
    omega
  · change q.2.2 = z
    omega

/-- A one-cell downward source run consists only of its new endpoint. -/
theorem unit_down_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x, y, z - 1)) :
    q = (x, y, z - 1) := by
  have hbox := axisSegment_inBox (x, y, z) (x, y, z - 1) q hq
  have hne := axisSegment_ne_start (x, y, z) (x, y, z - 1) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  rw [min_eq_right (by omega : z - 1 ≤ z)] at hzlo
  rw [max_eq_left (by omega : z - 1 ≤ z)] at hzhi
  have hz : q.2.2 = z - 1 := by
    by_cases hneq : q.2.2 = z - 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext ?_ (Prod.ext ?_ hz)
  · change q.1 = x
    omega
  · change q.2.1 = y
    omega

/-- The last two ground levels remain strictly beyond the initial level. -/
theorem reader_ground_levels (b : Bool) :
    ∀ t : Int,
      min (if b then 2 else 0) (if b then 3 else -1) ≤ t →
      t ≤ max (if b then 2 else 0) (if b then 3 else -1) →
      t ≠ 1 := by
  cases b <;> simp <;> omega

/-- Concatenating individually simple, disjoint regions preserves simplicity. -/
theorem nodup_append_fresh {xs ys : List Pt}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hf : ∀ q ∈ xs, q ∉ ys) :
    (xs ++ ys).Nodup := by
  apply List.Nodup.append hx hy
  apply List.disjoint_left.mpr
  intro q hq hr
  exact hf q hq hr

/-- The original reader corners yield a simple path, using fresh
coordinate lanes instead of pairwise source-edge certificates. -/
theorem reader_corners_nodup (b : Bool) :
    (polyline (readerCorners b)).Nodup := by
  let c : Int := if b then 2 else 0
  let y : Int := if b then 3 else -1
  let entrance : List Pt :=
    (-1, 1, 1) :: axisSegment (-1, 1, 1) (1, 1, 1)
  let descent : List Pt :=
    axisSegment (1, 1, 1) (1, 1, 0)
  let outer_lane : List Pt :=
    axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)
  let inner_lane : List Pt :=
    axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)
  let last_lane : List Pt :=
    axisSegment (1, y, 0) (0, y, 0)

  have hshape :
      polyline (readerCorners b) =
        entrance ++ (descent ++
          (outer_lane ++ (inner_lane ++ last_lane))) := by
    dsimp only [entrance, descent, outer_lane, inner_lane, last_lane, c, y]
    simp only [readerCorners, polyline, polyFrom,
      List.cons_append, List.append_assoc, List.append_nil]

  have hlevels : ∀ t : Int, min c y ≤ t → t ≤ max c y → t ≠ 1 := by
    simpa only [c, y] using reader_ground_levels b

  have hentrance : entrance.Nodup := by
    change ((-1, 1, 1) ::
      axisSegment (-1, 1, 1) (1, 1, 1)).Nodup
    apply List.nodup_cons.mpr
    constructor
    · intro h
      exact (axisSegment_ne_start _ _ _ h) rfl
    · exact axisSegment_nodup _ _

  have hdescent : descent.Nodup := axisSegment_nodup _ _

  have houter : outer_lane.Nodup := by
    change (axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    have heq := unit_east_endpoint 1 1 0 q hleft
    exact (axisSegment_ne_start _ _ _ hright) heq

  have hinner : inner_lane.Nodup := by
    change (axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    have heq := unit_west_endpoint 2 c 0 q hleft
    exact (axisSegment_ne_start _ _ _ hright) heq

  have hlast : last_lane.Nodup := axisSegment_nodup _ _

  have entrance_height : ∀ q ∈ entrance, q.2.2 = 1 := by
    intro q hq
    change q ∈ ((-1, 1, 1) ::
      axisSegment (-1, 1, 1) (1, 1, 1)) at hq
    rcases List.mem_cons.mp hq with hq | hq
    · rw [hq]
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨_, _, _, _, hzlo, hzhi⟩
      simp only [min_self, max_self] at hzlo hzhi
      omega

  have descent_point : ∀ q ∈ descent, q = (1, 1, 0) := by
    intro q hq
    exact unit_down_endpoint 1 1 1 q hq

  have outer_region :
      ∀ q ∈ outer_lane, q.1 = 2 ∧ q.2.2 = 0 := by
    intro q hq
    change q ∈ (axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · have heq := unit_east_endpoint 1 1 0 q hq
      rw [heq]
      exact ⟨rfl, rfl⟩
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨hxlo, hxhi, _, _, hzlo, hzhi⟩
      simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
      exact ⟨by omega, by omega⟩

  have inner_region :
      ∀ q ∈ inner_lane,
        q.1 = 1 ∧ q.2.2 = 0 ∧ q.2.1 ≠ 1 := by
    intro q hq
    change q ∈ (axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · have heq := unit_west_endpoint 2 c 0 q hq
      rw [heq]
      have hc : c ≠ 1 := by
        dsimp [c]
        cases b <;> omega
      exact ⟨rfl, rfl, hc⟩
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
      simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
      exact ⟨by omega, by omega, hlevels q.2.1 hylo hyhi⟩

  have last_region :
      ∀ q ∈ last_lane, q.1 = 0 ∧ q.2.2 = 0 := by
    intro q hq
    have heq := unit_west_endpoint 1 y 0 q hq
    rw [heq]
    exact ⟨rfl, rfl⟩

  have hinner_last : (inner_lane ++ last_lane).Nodup := by
    apply nodup_append_fresh hinner hlast
    intro q hq hlastq
    have hx := (inner_region q hq).1
    have hx' := (last_region q hlastq).1
    omega

  have houter_rest :
      (outer_lane ++ (inner_lane ++ last_lane)).Nodup := by
    apply nodup_append_fresh houter hinner_last
    intro q hq htail
    have hx := (outer_region q hq).1
    rcases List.mem_append.mp htail with hi | hf
    · have hx' := (inner_region q hi).1
      omega
    · have hx' := (last_region q hf).1
      omega

  have hdescent_rest :
      (descent ++ (outer_lane ++ (inner_lane ++ last_lane))).Nodup := by
    apply nodup_append_fresh hdescent houter_rest
    intro q hq htail
    have heq := descent_point q hq
    rcases List.mem_append.mp htail with ho | ht
    · have hx := (outer_region q ho).1
      rw [heq] at hx
      omega
    · rcases List.mem_append.mp ht with hi | hf
      · have hy := (inner_region q hi).2.2
        have hqy : q.2.1 = 1 := by simpa [heq]
        exact hy hqy
      · have hx := (last_region q hf).1
        rw [heq] at hx
        omega

  have hfull :
      (entrance ++ (descent ++
        (outer_lane ++ (inner_lane ++ last_lane)))).Nodup := by
    apply nodup_append_fresh hentrance hdescent_rest
    intro q hq htail
    have hz := entrance_height q hq
    rcases List.mem_append.mp htail with hd | ht
    · have heq := descent_point q hd
      simp [heq] at hz
    · rcases List.mem_append.mp ht with ho | ht'
      · have hz' := (outer_region q ho).2
        omega
      · rcases List.mem_append.mp ht' with hi | hf
        · have hz' := (inner_region q hi).2.1
          omega
        · have hz' := (last_region q hf).2
          omega

  rw [hshape]
  exact hfull

/-- A positive x run has the strict half-open lower x boundary. -/
theorem guide_east_bounds (a b y z : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (a, y, z) (b, y, z)) :
    a < q.1 ∧ q.1 ≤ b ∧ q.2.1 = y ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (a, y, z) (b, y, z) q hq
  have hn := axisSegment_ne_start (a, y, z) (b, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hxlo
  rw [max_eq_right (le_of_lt hab)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hxne : q.1 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · exact he
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · change q.2.2 = z
        omega
  exact ⟨by omega, hxhi, by omega, by omega⟩

/-- A negative x run has the strict half-open upper x boundary. -/
theorem guide_west_bounds (a b y z : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (b, y, z) (a, y, z)) :
    a ≤ q.1 ∧ q.1 < b ∧ q.2.1 = y ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (b, y, z) (a, y, z) q hq
  have hn := axisSegment_ne_start (b, y, z) (a, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hxlo
  rw [max_eq_left (le_of_lt hab)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hxne : q.1 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · exact he
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · change q.2.2 = z
        omega
  exact ⟨hxlo, by omega, by omega, by omega⟩

/-- A positive y run has the strict half-open lower y boundary. -/
theorem guide_north_bounds (x z a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, a, z) (x, b, z)) :
    a < q.2.1 ∧ q.2.1 ≤ b ∧ q.1 = x ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (x, a, z) (x, b, z) q hq
  have hn := axisSegment_ne_start (x, a, z) (x, b, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hylo
  rw [max_eq_right (le_of_lt hab)] at hyhi
  simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
  have hyne : q.2.1 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · exact he
      · change q.2.2 = z
        omega
  exact ⟨by omega, hyhi, by omega, by omega⟩

/-- A negative y run has the strict half-open upper y boundary. -/
theorem guide_south_bounds (x z a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, b, z) (x, a, z)) :
    a ≤ q.2.1 ∧ q.2.1 < b ∧ q.1 = x ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (x, b, z) (x, a, z) q hq
  have hn := axisSegment_ne_start (x, b, z) (x, a, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hylo
  rw [max_eq_left (le_of_lt hab)] at hyhi
  simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
  have hyne : q.2.1 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · exact he
      · change q.2.2 = z
        omega
  exact ⟨hylo, by omega, by omega, by omega⟩

/-- A positive z run has the strict half-open lower z boundary. -/
theorem guide_up_bounds (x y a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, y, a) (x, y, b)) :
    a < q.2.2 ∧ q.2.2 ≤ b ∧ q.1 = x ∧ q.2.1 = y := by
  have hb := axisSegment_inBox (x, y, a) (x, y, b) q hq
  have hn := axisSegment_ne_start (x, y, a) (x, y, b) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hzlo
  rw [max_eq_right (le_of_lt hab)] at hzhi
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  have hzne : q.2.2 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · exact he
  exact ⟨by omega, hzhi, by omega, by omega⟩

/-- A negative z run has the strict half-open upper z boundary. -/
theorem guide_down_bounds (x y a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, y, b) (x, y, a)) :
    a ≤ q.2.2 ∧ q.2.2 < b ∧ q.1 = x ∧ q.2.1 = y := by
  have hb := axisSegment_inBox (x, y, b) (x, y, a) q hq
  have hn := axisSegment_ne_start (x, y, b) (x, y, a) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hzlo
  rw [max_eq_left (le_of_lt hab)] at hzhi
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  have hzne : q.2.2 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · exact he
  exact ⟨hzlo, by omega, by omega, by omega⟩

/-- Guide-only HALF-OPEN source path. Its start is not prepended. -/
theorem guide_phase_nodup (start_x : Int) (hstart : start_x < 12) :
    (polyFrom (start_x, 1, 0) guideCorners).Nodup := by
  let ingress : List Pt :=
    axisSegment (start_x, 1, 0) (12, 1, 0) ++
    axisSegment (12, 1, 0) (12, 6, 0)
  let rise : List Pt :=
    axisSegment (12, 6, 0) (12, 6, 7) ++
    axisSegment (12, 6, 7) (31, 6, 7)
  let elbow : List Pt :=
    axisSegment (31, 6, 7) (31, 9, 7) ++
    (axisSegment (31, 9, 7) (31, 9, 6) ++
     axisSegment (31, 9, 6) (31, 7, 6))
  let west : List Pt := axisSegment (31, 7, 6) (26, 7, 6)
  let drop : List Pt := axisSegment (26, 7, 6) (26, 7, 0)
  let backtrack : List Pt := axisSegment (26, 7, 0) (26, 1, 0)
  let exit_rail : List Pt := axisSegment (26, 1, 0) (31, 1, 0)

  have hshape :
      polyFrom (start_x, 1, 0) guideCorners =
        ingress ++ (rise ++
          (elbow ++ (west ++ (drop ++ (backtrack ++ exit_rail))))) := by
    dsimp only [ingress, rise, elbow, west, drop, backtrack, exit_rail]
    simp only [guideCorners, polyFrom, List.cons_append,
      List.append_assoc, List.append_nil]

  -- Corridor facts, derived directly from source half-open run bounds.
  have ingress_region : ∀ q ∈ ingress,
      q.1 ≤ 12 ∧ q.2.1 ≤ 6 ∧ q.2.2 = 0 := by
    intro q hq
    change q ∈ (axisSegment (start_x, 1, 0) (12, 1, 0) ++
      axisSegment (12, 1, 0) (12, 6, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨_, hx, hy, hz⟩ :=
        guide_east_bounds start_x 12 1 0 hstart q hq
      exact ⟨hx, by omega, hz⟩
    · obtain ⟨_, hy, hx, hz⟩ :=
        guide_north_bounds 12 0 1 6 (by omega) q hq
      exact ⟨by omega, hy, hz⟩

  have rise_region : ∀ q ∈ rise,
      q.2.1 = 6 ∧ 1 ≤ q.2.2 := by
    intro q hq
    change q ∈ (axisSegment (12, 6, 0) (12, 6, 7) ++
      axisSegment (12, 6, 7) (31, 6, 7)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨hz, _, _, hy⟩ :=
        guide_up_bounds 12 6 0 7 (by omega) q hq
      exact ⟨hy, by omega⟩
    · obtain ⟨_, _, hy, hz⟩ :=
        guide_east_bounds 12 31 6 7 (by omega) q hq
      exact ⟨hy, by omega⟩

  have elbow_region : ∀ q ∈ elbow,
      q.1 = 31 ∧ 7 ≤ q.2.1 ∧ 6 ≤ q.2.2 := by
    intro q hq
    change q ∈ (axisSegment (31, 6, 7) (31, 9, 7) ++
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6))) at hq
    rcases List.mem_append.mp hq with hq | htail
    · obtain ⟨hy, _, hx, hz⟩ :=
        guide_north_bounds 31 7 6 9 (by omega) q hq
      exact ⟨hx, by omega, by omega⟩
    · rcases List.mem_append.mp htail with hdown | hsouth
      · obtain ⟨hz, _, hx, hy⟩ :=
          guide_down_bounds 31 9 6 7 (by omega) q hdown
        exact ⟨hx, by omega, hz⟩
      · obtain ⟨hy, _, hx, hz⟩ :=
          guide_south_bounds 31 6 7 9 (by omega) q hsouth
        exact ⟨hx, hy, by omega⟩

  have west_region : ∀ q ∈ west,
      q.1 ≤ 30 ∧ q.2.1 = 7 ∧ q.2.2 = 6 := by
    intro q hq
    have h := guide_west_bounds 26 31 7 6 (by omega) q hq
    exact ⟨by omega, h.2.2.1, h.2.2.2⟩

  have drop_region : ∀ q ∈ drop,
      q.1 = 26 ∧ q.2.1 = 7 ∧ q.2.2 ≤ 5 := by
    intro q hq
    obtain ⟨_, hz, hx, hy⟩ :=
      guide_down_bounds 26 7 0 6 (by omega) q hq
    exact ⟨hx, hy, by omega⟩

  have backtrack_region : ∀ q ∈ backtrack,
      q.1 = 26 ∧ q.2.2 = 0 ∧ q.2.1 ≤ 6 := by
    intro q hq
    obtain ⟨_, hy, hx, hz⟩ :=
      guide_south_bounds 26 0 1 7 (by omega) q hq
    exact ⟨hx, hz, by omega⟩

  have exit_region : ∀ q ∈ exit_rail,
      27 ≤ q.1 ∧ q.2.1 = 1 ∧ q.2.2 = 0 := by
    intro q hq
    obtain ⟨hx, _, hy, hz⟩ :=
      guide_east_bounds 26 31 1 0 (by omega) q hq
    exact ⟨by omega, hy, hz⟩

  -- Internal freshness at the source joins of the multi-run corridors.
  have ingress_nodup : ingress.Nodup := by
    change (axisSegment (start_x, 1, 0) (12, 1, 0) ++
      axisSegment (12, 1, 0) (12, 6, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, hy, _⟩ :=
      guide_east_bounds start_x 12 1 0 hstart q hleft
    obtain ⟨hygt, _, _, _⟩ :=
      guide_north_bounds 12 0 1 6 (by omega) q hright
    omega

  have rise_nodup : rise.Nodup := by
    change (axisSegment (12, 6, 0) (12, 6, 7) ++
      axisSegment (12, 6, 7) (31, 6, 7)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, hx, _⟩ :=
      guide_up_bounds 12 6 0 7 (by omega) q hleft
    obtain ⟨hxgt, _, _, _⟩ :=
      guide_east_bounds 12 31 6 7 (by omega) q hright
    omega

  have elbow_tail_nodup :
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6)).Nodup := by
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, _, hy⟩ :=
      guide_down_bounds 31 9 6 7 (by omega) q hleft
    obtain ⟨_, hylt, _, _⟩ :=
      guide_south_bounds 31 6 7 9 (by omega) q hright
    omega

  have elbow_nodup : elbow.Nodup := by
    change (axisSegment (31, 6, 7) (31, 9, 7) ++
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6))).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) elbow_tail_nodup
    intro q hleft htail
    obtain ⟨_, _, _, hz⟩ :=
      guide_north_bounds 31 7 6 9 (by omega) q hleft
    rcases List.mem_append.mp htail with hdown | hsouth
    · have h := guide_down_bounds 31 9 6 7 (by omega) q hdown
      omega
    · have h := guide_south_bounds 31 6 7 9 (by omega) q hsouth
      omega

  have west_nodup : west.Nodup := axisSegment_nodup _ _
  have drop_nodup : drop.Nodup := axisSegment_nodup _ _
  have backtrack_nodup : backtrack.Nodup := axisSegment_nodup _ _
  have exit_nodup : exit_rail.Nodup := axisSegment_nodup _ _

  -- Concatenation of the coordinate corridors preserves simplicity.
  have backtrack_exit_nodup : (backtrack ++ exit_rail).Nodup := by
    apply nodup_append_fresh backtrack_nodup exit_nodup
    intro q hback hexit
    have hx := (backtrack_region q hback).1
    have hx' := (exit_region q hexit).1
    omega

  have drop_tail_nodup :
      (drop ++ (backtrack ++ exit_rail)).Nodup := by
    apply nodup_append_fresh drop_nodup backtrack_exit_nodup
    intro q hdrop htail
    have h := drop_region q hdrop
    rcases List.mem_append.mp htail with hback | hexit
    · have hy := (backtrack_region q hback).2.2
      omega
    · have hx := (exit_region q hexit).1
      omega

  have west_tail_nodup :
      (west ++ (drop ++ (backtrack ++ exit_rail))).Nodup := by
    apply nodup_append_fresh west_nodup drop_tail_nodup
    intro q hwest htail
    have hz := (west_region q hwest).2.2
    rcases List.mem_append.mp htail with hdrop | htail
    · have hz' := (drop_region q hdrop).2.2
      omega
    · rcases List.mem_append.mp htail with hback | hexit
      · have hz' := (backtrack_region q hback).2.1
        omega
      · have hz' := (exit_region q hexit).2.2
        omega

  have elbow_tail_all_nodup :
      (elbow ++ (west ++ (drop ++ (backtrack ++ exit_rail)))).Nodup := by
    apply nodup_append_fresh elbow_nodup west_tail_nodup
    intro q helbow htail
    have he := elbow_region q helbow
    rcases List.mem_append.mp htail with hwest | htail
    · have hx := (west_region q hwest).1
      omega
    · rcases List.mem_append.mp htail with hdrop | htail
      · have hx := (drop_region q hdrop).1
        omega
      · rcases List.mem_append.mp htail with hback | hexit
        · have hx := (backtrack_region q hback).1
          omega
        · have hz := (exit_region q hexit).2.2
          omega

  have rise_tail_nodup :
      (rise ++ (elbow ++
        (west ++ (drop ++ (backtrack ++ exit_rail))))).Nodup := by
    apply nodup_append_fresh rise_nodup elbow_tail_all_nodup
    intro q hrise htail
    have hr := rise_region q hrise
    rcases List.mem_append.mp htail with helbow | htail
    · have hy := (elbow_region q helbow).2.1
      omega
    · rcases List.mem_append.mp htail with hwest | htail
      · have hy := (west_region q hwest).2.1
        omega
      · rcases List.mem_append.mp htail with hdrop | htail
        · have hy := (drop_region q hdrop).2.1
          omega
        · rcases List.mem_append.mp htail with hback | hexit
          · have hz := (backtrack_region q hback).2.1
            omega
          · have hz := (exit_region q hexit).2.2
            omega

  have full_nodup :
      (ingress ++ (rise ++ (elbow ++
        (west ++ (drop ++ (backtrack ++ exit_rail)))))).Nodup := by
    apply nodup_append_fresh ingress_nodup rise_tail_nodup
    intro q hingress htail
    have hi := ingress_region q hingress
    rcases List.mem_append.mp htail with hrise | htail
    · have hz := (rise_region q hrise).2
      omega
    · rcases List.mem_append.mp htail with helbow | htail
      · have hz := (elbow_region q helbow).2.2
        omega
      · rcases List.mem_append.mp htail with hwest | htail
        · have hz := (west_region q hwest).2.2
          omega
        · rcases List.mem_append.mp htail with hdrop | htail
          · have hx := (drop_region q hdrop).1
            omega
          · rcases List.mem_append.mp htail with hback | hexit
            · have hx := (backtrack_region q hback).1
              omega
            · have hx := (exit_region q hexit).1
              omega

  rw [hshape]
  exact full_nodup

/-- CBP guide at the actual store endpoint, for both source parities. -/
theorem guide_phase_nodup_station (odd : Bool) :
    (polyFrom ((if odd then 5 else 3), 1, 0) guideCorners).Nodup := by
  apply guide_phase_nodup
  cases odd <;> omega

theorem axis_segment_self (x y z : Int) :
    axisSegment (x, y, z) (x, y, z) = [] := by
  simp [axisSegment]

theorem even_store_phase (b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0) (storeCorners false b bp)).Nodup ∧
    ∀ q : Pt,
      q ∈ polyFrom (0, if b then 3 else -1, 0) (storeCorners false b bp) →
      q.1 ≤ 3 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  have hyh : y < h := by
    dsimp [y, h]
    cases b <;> cases bp <;> omega
  have hh : 17 ≤ h ∧ h ≤ 19 := by
    dsimp [h]
    cases bp <;> omega

  -- The five ordered source ducts; the optional h-to-19 run is empty for h=19.
  let inlet : List Pt :=
    axisSegment (0, y, 0) (0, y, 2) ++
    axisSegment (0, y, 2) (0, h, 2)
  let high : List Pt :=
    axisSegment (0, h, 2) (2, h, 2) ++
    axisSegment (2, h, 2) (2, h, 0)
  let ground : List Pt :=
    axisSegment (2, h, 0) (3, h, 0) ++
    axisSegment (3, h, 0) (3, 19, 0)
  let rise : List Pt := axisSegment (3, 19, 0) (3, 19, 3)
  let finish : List Pt :=
    axisSegment (3, 19, 3) (3, 1, 3) ++
    axisSegment (3, 1, 3) (3, 1, 0)

  have source_eq :
      polyFrom (0, y, 0) (storeCorners false b bp) =
        inlet ++ high ++ ground ++ rise ++ finish := by
    cases bp <;>
      simp [storeCorners, polyFrom, inlet, high, ground,
        rise, finish, y, h, List.append_assoc, axis_segment_self]

  have ground_north (q : Pt)
      (hq : q ∈ axisSegment (3, h, 0) (3, 19, 0)) :
      h < q.2.1 ∧ q.2.1 ≤ 19 ∧ q.1 = 3 ∧ q.2.2 = 0 := by
    by_cases hlt : h < 19
    · exact guide_north_bounds 3 0 h 19 hlt q hq
    · have heq : h = 19 := by omega
      rw [heq] at hq
      simp [axis_segment_self] at hq

  have inlet_region (q : Pt) (hq : q ∈ inlet) :
      q.1 = 0 ∧
      ((q.2.2 = 1 ∧ q.2.1 = y) ∨
       (q.2.2 = 2 ∧ y ≤ q.2.1 ∧ q.2.1 ≤ h)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (0, y, 0) (0, y, 2) ++
      axisSegment (0, y, 2) (0, h, 2) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have hbound := guide_up_bounds 0 y 0 2 (by omega) (x, t, z) ha
      change 0 < z ∧ z ≤ 2 ∧ x = 0 ∧ t = y at hbound
      change x = 0 ∧ ((z = 1 ∧ t = y) ∨
        (z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega
    · have hbound := guide_north_bounds 0 2 y h hyh (x, t, z) hb
      change y < t ∧ t ≤ h ∧ x = 0 ∧ z = 2 at hbound
      change x = 0 ∧ ((z = 1 ∧ t = y) ∨
        (z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega

  have high_region (q : Pt) (hq : q ∈ high) :
      (1 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2.1 = h ∧ q.2.2 = 2) ∨
      (q.1 = 2 ∧ q.2.1 = h ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (0, h, 2) (2, h, 2) ++
      axisSegment (2, h, 2) (2, h, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have hbound := guide_east_bounds 0 2 h 2 (by omega) (x, t, z) ha
      change 0 < x ∧ x ≤ 2 ∧ t = h ∧ z = 2 at hbound
      change (1 ≤ x ∧ x ≤ 2 ∧ t = h ∧ z = 2) ∨
        (x = 2 ∧ t = h ∧ 0 ≤ z ∧ z ≤ 1)
      omega
    · have hbound := guide_down_bounds 2 h 0 2 (by omega) (x, t, z) hb
      change 0 ≤ z ∧ z < 2 ∧ x = 2 ∧ t = h at hbound
      change (1 ≤ x ∧ x ≤ 2 ∧ t = h ∧ z = 2) ∨
        (x = 2 ∧ t = h ∧ 0 ≤ z ∧ z ≤ 1)
      omega

  have ground_region (q : Pt) (hq : q ∈ ground) :
      q.1 = 3 ∧ h ≤ q.2.1 ∧ q.2.1 ≤ 19 ∧ q.2.2 = 0 := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (2, h, 0) (3, h, 0) ++
      axisSegment (3, h, 0) (3, 19, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := unit_east_endpoint 2 h 0 (x, t, z) ha
      simp only [Prod.mk.injEq] at he
      change x = 3 ∧ h ≤ t ∧ t ≤ 19 ∧ z = 0
      omega
    · have he := ground_north (x, t, z) hb
      change h < t ∧ t ≤ 19 ∧ x = 3 ∧ z = 0 at he
      change x = 3 ∧ h ≤ t ∧ t ≤ 19 ∧ z = 0
      omega

  have rise_region (q : Pt) (hq : q ∈ rise) :
      q.1 = 3 ∧ q.2.1 = 19 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ 3 := by
    rcases q with ⟨x, t, z⟩
    have hb := guide_up_bounds 3 19 0 3 (by omega) (x, t, z) hq
    change 0 < z ∧ z ≤ 3 ∧ x = 3 ∧ t = 19 at hb
    change x = 3 ∧ t = 19 ∧ 1 ≤ z ∧ z ≤ 3
    omega

  have finish_region (q : Pt) (hq : q ∈ finish) :
      q.1 = 3 ∧
      ((q.2.2 = 3 ∧ 1 ≤ q.2.1 ∧ q.2.1 < 19) ∨
       (q.2.1 = 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 2)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (3, 19, 3) (3, 1, 3) ++
      axisSegment (3, 1, 3) (3, 1, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := guide_south_bounds 3 3 1 19 (by omega) (x, t, z) ha
      change 1 ≤ t ∧ t < 19 ∧ x = 3 ∧ z = 3 at he
      change x = 3 ∧ ((z = 3 ∧ 1 ≤ t ∧ t < 19) ∨
        (t = 1 ∧ 0 ≤ z ∧ z ≤ 2))
      omega
    · have he := guide_down_bounds 3 1 0 3 (by omega) (x, t, z) hb
      change 0 ≤ z ∧ z < 3 ∧ x = 3 ∧ t = 1 at he
      change x = 3 ∧ ((z = 3 ∧ 1 ≤ t ∧ t < 19) ∨
        (t = 1 ∧ 0 ≤ z ∧ z ≤ 2))
      omega

  -- Each phase itself is simple; shared waypoints are excluded at the
  -- starts of later half-open segments.
  have inlet_nodup : inlet.Nodup := by
    change (axisSegment (0, y, 0) (0, y, 2) ++
      axisSegment (0, y, 2) (0, h, 2)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hleft := guide_up_bounds 0 y 0 2 (by omega) (x, t, z) ha
    have hright := guide_north_bounds 0 2 y h hyh (x, t, z) hb
    change 0 < z ∧ z ≤ 2 ∧ x = 0 ∧ t = y at hleft
    change y < t ∧ t ≤ h ∧ x = 0 ∧ z = 2 at hright
    omega

  have high_nodup : high.Nodup := by
    change (axisSegment (0, h, 2) (2, h, 2) ++
      axisSegment (2, h, 2) (2, h, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hleft := guide_east_bounds 0 2 h 2 (by omega) (x, t, z) ha
    have hright := guide_down_bounds 2 h 0 2 (by omega) (x, t, z) hb
    change 0 < x ∧ x ≤ 2 ∧ t = h ∧ z = 2 at hleft
    change 0 ≤ z ∧ z < 2 ∧ x = 2 ∧ t = h at hright
    omega

  have ground_nodup : ground.Nodup := by
    change (axisSegment (2, h, 0) (3, h, 0) ++
      axisSegment (3, h, 0) (3, 19, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have he := unit_east_endpoint 2 h 0 (x, t, z) ha
    simp only [Prod.mk.injEq] at he
    have hn := ground_north (x, t, z) hb
    change h < t ∧ t ≤ 19 ∧ x = 3 ∧ z = 0 at hn
    omega

  have rise_nodup : rise.Nodup := axisSegment_nodup _ _

  have finish_nodup : finish.Nodup := by
    change (axisSegment (3, 19, 3) (3, 1, 3) ++
      axisSegment (3, 1, 3) (3, 1, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hs := guide_south_bounds 3 3 1 19 (by omega) (x, t, z) ha
    have hd := guide_down_bounds 3 1 0 3 (by omega) (x, t, z) hb
    change 1 ≤ t ∧ t < 19 ∧ x = 3 ∧ z = 3 at hs
    change 0 ≤ z ∧ z < 3 ∧ x = 3 ∧ t = 1 at hd
    omega

  -- The coordinate regions remain disjoint under concatenation.
  have inlet_high_nodup : (inlet ++ high).Nodup := by
    apply nodup_append_fresh inlet_nodup high_nodup
    intro q hi hh'
    have ha := inlet_region q hi
    have hb := high_region q hh'
    omega

  have inlet_high_ground_nodup : ((inlet ++ high) ++ ground).Nodup := by
    apply nodup_append_fresh inlet_high_nodup ground_nodup
    intro q hprefix hg
    have hc := ground_region q hg
    rcases List.mem_append.mp hprefix with hi | hh'
    · have ha := inlet_region q hi
      omega
    · have ha := high_region q hh'
      omega

  have inlet_high_ground_rise_nodup :
      (((inlet ++ high) ++ ground) ++ rise).Nodup := by
    apply nodup_append_fresh inlet_high_ground_nodup rise_nodup
    intro q hprefix hr
    have hc := rise_region q hr
    rcases List.mem_append.mp hprefix with hprefix | hg
    · rcases List.mem_append.mp hprefix with hi | hh'
      · have ha := inlet_region q hi
        omega
      · have ha := high_region q hh'
        omega
    · have ha := ground_region q hg
      omega

  have all_nodup :
      ((((inlet ++ high) ++ ground) ++ rise) ++ finish).Nodup := by
    apply nodup_append_fresh inlet_high_ground_rise_nodup finish_nodup
    intro q hprefix hf
    have hc := finish_region q hf
    rcases List.mem_append.mp hprefix with hprefix | hr
    · rcases List.mem_append.mp hprefix with hprefix | hg
      · rcases List.mem_append.mp hprefix with hi | hh'
        · have ha := inlet_region q hi
          omega
        · have ha := high_region q hh'
          omega
      · have ha := ground_region q hg
        omega
    · have ha := rise_region q hr
      omega

  constructor
  · change (polyFrom (0, y, 0) (storeCorners false b bp)).Nodup
    rw [source_eq]
    simpa only [List.append_assoc] using all_nodup
  · intro q hq
    change q ∈ polyFrom (0, y, 0) (storeCorners false b bp) at hq
    rw [source_eq] at hq
    change q.1 ≤ 3 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = y) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1))
    have hq_normal : q ∈ (inlet ++ (high ++ (ground ++ (rise ++ finish)))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hi | hrest
    · have ha := inlet_region q hi
      omega
    · rcases List.mem_append.mp hrest with hh' | hrest
      · have ha := high_region q hh'
        omega
      · rcases List.mem_append.mp hrest with hg | hrest
        · have ha := ground_region q hg
          omega
        · rcases List.mem_append.mp hrest with hr | hf
          · have ha := rise_region q hr
            omega
          · have ha := finish_region q hf
            omega

theorem odd_store_phase (b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0) (storeCorners true b bp)).Nodup ∧
    ∀ q : Pt,
      q ∈ polyFrom (0, if b then 3 else -1, 0) (storeCorners true b bp) →
      q.1 ≤ 5 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  have hyh : y < h := by
    dsimp [y, h]
    cases b <;> cases bp <;> omega
  have hh : 17 ≤ h ∧ h < 20 := by
    dsimp [h]
    cases bp <;> omega

  -- The four short/long legs of the inlet duct.
  let mouth : List Pt := axisSegment (0, y, 0) (0, y, 1)
  let west : List Pt := axisSegment (0, y, 1) (-1, y, 1)
  let up : List Pt := axisSegment (-1, y, 1) (-1, y, 2)
  let climb : List Pt := axisSegment (-1, y, 2) (-1, h, 2)
  let inlet : List Pt := mouth ++ west ++ up ++ climb

  -- Upper elbow, rightward bridge, drop and eastward high-ground turn.
  let upper_down : List Pt := axisSegment (-1, h, 2) (-1, h, 1)
  let upper_east : List Pt := axisSegment (-1, h, 1) (2, h, 1)
  let ground_down : List Pt := axisSegment (2, h, 1) (2, h, 0)
  let ground_east : List Pt := axisSegment (2, h, 0) (4, h, 0)
  let upper : List Pt :=
    upper_down ++ upper_east ++ ground_down ++ ground_east

  let rise : List Pt :=
    axisSegment (4, h, 0) (4, h, 3) ++
    axisSegment (4, h, 3) (4, 20, 3)
  let return_run : List Pt :=
    axisSegment (4, 20, 3) (5, 20, 3) ++
    axisSegment (5, 20, 3) (5, 1, 3)
  let finish : List Pt := axisSegment (5, 1, 3) (5, 1, 0)

  have source_eq :
      polyFrom (0, y, 0) (storeCorners true b bp) =
        inlet ++ upper ++ rise ++ return_run ++ finish := by
    simp [storeCorners, polyFrom, inlet, upper, mouth, west, up, climb,
      upper_down, upper_east, ground_down, ground_east,
      rise, return_run, finish, y, h, List.append_assoc]

  have inlet_region (q : Pt) (hq : q ∈ inlet) :
      -1 ≤ q.1 ∧ q.1 ≤ 0 ∧
      ((q.2.1 = y ∧ q.2.2 = 1) ∨
       (q.1 = -1 ∧ q.2.2 = 2 ∧ y ≤ q.2.1 ∧ q.2.1 ≤ h)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ mouth ++ west ++ up ++ climb at hq
    have hq_normal : (x, t, z) ∈ (mouth ++ (west ++ (up ++ climb))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hm | hrest
    · have he := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
      change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at he
      change -1 ≤ x ∧ x ≤ 0 ∧
        ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega
    · rcases List.mem_append.mp hrest with hw | hrest
      · have he := unit_west_endpoint 0 y 1 (x, t, z) hw
        simp only [Prod.mk.injEq] at he
        change -1 ≤ x ∧ x ≤ 0 ∧
          ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
        omega
      · rcases List.mem_append.mp hrest with hu | hc
        · have he := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
          change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at he
          change -1 ≤ x ∧ x ≤ 0 ∧
            ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
          omega
        · have he := guide_north_bounds (-1) 2 y h hyh (x, t, z) hc
          change y < t ∧ t ≤ h ∧ x = -1 ∧ z = 2 at he
          change -1 ≤ x ∧ x ≤ 0 ∧
            ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
          omega

  have upper_region (q : Pt) (hq : q ∈ upper) :
      q.2.1 = h ∧
      ((-1 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2.2 = 1) ∨
       (2 ≤ q.1 ∧ q.1 ≤ 4 ∧ q.2.2 = 0)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈
      upper_down ++ upper_east ++ ground_down ++ ground_east at hq
    have hq_normal : (x, t, z) ∈ (upper_down ++ (upper_east ++ (ground_down ++ ground_east))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hd | hrest
    · have hb := unit_down_endpoint (-1) h 2 (x, t, z) hd
      simp only [Prod.mk.injEq] at hb
      change t = h ∧
        ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
         (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
      omega
    · rcases List.mem_append.mp hrest with he | hrest
      · have hb := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
        change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at hb
        change t = h ∧
          ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
           (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
        omega
      · rcases List.mem_append.mp hrest with hg | ht
        · have hb := unit_down_endpoint 2 h 1 (x, t, z) hg
          simp only [Prod.mk.injEq] at hb
          change t = h ∧
            ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
             (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
          omega
        · have hb := guide_east_bounds 2 4 h 0 (by omega) (x, t, z) ht
          change 2 < x ∧ x ≤ 4 ∧ t = h ∧ z = 0 at hb
          change t = h ∧
            ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
             (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
          omega

  have rise_region (q : Pt) (hq : q ∈ rise) :
      q.1 = 4 ∧
      ((q.2.1 = h ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ 3) ∨
       (q.2.2 = 3 ∧ h < q.2.1 ∧ q.2.1 ≤ 20)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (4, h, 0) (4, h, 3) ++
      axisSegment (4, h, 3) (4, 20, 3) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := guide_up_bounds 4 h 0 3 (by omega) (x, t, z) ha
      change 0 < z ∧ z ≤ 3 ∧ x = 4 ∧ t = h at he
      change x = 4 ∧ ((t = h ∧ 1 ≤ z ∧ z ≤ 3) ∨
        (z = 3 ∧ h < t ∧ t ≤ 20))
      omega
    · have he := guide_north_bounds 4 3 h 20 (by omega) (x, t, z) hb
      change h < t ∧ t ≤ 20 ∧ x = 4 ∧ z = 3 at he
      change x = 4 ∧ ((t = h ∧ 1 ≤ z ∧ z ≤ 3) ∨
        (z = 3 ∧ h < t ∧ t ≤ 20))
      omega

  have return_region (q : Pt) (hq : q ∈ return_run) :
      q.1 = 5 ∧ q.2.2 = 3 ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ 20 := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (4, 20, 3) (5, 20, 3) ++
      axisSegment (5, 20, 3) (5, 1, 3) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := unit_east_endpoint 4 20 3 (x, t, z) ha
      simp only [Prod.mk.injEq] at he
      change x = 5 ∧ z = 3 ∧ 1 ≤ t ∧ t ≤ 20
      omega
    · have he := guide_south_bounds 5 3 1 20 (by omega) (x, t, z) hb
      change 1 ≤ t ∧ t < 20 ∧ x = 5 ∧ z = 3 at he
      change x = 5 ∧ z = 3 ∧ 1 ≤ t ∧ t ≤ 20
      omega

  have finish_region (q : Pt) (hq : q ∈ finish) :
      q.1 = 5 ∧ q.2.1 = 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 2 := by
    rcases q with ⟨x, t, z⟩
    have he := guide_down_bounds 5 1 0 3 (by omega) (x, t, z) hq
    change 0 ≤ z ∧ z < 3 ∧ x = 5 ∧ t = 1 at he
    change x = 5 ∧ t = 1 ∧ 0 ≤ z ∧ z ≤ 2
    omega

  -- Inlet is a monotone west elbow followed by a strict north ascent.
  have mouth_west_nodup : (mouth ++ west).Nodup := by
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hm hw
    rcases q with ⟨x, t, z⟩
    have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
    have hb := unit_west_endpoint 0 y 1 (x, t, z) hw
    change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
    simp only [Prod.mk.injEq] at hb
    omega

  have mouth_west_up_nodup : ((mouth ++ west) ++ up).Nodup := by
    apply nodup_append_fresh mouth_west_nodup (axisSegment_nodup _ _)
    intro q hprefix hu
    rcases q with ⟨x, t, z⟩
    have hc := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
    change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at hc
    rcases List.mem_append.mp hprefix with hm | hw
    · have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
      change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
      omega
    · have ha := unit_west_endpoint 0 y 1 (x, t, z) hw
      simp only [Prod.mk.injEq] at ha
      omega

  have inlet_nodup : inlet.Nodup := by
    have hr : (((mouth ++ west) ++ up) ++ climb).Nodup := by
      apply nodup_append_fresh mouth_west_up_nodup (axisSegment_nodup _ _)
      intro q hprefix hc
      rcases q with ⟨x, t, z⟩
      have hn := guide_north_bounds (-1) 2 y h hyh (x, t, z) hc
      change y < t ∧ t ≤ h ∧ x = -1 ∧ z = 2 at hn
      rcases List.mem_append.mp hprefix with hprefix | hu
      · rcases List.mem_append.mp hprefix with hm | hw
        · have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
          change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
          omega
        · have ha := unit_west_endpoint 0 y 1 (x, t, z) hw
          simp only [Prod.mk.injEq] at ha
          omega
      · have ha := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
        change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at ha
        omega
    change (mouth ++ west ++ up ++ climb).Nodup
    simpa only [List.append_assoc] using hr

  -- Upper duct changes from z=1 to z=0 before the high-ground east run.
  have upper_down_east_nodup : (upper_down ++ upper_east).Nodup := by
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hd he
    rcases q with ⟨x, t, z⟩
    have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
    have hb := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
    simp only [Prod.mk.injEq] at ha
    change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at hb
    omega

  have upper_down_east_ground_nodup :
      ((upper_down ++ upper_east) ++ ground_down).Nodup := by
    apply nodup_append_fresh upper_down_east_nodup (axisSegment_nodup _ _)
    intro q hprefix hg
    rcases q with ⟨x, t, z⟩
    have hc := unit_down_endpoint 2 h 1 (x, t, z) hg
    simp only [Prod.mk.injEq] at hc
    rcases List.mem_append.mp hprefix with hd | he
    · have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
      simp only [Prod.mk.injEq] at ha
      omega
    · have ha := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
      change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at ha
      omega

  have upper_nodup : upper.Nodup := by
    have hr :
        (((upper_down ++ upper_east) ++ ground_down) ++ ground_east).Nodup := by
      apply nodup_append_fresh upper_down_east_ground_nodup (axisSegment_nodup _ _)
      intro q hprefix he
      rcases q with ⟨x, t, z⟩
      have hc := guide_east_bounds 2 4 h 0 (by omega) (x, t, z) he
      change 2 < x ∧ x ≤ 4 ∧ t = h ∧ z = 0 at hc
      rcases List.mem_append.mp hprefix with hprefix | hg
      · rcases List.mem_append.mp hprefix with hd | he'
        · have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
          simp only [Prod.mk.injEq] at ha
          omega
        · have ha := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he'
          change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at ha
          omega
      · have ha := unit_down_endpoint 2 h 1 (x, t, z) hg
        simp only [Prod.mk.injEq] at ha
        omega
    change (upper_down ++ upper_east ++ ground_down ++ ground_east).Nodup
    simpa only [List.append_assoc] using hr

  have rise_nodup : rise.Nodup := by
    change (axisSegment (4, h, 0) (4, h, 3) ++
      axisSegment (4, h, 3) (4, 20, 3)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hu hn
    rcases q with ⟨x, t, z⟩
    have ha := guide_up_bounds 4 h 0 3 (by omega) (x, t, z) hu
    have hb := guide_north_bounds 4 3 h 20 (by omega) (x, t, z) hn
    change 0 < z ∧ z ≤ 3 ∧ x = 4 ∧ t = h at ha
    change h < t ∧ t ≤ 20 ∧ x = 4 ∧ z = 3 at hb
    omega

  have return_nodup : return_run.Nodup := by
    change (axisSegment (4, 20, 3) (5, 20, 3) ++
      axisSegment (5, 20, 3) (5, 1, 3)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q he hs
    rcases q with ⟨x, t, z⟩
    have ha := unit_east_endpoint 4 20 3 (x, t, z) he
    have hb := guide_south_bounds 5 3 1 20 (by omega) (x, t, z) hs
    simp only [Prod.mk.injEq] at ha
    change 1 ≤ t ∧ t < 20 ∧ x = 5 ∧ z = 3 at hb
    omega

  have finish_nodup : finish.Nodup := axisSegment_nodup _ _

  -- The five coordinate ducts are mutually disjoint.
  have inlet_upper_nodup : (inlet ++ upper).Nodup := by
    apply nodup_append_fresh inlet_nodup upper_nodup
    intro q hi hu
    have ha := inlet_region q hi
    have hb := upper_region q hu
    omega

  have inlet_upper_rise_nodup : ((inlet ++ upper) ++ rise).Nodup := by
    apply nodup_append_fresh inlet_upper_nodup rise_nodup
    intro q hprefix hr
    have hc := rise_region q hr
    rcases List.mem_append.mp hprefix with hi | hu
    · have ha := inlet_region q hi
      omega
    · have ha := upper_region q hu
      omega

  have inlet_upper_rise_return_nodup :
      (((inlet ++ upper) ++ rise) ++ return_run).Nodup := by
    apply nodup_append_fresh inlet_upper_rise_nodup return_nodup
    intro q hprefix hr
    have hc := return_region q hr
    rcases List.mem_append.mp hprefix with hprefix | hs
    · rcases List.mem_append.mp hprefix with hi | hu
      · have ha := inlet_region q hi
        omega
      · have ha := upper_region q hu
        omega
    · have ha := rise_region q hs
      omega

  have all_nodup :
      ((((inlet ++ upper) ++ rise) ++ return_run) ++ finish).Nodup := by
    apply nodup_append_fresh inlet_upper_rise_return_nodup finish_nodup
    intro q hprefix hf
    have hc := finish_region q hf
    rcases List.mem_append.mp hprefix with hprefix | hr
    · rcases List.mem_append.mp hprefix with hprefix | hs
      · rcases List.mem_append.mp hprefix with hi | hu
        · have ha := inlet_region q hi
          omega
        · have ha := upper_region q hu
          omega
      · have ha := rise_region q hs
        omega
    · have ha := return_region q hr
      omega

  constructor
  · change (polyFrom (0, y, 0) (storeCorners true b bp)).Nodup
    rw [source_eq]
    simpa only [List.append_assoc] using all_nodup
  · intro q hq
    change q ∈ polyFrom (0, y, 0) (storeCorners true b bp) at hq
    rw [source_eq] at hq
    change q.1 ≤ 5 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = y) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1))
    have hq_normal : q ∈ (inlet ++ (upper ++ (rise ++ (return_run ++ finish)))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hi | hrest
    · have ha := inlet_region q hi
      omega
    · rcases List.mem_append.mp hrest with hu | hrest
      · have ha := upper_region q hu
        omega
      · rcases List.mem_append.mp hrest with hr | hrest
        · have ha := rise_region q hr
          omega
        · rcases List.mem_append.mp hrest with hs | hf
          · have ha := return_region q hs
            omega
          · have ha := finish_region q hf
            omega

/-- Simplicity of the store phase for either source parity. -/
theorem store_phase_nodup (odd b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0)
      (storeCorners odd b bp)).Nodup := by
  cases odd
  · exact (even_store_phase b bp).1
  · exact (odd_store_phase b bp).1

theorem store_phase_region (odd b bp : Bool) (q : Pt)
    (hq : q ∈ polyFrom (0, if b then 3 else -1, 0)
      (storeCorners odd b bp)) :
    q.1 ≤ (if odd then 5 else 3) ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  cases odd
  · exact (even_store_phase b bp).2 q hq
  · exact (odd_store_phase b bp).2 q hq

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

/-- Every station cell lies in one of its run boxes. -/
theorem cover_S (odd : Bool) (d : Bits) : Cover ((cbpLevel odd).S d) (segsS odd d) := by
  change Cover (slotPts 0 odd d.1 d.2.1) (cornerBoxes (stationCorners odd d.1 d.2.1))
  rw [slotPts_polyline]
  exact cover_polyline _

theorem last_polyline : cbpLst = polyline lastCorners := by
  rfl

theorem middle_polyline : cbpNL = polyline middleCorners := by
  rfl

theorem head_polyline : cbpFst = polyline headCorners := by
  rfl

theorem cover_Fst (odd : Bool) : Cover (cbpLevel odd).Fst segsFst := by
  change Cover cbpFst (cornerBoxes headCorners)
  rw [head_polyline]
  exact cover_polyline _

theorem cover_NL (odd : Bool) : Cover (cbpLevel odd).NL segsNL := by
  change Cover cbpNL (cornerBoxes middleCorners)
  rw [middle_polyline]
  exact cover_polyline _

theorem cover_Lst (odd : Bool) : Cover (cbpLevel odd).Lst segsLst := by
  change Cover cbpLst (cornerBoxes lastCorners)
  rw [last_polyline]
  exact cover_polyline _

theorem in_box_of_segment_box {a b q : Pt}
    (ha : InBox a) (hb : InBox b)
    (hq : Tile.Checker.SegmentBoxes.inBoxB
      (Tile.Checker.SegmentBoxes.segBox a b) q = true) : InBox q := by
  rcases ha with ⟨haxlo, haxhi, haylo, hayhi, hazlo, hazhi⟩
  rcases hb with ⟨hbxlo, hbxhi, hbylo, hbyhi, hbzlo, hbzhi⟩
  rcases (Tile.Checker.SegmentBoxes.inBoxB_iff _ _).mp hq with
    ⟨⟨⟨⟨⟨hxlo, hxhi⟩, hylo⟩, hyhi⟩, hzlo⟩, hzhi⟩
  change min a.1 b.1 ≤ q.1 at hxlo
  change q.1 ≤ max a.1 b.1 at hxhi
  change min a.2.1 b.2.1 ≤ q.2.1 at hylo
  change q.2.1 ≤ max a.2.1 b.2.1 at hyhi
  change min a.2.2 b.2.2 ≤ q.2.2 at hzlo
  change q.2.2 ≤ max a.2.2 b.2.2 at hzhi
  have hxmin : -3 ≤ min a.1 b.1 := le_min haxlo hbxlo
  have hxmax : max a.1 b.1 ≤ 32 := max_le haxhi hbxhi
  have hymin : -1 ≤ min a.2.1 b.2.1 := le_min haylo hbylo
  have hymax : max a.2.1 b.2.1 ≤ 25 := max_le hayhi hbyhi
  have hzmin : -44 ≤ min a.2.2 b.2.2 := le_min hazlo hbzlo
  have hzmax : max a.2.2 b.2.2 ≤ 18 := max_le hazhi hbzhi
  unfold InBox
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- A source corner chain bounded in InBox has every corner-segment box
bounded there too. Induction visits only the corner chain. -/
theorem in_box_of_corner_boxes :
    ∀ xs : List Pt, (∀ p ∈ xs, InBox p) →
      ∀ box ∈ Tile.Checker.SegmentBoxes.cornerBoxes xs,
        ∀ q, Tile.Checker.SegmentBoxes.inBoxB box q = true → InBox q
  | [], _, box, hbox, _, _ => by
      simp [Tile.Checker.SegmentBoxes.cornerBoxes] at hbox
  | [a], hall, box, hbox, q, hq => by
      simp only [Tile.Checker.SegmentBoxes.cornerBoxes,
        List.mem_singleton] at hbox
      subst box
      have ha : InBox a := hall a (by simp)
      exact in_box_of_segment_box ha ha hq
  | a :: b :: rest, hall, box, hbox, q, hq => by
      have ha : InBox a := hall a (by simp)
      have hb : InBox b := hall b (by simp)
      have htail : ∀ p ∈ b :: rest, InBox p := by
        intro p hp
        exact hall p (List.mem_cons.mpr (Or.inr hp))
      simp only [Tile.Checker.SegmentBoxes.cornerBoxes,
        List.mem_cons] at hbox
      rcases hbox with rfl | hother
      · exact in_box_of_segment_box ha hb hq
      · exact in_box_of_corner_boxes (b :: rest) htail box hother q hq

/-- A covered point inherits the coordinate bound from source corners.
The Boolean check is discharged by membership, not by evaluating its list. -/
theorem boxB_of_corner_cover {A xs : List Pt}
    (hcover : Tile.Checker.SegmentBoxes.Cover A
      (Tile.Checker.SegmentBoxes.cornerBoxes xs))
    (hall : ∀ p ∈ xs, InBox p) : boxB A = true := by
  unfold boxB
  apply List.all_eq_true.mpr
  intro q hq
  simp only [decide_eq_true_eq]
  obtain ⟨box, hbox, hqbox⟩ := hcover q hq
  exact in_box_of_corner_boxes xs hall box hbox q hqbox

/-- Convex source-corner containment, through the existing polyline cover. -/
theorem boxB_polyline_of_corners (xs : List Pt)
    (hall : ∀ p ∈ xs, InBox p) : boxB (polyline xs) = true :=
  boxB_of_corner_cover (cover_polyline xs) hall

/-- Source reader corners, with only the input-bit choice. -/
theorem reader_corners_in_box (b : Bool) :
    ∀ p ∈ readerCorners b, InBox p := by
  cases b <;> simp [readerCorners, InBox]

/-- Source store corners, including both parity paths and the odd elbow. -/
theorem store_corners_in_box (odd b bp : Bool) :
    ∀ p ∈ storeCorners odd b bp, InBox p := by
  cases odd <;> cases b <;> cases bp <;>
    simp [storeCorners, InBox]

theorem guide_corners_in_box :
    ∀ p ∈ guideCorners, InBox p := by
  simp [guideCorners, InBox]

theorem station_corners_in_box (odd b bp : Bool) :
    ∀ p ∈ stationCorners odd b bp, InBox p := by
  intro p hp
  simp only [stationCorners, List.mem_append] at hp
  rcases hp with (hr | hs) | hg
  · exact reader_corners_in_box b p hr
  · exact store_corners_in_box odd b bp p hs
  · exact guide_corners_in_box p hg

theorem head_corners_in_box :
    ∀ p ∈ headCorners, InBox p := by
  simp [headCorners, InBox]

theorem middle_corners_in_box :
    ∀ p ∈ middleCorners, InBox p := by
  simp [middleCorners, InBox]

theorem last_corners_in_box :
    ∀ p ∈ lastCorners, InBox p := by
  simp [lastCorners, InBox]

/-- Points in a ground corridor stay below its coordinate ceilings. -/
theorem poly_from_ground_profile :
    ∀ (corners : List Pt) (start : Pt),
      (start.1 ≤ 2 ∧ start.2.1 ≤ 3 ∧ start.2.2 = 0) →
      (∀ c ∈ corners, c.1 ≤ 2 ∧ c.2.1 ≤ 3 ∧ c.2.2 = 0) →
      ∀ (q : Pt), q ∈ polyFrom start corners →
        q.1 ≤ 2 ∧ q.2.1 ≤ 3 ∧ q.2.2 = 0 := by
  intro corners
  induction corners with
  | nil =>
      intro start hs hc q hq
      simp only [polyFrom, List.not_mem_nil] at hq
  | cons next rest ih =>
      intro start hs hc q hq
      have hn : next.1 ≤ 2 ∧ next.2.1 ≤ 3 ∧ next.2.2 = 0 :=
        hc next (by simp)
      have ht : ∀ c ∈ rest, c.1 ≤ 2 ∧ c.2.1 ≤ 3 ∧ c.2.2 = 0 := by
        intro c hm
        exact hc c (by simp [hm])
      change q ∈ axisSegment start next ++ polyFrom next rest at hq
      rcases List.mem_append.mp hq with hseg | htail
      · have hbox := axisSegment_inBox start next q hseg
        have hxmax : max start.1 next.1 ≤ 2 := max_le hs.1 hn.1
        have hymax : max start.2.1 next.2.1 ≤ 3 :=
          max_le hs.2.1 hn.2.1
        have hzmin : min start.2.2 next.2.2 = 0 := by
          simp [hs.2.2, hn.2.2]
        have hzmax : max start.2.2 next.2.2 = 0 := by
          simp [hs.2.2, hn.2.2]
        simp only [Tile.Geometry.Segments.InBox, hzmin, hzmax] at hbox
        omega
      · exact ih next hn ht q htail

/-- The reader's upper rail and ground corridor have distinct heights. -/
theorem reader_phase_profile (b : Bool) (q : Pt)
    (hq : q ∈ polyline (readerCorners b)) :
    (q.2.2 = 1 ∧ q.2.1 = 1 ∧ q.1 ≤ 1) ∨
    (q.2.2 = 0 ∧ q.1 ≤ 2 ∧ q.2.1 ≤ 3) := by
  let y : Int := if b then 3 else -1
  let c : Int := if b then 2 else 0
  let ground : List Pt := (readerCorners b).drop 3
  change q ∈ ((-1, 1, 1) : Pt) ::
    (axisSegment (-1, 1, 1) (1, 1, 1) ++
      (axisSegment (1, 1, 1) (1, 1, 0) ++
        polyFrom (1, 1, 0) ground)) at hq
  rcases List.mem_cons.mp hq with hpoint | htail
  · subst q
    left
    exact ⟨rfl, rfl, by change (-1 : Int) ≤ 1; omega⟩
  · rcases List.mem_append.mp htail with heast | htail
    · have he := guide_east_bounds (-1) 1 1 1 (by omega) q heast
      rcases he with ⟨_, hx, hy, hz⟩
      exact Or.inl ⟨hz, hy, hx⟩
    · rcases List.mem_append.mp htail with hdown | hground
      · have hd := guide_down_bounds 1 1 0 1 (by omega) q hdown
        rcases hd with ⟨hzlo, hzhi, hx, hy⟩
        right
        exact ⟨by omega, by omega, by omega⟩
      · have hcorners :
            ∀ a ∈ ground, a.1 ≤ 2 ∧ a.2.1 ≤ 3 ∧ a.2.2 = 0 := by
          change ∀ a ∈ [((2 : Int), (1 : Int), (0 : Int)), (2, if b then 2 else 0, 0),
              (1, if b then 2 else 0, 0), (1, if b then 3 else -1, 0), (0, if b then 3 else -1, 0)],
            a.1 ≤ 2 ∧ a.2.1 ≤ 3 ∧ a.2.2 = 0
          cases b <;> decide
        have hstart :
            ((1, 1, 0) : Pt).1 ≤ 2 ∧
            ((1, 1, 0) : Pt).2.1 ≤ 3 ∧
            ((1, 1, 0) : Pt).2.2 = 0 := by
          change (1 : Int) ≤ 2 ∧ (1 : Int) ≤ 3 ∧ (0 : Int) = 0
          omega
        have hg := poly_from_ground_profile ground (1, 1, 0)
          hstart hcorners q hground
        exact Or.inr ⟨hg.2.2, hg.1, hg.2.1⟩

/-- A polyline through corners east of a bound stays east of it. -/
theorem poly_from_x_lower :
    ∀ (corners : List Pt) (start : Pt) (floor : Int),
      floor ≤ start.1 →
      (∀ c ∈ corners, floor ≤ c.1) →
      ∀ (q : Pt), q ∈ polyFrom start corners → floor ≤ q.1 := by
  intro corners
  induction corners with
  | nil =>
      intro start floor hs hc q hq
      simp only [polyFrom, List.not_mem_nil] at hq
  | cons next rest ih =>
      intro start floor hs hc q hq
      have hn : floor ≤ next.1 := hc next (by simp)
      have ht : ∀ c ∈ rest, floor ≤ c.1 := by
        intro c hm
        exact hc c (by simp [hm])
      change q ∈ axisSegment start next ++ polyFrom next rest at hq
      rcases List.mem_append.mp hq with hseg | htail
      · have hbox := axisSegment_inBox start next q hseg
        have hmin : floor ≤ min start.1 next.1 := le_min hs hn
        simp only [Tile.Geometry.Segments.InBox] at hbox
        omega
      · exact ih next floor hn ht q htail

/-- Every point of the guide after its entrance is east of its start. -/
theorem guide_phase_strict_x (start_x : Int) (hstart : start_x < 12)
    (q : Pt) (hq : q ∈ polyFrom (start_x, 1, 0) guideCorners) :
    start_x < q.1 := by
  let tail : List Pt := guideCorners.tail
  change q ∈ axisSegment (start_x, 1, 0) (12, 1, 0) ++
    polyFrom (12, 1, 0) tail at hq
  rcases List.mem_append.mp hq with hfirst | htail
  · exact (guide_east_bounds start_x 12 1 0 hstart q hfirst).1
  · have hcorners : ∀ a ∈ tail, 12 ≤ a.1 := by
      change ∀ a ∈ [((12 : Int), (6 : Int), (0 : Int)), (12, 6, 7), (31, 6, 7),
          (31, 9, 7), (31, 9, 6), (31, 7, 6),
          (26, 7, 6), (26, 7, 0), (26, 1, 0),
          (31, 1, 0)], (12 : Int) ≤ a.1
      decide
    have hx : 12 ≤ q.1 :=
      poly_from_x_lower tail (12, 1, 0) 12
        (by change (12 : Int) ≤ 12; omega) hcorners q htail
    omega

/-- Interpolation of the station is the concatenation of its source phases. -/
theorem station_phase_split (odd b bp : Bool) :
    polyline (stationCorners odd b bp) =
      polyline (readerCorners b) ++
        polyFrom (0, if b then 3 else -1, 0) (storeCorners odd b bp) ++
        polyFrom (if odd then 5 else 3, 1, 0) guideCorners := by
  cases odd <;> cases b <;> cases bp <;> rfl

/-- A station has no repeated cell by separation of its half-open runs. -/
theorem nodup_S (odd : Bool) (d : Bits) : ((cbpLevel odd).S d).Nodup := by
  rcases d with ⟨b, bp, k⟩
  let reader : List Pt := polyline (readerCorners b)
  let store : List Pt :=
    polyFrom (0, if b then 3 else -1, 0) (storeCorners odd b bp)
  let guide : List Pt :=
    polyFrom (if odd then 5 else 3, 1, 0) guideCorners
  have hread : reader.Nodup := reader_corners_nodup b
  have hstore : store.Nodup := store_phase_nodup odd b bp
  have hguide : guide.Nodup := guide_phase_nodup_station odd
  have hy_ne : (if b then (3 : Int) else -1) ≠ 1 :=
    reader_ground_levels b (if b then (3 : Int) else -1)
      (min_le_right _ _) (le_max_right _ _)
  have hend : (2 : Int) < (if odd then 5 else 3) := by
    cases odd <;> omega
  have hstart : (if odd then (5 : Int) else 3) < 12 := by
    cases odd <;> omega
  have reader_store_nodup : (reader ++ store).Nodup := by
    apply nodup_append_fresh hread hstore
    intro q hr hs
    have hp := reader_phase_profile b q hr
    have ht := store_phase_region odd b bp q hs
    rcases ht with ⟨_, _, _, hzground, hzupper⟩
    rcases hp with hupper | hground
    · rcases hupper with ⟨hz, hy, hx⟩
      have hcases := hzupper hz
      rcases hcases with hentry | hnorth | heast
      · have hyentry := hentry.1
        omega
      · omega
      · omega
    · rcases hground with ⟨hz, hx, hy⟩
      have hcases := hzground hz
      rcases hcases with hnorth | heast
      · omega
      · omega
  have station_nodup : ((reader ++ store) ++ guide).Nodup := by
    apply nodup_append_fresh reader_store_nodup hguide
    intro q hprefix hg
    have hxguide := guide_phase_strict_x
      (if odd then 5 else 3) hstart q hg
    rcases List.mem_append.mp hprefix with hr | hs
    · have hp := reader_phase_profile b q hr
      rcases hp with hupper | hground
      · have hx := hupper.2.2
        omega
      · have hx := hground.2.1
        omega
    · have hx := (store_phase_region odd b bp q hs).1
      omega
  change (slotPts 0 odd b bp).Nodup
  rw [slotPts_polyline, station_phase_split]
  simpa only [reader, store, guide, List.append_assoc] using station_nodup

theorem boxB_S (odd : Bool) (d : Bits) : boxB ((cbpLevel odd).S d) = true := by
  change boxB (slotPts 0 odd d.1 d.2.1) = true
  rw [slotPts_polyline]
  exact boxB_polyline_of_corners _
    (station_corners_in_box odd d.1 d.2.1)

theorem nodup_Fst (odd : Bool) : ((cbpLevel odd).Fst).Nodup := by
  change cbpFst.Nodup
  rw [head_polyline]
  exact Tile.Geometry.Segments.nodup_polyline (by decide +kernel) (by decide +kernel)

theorem boxB_Fst (odd : Bool) : boxB (cbpLevel odd).Fst = true := by
  change boxB cbpFst = true
  rw [head_polyline]
  exact boxB_polyline_of_corners _ head_corners_in_box

theorem nodup_NL (odd : Bool) : ((cbpLevel odd).NL).Nodup := by
  change cbpNL.Nodup
  rw [middle_polyline]
  exact Tile.Geometry.Segments.nodup_polyline (by decide +kernel) (by decide +kernel)

theorem boxB_NL (odd : Bool) : boxB (cbpLevel odd).NL = true := by
  change boxB cbpNL = true
  rw [middle_polyline]
  exact boxB_polyline_of_corners _ middle_corners_in_box

theorem nodup_Lst (odd : Bool) : ((cbpLevel odd).Lst).Nodup := by
  change cbpLst.Nodup
  rw [last_polyline]
  exact Tile.Geometry.Segments.nodup_polyline (by decide +kernel) (by decide +kernel)

theorem boxB_Lst (odd : Bool) : boxB (cbpLevel odd).Lst = true := by
  change boxB cbpLst = true
  rw [last_polyline]
  exact boxB_polyline_of_corners _ last_corners_in_box

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- **The installed CBP level is its corner geometry.** -/
theorem cbpGeom_eq (odd : Bool) : cbpGeom odd = cbpLevel odd := by
  unfold cbpGeom cbpLevel
  rw [Boxes.last_polyline, Boxes.middle_polyline, Boxes.head_polyline]
  congr 1
  funext d
  exact (Boxes.slotPts_polyline odd d.1 d.2.1).symm

theorem cbpGeom_dom (odd : Bool) : (cbpGeom odd).dom = cbpDom := rfl

theorem cbpLevel_dom (odd : Bool) : (cbpLevel odd).dom = cbpDom := by
  rw [← cbpGeom_eq]
  exact cbpGeom_dom odd

/-- `disjB` from a cell-pair fact (`disjB` keeps the pairs at offset `v`). -/
theorem _root_.Tile.Construction.Passes.Cbp.GridNodup.disjB_of_forall {A B : List Pt} {v : Pt}
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ b + v) : disjB A B v = true := by
  unfold disjB
  simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq]
  intro a ha b hb
  exact h a ha.1 b hb.1

/-- Separation of covered components implies the windowed grid separation. -/
theorem Boxes.disjB_of_covers {A B : List Pt}
    {S T : List Tile.Checker.SegmentBoxes.Box} {v : Pt}
    (hA : Tile.Checker.SegmentBoxes.Cover A S)
    (hB : Tile.Checker.SegmentBoxes.Cover B T)
    (h : Tile.Checker.SegmentBoxes.apartAllB S T v = true) : disjB A B v = true :=
  disjB_of_forall fun _ ha _ hb =>
    Tile.Checker.SegmentBoxes.ne_shift_of_covers hA hB h ha hb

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

theorem cbpGeom_ok_false : (cbpGeom false).ok = true := by
  refine LevelData.ok_of_parts (by ((
                                       (
                                           simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                               pairRight,
                                             pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                 Bool.or_eq_true,
                                             decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                           repeat' apply And.intro
                                           all_goals first
                                             | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                             | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                             | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                         first
                                                             | with_reducible exact Boxes.cover_S _ _
                                                             | with_reducible exact Boxes.cover_Fst _
                                                             | with_reducible exact Boxes.cover_NL _
                                                             | with_reducible exact Boxes.cover_Lst _)))
                                                 (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                         first
                                                             | with_reducible exact Boxes.cover_S _ _
                                                             | with_reducible exact Boxes.cover_Fst _
                                                             | with_reducible exact Boxes.cover_NL _
                                                             | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                             | with_reducible exact Boxes.nodup_S _ _
                                             | with_reducible exact Boxes.nodup_Fst _
                                             | with_reducible exact Boxes.nodup_NL _
                                             | with_reducible exact Boxes.nodup_Lst _
                                             | with_reducible exact Boxes.boxB_S _ _
                                             | with_reducible exact Boxes.boxB_Fst _
                                             | with_reducible exact Boxes.boxB_NL _
                                             | with_reducible exact Boxes.boxB_Lst _
                                             | (left; decide +kernel)
                                             | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                  first
                                                      | with_reducible exact Boxes.cover_S _ _
                                                      | with_reducible exact Boxes.cover_Fst _
                                                      | with_reducible exact Boxes.cover_NL _
                                                      | with_reducible exact Boxes.cover_Lst _)))
                                                 (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                         first
                                                             | with_reducible exact Boxes.cover_S _ _
                                                             | with_reducible exact Boxes.cover_Fst _
                                                             | with_reducible exact Boxes.cover_NL _
                                                             | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))) fun d hd => ?_
  simp only [cbpGeom_dom, cbpDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by ((
                                                         (
                                                             simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                                                 pairRight,
                                                               pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                                   Bool.or_eq_true,
                                                               decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                                             repeat' apply And.intro
                                                             all_goals first
                                                               | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                                               | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                                               | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                           first
                                                                               | with_reducible exact Boxes.cover_S _ _
                                                                               | with_reducible exact Boxes.cover_Fst _
                                                                               | with_reducible exact Boxes.cover_NL _
                                                                               | with_reducible exact Boxes.cover_Lst _)))
                                                                   (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                           first
                                                                               | with_reducible exact Boxes.cover_S _ _
                                                                               | with_reducible exact Boxes.cover_Fst _
                                                                               | with_reducible exact Boxes.cover_NL _
                                                                               | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                                               | with_reducible exact Boxes.nodup_S _ _
                                                               | with_reducible exact Boxes.nodup_Fst _
                                                               | with_reducible exact Boxes.nodup_NL _
                                                               | with_reducible exact Boxes.nodup_Lst _
                                                               | with_reducible exact Boxes.boxB_S _ _
                                                               | with_reducible exact Boxes.boxB_Fst _
                                                               | with_reducible exact Boxes.boxB_NL _
                                                               | with_reducible exact Boxes.boxB_Lst _
                                                               | (left; decide +kernel)
                                                               | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                    first
                                                                        | with_reducible exact Boxes.cover_S _ _
                                                                        | with_reducible exact Boxes.cover_Fst _
                                                                        | with_reducible exact Boxes.cover_NL _
                                                                        | with_reducible exact Boxes.cover_Lst _)))
                                                                   (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                           first
                                                                               | with_reducible exact Boxes.cover_S _ _
                                                                               | with_reducible exact Boxes.cover_Fst _
                                                                               | with_reducible exact Boxes.cover_NL _
                                                                               | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel)))))), by ((
                                                                       (
                                                                           simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                                                               pairRight,
                                                                             pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                                                 Bool.or_eq_true,
                                                                             decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                                                           repeat' apply And.intro
                                                                           all_goals first
                                                                             | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                                                             | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                                                             | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                         first
                                                                                             | with_reducible exact Boxes.cover_S _ _
                                                                                             | with_reducible exact Boxes.cover_Fst _
                                                                                             | with_reducible exact Boxes.cover_NL _
                                                                                             | with_reducible exact Boxes.cover_Lst _)))
                                                                                 (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                         first
                                                                                             | with_reducible exact Boxes.cover_S _ _
                                                                                             | with_reducible exact Boxes.cover_Fst _
                                                                                             | with_reducible exact Boxes.cover_NL _
                                                                                             | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                                                             | with_reducible exact Boxes.nodup_S _ _
                                                                             | with_reducible exact Boxes.nodup_Fst _
                                                                             | with_reducible exact Boxes.nodup_NL _
                                                                             | with_reducible exact Boxes.nodup_Lst _
                                                                             | with_reducible exact Boxes.boxB_S _ _
                                                                             | with_reducible exact Boxes.boxB_Fst _
                                                                             | with_reducible exact Boxes.boxB_NL _
                                                                             | with_reducible exact Boxes.boxB_Lst _
                                                                             | (left; decide +kernel)
                                                                             | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                  first
                                                                                      | with_reducible exact Boxes.cover_S _ _
                                                                                      | with_reducible exact Boxes.cover_Fst _
                                                                                      | with_reducible exact Boxes.cover_NL _
                                                                                      | with_reducible exact Boxes.cover_Lst _)))
                                                                                 (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                         first
                                                                                             | with_reducible exact Boxes.cover_S _ _
                                                                                             | with_reducible exact Boxes.cover_Fst _
                                                                                             | with_reducible exact Boxes.cover_NL _
                                                                                             | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))⟩

theorem cbpGeom_ok_true : (cbpGeom true).ok = true := by
  refine LevelData.ok_of_parts (by ((
                                       (
                                           simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                               pairRight,
                                             pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                 Bool.or_eq_true,
                                             decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                           repeat' apply And.intro
                                           all_goals first
                                             | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                             | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                             | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                         first
                                                             | with_reducible exact Boxes.cover_S _ _
                                                             | with_reducible exact Boxes.cover_Fst _
                                                             | with_reducible exact Boxes.cover_NL _
                                                             | with_reducible exact Boxes.cover_Lst _)))
                                                 (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                         first
                                                             | with_reducible exact Boxes.cover_S _ _
                                                             | with_reducible exact Boxes.cover_Fst _
                                                             | with_reducible exact Boxes.cover_NL _
                                                             | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                             | with_reducible exact Boxes.nodup_S _ _
                                             | with_reducible exact Boxes.nodup_Fst _
                                             | with_reducible exact Boxes.nodup_NL _
                                             | with_reducible exact Boxes.nodup_Lst _
                                             | with_reducible exact Boxes.boxB_S _ _
                                             | with_reducible exact Boxes.boxB_Fst _
                                             | with_reducible exact Boxes.boxB_NL _
                                             | with_reducible exact Boxes.boxB_Lst _
                                             | (left; decide +kernel)
                                             | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                  first
                                                      | with_reducible exact Boxes.cover_S _ _
                                                      | with_reducible exact Boxes.cover_Fst _
                                                      | with_reducible exact Boxes.cover_NL _
                                                      | with_reducible exact Boxes.cover_Lst _)))
                                                 (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                         first
                                                             | with_reducible exact Boxes.cover_S _ _
                                                             | with_reducible exact Boxes.cover_Fst _
                                                             | with_reducible exact Boxes.cover_NL _
                                                             | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))) fun d hd => ?_
  simp only [cbpGeom_dom, cbpDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by ((
                                                         (
                                                             simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                                                 pairRight,
                                                               pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                                   Bool.or_eq_true,
                                                               decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                                             repeat' apply And.intro
                                                             all_goals first
                                                               | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                                               | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                                               | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                           first
                                                                               | with_reducible exact Boxes.cover_S _ _
                                                                               | with_reducible exact Boxes.cover_Fst _
                                                                               | with_reducible exact Boxes.cover_NL _
                                                                               | with_reducible exact Boxes.cover_Lst _)))
                                                                   (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                           first
                                                                               | with_reducible exact Boxes.cover_S _ _
                                                                               | with_reducible exact Boxes.cover_Fst _
                                                                               | with_reducible exact Boxes.cover_NL _
                                                                               | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                                               | with_reducible exact Boxes.nodup_S _ _
                                                               | with_reducible exact Boxes.nodup_Fst _
                                                               | with_reducible exact Boxes.nodup_NL _
                                                               | with_reducible exact Boxes.nodup_Lst _
                                                               | with_reducible exact Boxes.boxB_S _ _
                                                               | with_reducible exact Boxes.boxB_Fst _
                                                               | with_reducible exact Boxes.boxB_NL _
                                                               | with_reducible exact Boxes.boxB_Lst _
                                                               | (left; decide +kernel)
                                                               | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                    first
                                                                        | with_reducible exact Boxes.cover_S _ _
                                                                        | with_reducible exact Boxes.cover_Fst _
                                                                        | with_reducible exact Boxes.cover_NL _
                                                                        | with_reducible exact Boxes.cover_Lst _)))
                                                                   (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                           first
                                                                               | with_reducible exact Boxes.cover_S _ _
                                                                               | with_reducible exact Boxes.cover_Fst _
                                                                               | with_reducible exact Boxes.cover_NL _
                                                                               | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel)))))), by ((
                                                                       (
                                                                           simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                                                               pairRight,
                                                                             pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                                                 Bool.or_eq_true,
                                                                             decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                                                           repeat' apply And.intro
                                                                           all_goals first
                                                                             | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                                                             | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                                                             | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                         first
                                                                                             | with_reducible exact Boxes.cover_S _ _
                                                                                             | with_reducible exact Boxes.cover_Fst _
                                                                                             | with_reducible exact Boxes.cover_NL _
                                                                                             | with_reducible exact Boxes.cover_Lst _)))
                                                                                 (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                         first
                                                                                             | with_reducible exact Boxes.cover_S _ _
                                                                                             | with_reducible exact Boxes.cover_Fst _
                                                                                             | with_reducible exact Boxes.cover_NL _
                                                                                             | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                                                             | with_reducible exact Boxes.nodup_S _ _
                                                                             | with_reducible exact Boxes.nodup_Fst _
                                                                             | with_reducible exact Boxes.nodup_NL _
                                                                             | with_reducible exact Boxes.nodup_Lst _
                                                                             | with_reducible exact Boxes.boxB_S _ _
                                                                             | with_reducible exact Boxes.boxB_Fst _
                                                                             | with_reducible exact Boxes.boxB_NL _
                                                                             | with_reducible exact Boxes.boxB_Lst _
                                                                             | (left; decide +kernel)
                                                                             | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                  first
                                                                                      | with_reducible exact Boxes.cover_S _ _
                                                                                      | with_reducible exact Boxes.cover_Fst _
                                                                                      | with_reducible exact Boxes.cover_NL _
                                                                                      | with_reducible exact Boxes.cover_Lst _)))
                                                                                 (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                         first
                                                                                             | with_reducible exact Boxes.cover_S _ _
                                                                                             | with_reducible exact Boxes.cover_Fst _
                                                                                             | with_reducible exact Boxes.cover_NL _
                                                                                             | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))⟩

theorem cbpLevel_ok_false : (cbpLevel false).ok = true := by
  rw [← cbpGeom_eq]
  exact cbpGeom_ok_false

theorem cbpLevel_ok_true : (cbpLevel true).ok = true := by
  rw [← cbpGeom_eq]
  exact cbpGeom_ok_true

theorem cbpLevel_ok_proof (odd : Bool) : (cbpLevel odd).OK := by
  cases odd
  · exact LevelData.ok_sound cbpLevel_ok_false
  · exact LevelData.ok_sound cbpLevel_ok_true

end Tile.Construction.Passes.Cbp.Level



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.Level in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Cbp.GridNodup in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Cbp.GridNodup in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData) in
open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline) in
open Tile.Geometry.Segments (axisSegment polyFrom) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Cbp.GridNodup in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Cbp.GridNodup in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Cbp.GridNodup in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData) in
theorem solution :
    ∀ (odd : Bool),
    (cbpLevel odd).OK :=
  @Tile.Construction.Passes.Cbp.Level.cbpLevel_ok_proof
end
