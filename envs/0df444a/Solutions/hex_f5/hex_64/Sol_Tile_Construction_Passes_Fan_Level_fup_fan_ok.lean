-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.Level.fup_fan_ok
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T18:35:50.072696+00:00
-- url     : https://prove2.me/submissions/f783f782-bfc0-4ec7-8f46-5d7beacd5d18

import Theorems.hex_a6.hex_7c.Thm_Tile_Construction_Passes_Fan_Level_fup_fan_ok_false_0
import Theorems.hex_b2.hex_0a.Thm_Tile_Construction_Passes_Fan_Level_fup_fan_ok_true_0
import Mathlib.Tactic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Mathlib.Data.List.Chain
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Init.Classical
import Init.Control.Id
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Ext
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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Result
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Internal.Linear
import Init.Data.String.Lemmas.Splits
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.System.IO
import Init.Util
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.List.Monad
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fan.Level.Boxes (macro-body dependencies)
section

namespace Tile.Construction.Passes.Fan.Level.Boxes

theorem fupLevel_dom (j : Fin 9) (p : Bool) :
    (Tile.Construction.Passes.Fup.Level.fupLevel j p).dom = Tile.Construction.Passes.Fup.Level.fupDom := rfl

end Tile.Construction.Passes.Fan.Level.Boxes

end

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- The polyline through `a, b, …`: `a`, the segment to `b`, then the polyline from `b` without
its first cell (the recursive form of the source geometries' `polyline`). -/
theorem polyline_cons_cons (a b : Pt) (rest : List Pt) :
    polyline (a :: b :: rest) = a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 := rfl

theorem Covers.append {L M : List Pt} {S T : List (Pt × Pt)} (hL : Covers L S)
    (hM : Covers M T) : Covers (L ++ M) (S ++ T) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨bx, hbx, h⟩ := hL q hq
    exact ⟨bx, List.mem_append_left _ hbx, h⟩
  · obtain ⟨bx, hbx, h⟩ := hM q hq
    exact ⟨bx, List.mem_append_right _ hbx, h⟩

theorem covers_single (e : Pt) : Covers [e] [(e, e)] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨(e, e), List.mem_singleton_self _, inBox_self e⟩

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Passes.Cbp.GridNodup
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.GridNodup

theorem pairOK_of_parts {D D' : LevelData} {dz : ℤ} {couple : Bits → Bits → Bool}
    (hS : ∀ d ∈ D.dom, pairSameAt D D' dz couple d = true) (hT : pairSameRest D D' dz = true)
    (hR : pairRight D D' dz = true) (hL : pairLeft D D' dz = true) :
    pairOK D D' dz couple = true := by
  simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hS hT hR hL
  simp only [pairOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  obtain ⟨⟨⟨⟨⟨⟨⟨t3, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, t10⟩ := hT
  obtain ⟨⟨⟨⟨⟨⟨r11, r12⟩, r13⟩, r14⟩, r15⟩, r16⟩, r17⟩ := hR
  obtain ⟨⟨⟨⟨⟨⟨l18, l19⟩, l20⟩, l21⟩, l22⟩, l23⟩, l24⟩ := hL
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun d hd => (hS d hd).1, fun d hd => (hS d hd).2⟩, t3⟩, t4⟩,
    t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, t10⟩, r11⟩, r12⟩, r13⟩, r14⟩, r15⟩, r16⟩, r17⟩, l18⟩, l19⟩, l20⟩,
    l21⟩, l22⟩, l23⟩, l24⟩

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

theorem mem_dropWhile_or {p : Pt3 → Bool} :
    ∀ (l : List Pt3) (c : Pt3), c ∈ l → p c = true ∨ c ∈ l.dropWhile p
  | [], _, h => by simp at h
  | a :: l, c, h => by
    cases ha : p a with
    | false =>
      simp only [List.dropWhile, ha]
      exact Or.inr h
    | true =>
      simp only [List.dropWhile, ha]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ha
      · exact mem_dropWhile_or l c h

/-- **Soundness of the cover check.** -/
theorem coverB_sound : ∀ (bs : List Box) (cs : List Pt3), coverB bs cs = true →
    ∀ c ∈ cs, ∃ b ∈ bs, inBoxB b c = true
  | [], cs, h, c, hc => by
    cases cs with
    | nil => simp at hc
    | cons _ _ => simp [coverB] at h
  | b :: bs, cs, h, c, hc => by
    simp only [coverB] at h
    rcases mem_dropWhile_or cs c hc with hb | hd
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨b', hb', hc'⟩ := coverB_sound bs _ h c hd
      exact ⟨b', by simp [hb'], hc'⟩

theorem cover_of_coverB {S : List Box} {L : List Pt3} (h : coverB S L = true) : Cover L S :=
  coverB_sound S L h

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

/-- The cover of a list by its own straight runs, checked. -/
theorem cover_segsOf {L : List Pt3} (h : coverB (segsOf L) L = true) : Cover L (segsOf L) :=
  cover_of_coverB h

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

-- source: Tile.Geometry.Shear
section

set_option autoImplicit false

namespace Tile.Geometry.Shear

open Tile.Geometry.Segments

theorem mem_shearBoxes {S : List (Pt × Pt)} {bx b : Pt × Pt} (hbx : bx ∈ S)
    (hb : b ∈ lowB bx ++ upB bx ++ brB bx) : b ∈ shearBoxes S :=
  List.mem_flatMap.mpr ⟨bx, hbx, hb⟩

/-- A shifted cell of a box lies in its lower or upper part. -/
theorem shP_mem {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    ∃ b ∈ lowB bx ++ upB bx ++ brB bx, InBox b.1 b.2 (shP q) := by
  unfold InBox at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  by_cases hy : 13 ≤ q.2.1
  · have hc : 13 ≤ max bx.1.2.1 bx.2.2.1 := by omega
    refine ⟨((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 13, min bx.1.2.2 bx.2.2.2 + 7),
      (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1, max bx.1.2.2 bx.2.2.2 + 7)), ?_, ?_⟩
    · simp [upB, hc]
    · simp only [InBox, shP, if_pos hy]
      omega
  · have hc : min bx.1.2.1 bx.2.2.1 ≤ 12 := by omega
    refine ⟨((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1, min bx.1.2.2 bx.2.2.2),
      (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 12, max bx.1.2.2 bx.2.2.2)), ?_, ?_⟩
    · simp [lowB, hc]
    · simp only [InBox, shP, if_neg hy]
      omega

/-- A bridge cell at the cell `q` of a box (`q` on row `12` or `13`, `z` within `7` above `q`)
lies in the bridge region of the box. -/
theorem bridge_mem {bx : Pt × Pt} {q c : Pt} (h : InBox bx.1 bx.2 q)
    (hy : q.2.1 = 12 ∨ q.2.1 = 13) (hx : c.1 = q.1) (hcy : c.2.1 = q.2.1)
    (hz : q.2.2 ≤ c.2.2 ∧ c.2.2 ≤ q.2.2 + 7) :
    ∃ b ∈ lowB bx ++ upB bx ++ brB bx, InBox b.1 b.2 c := by
  unfold InBox at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc : min bx.1.2.1 bx.2.2.1 ≤ 13 ∧ 12 ≤ max bx.1.2.1 bx.2.2.1 := by omega
  refine ⟨((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 12, min bx.1.2.2 bx.2.2.2),
    (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 13, max bx.1.2.2 bx.2.2.2 + 7)), ?_, ?_⟩
  · simp [brB, hc]
  · simp only [InBox]
    omega

/-- The bridge cells of an upward crossing at `cur` (from `prev`, `prev.z = cur.z`). -/
theorem bridge_up_cells {prev cur c : Pt} (hp : prev.2.1 < 13) (hz : prev.2.2 = cur.2.2)
    (hc : c ∈ bridge (shP prev) (shP cur) true) :
    c.1 = cur.1 ∧ c.2.1 = cur.2.1 ∧ cur.2.2 ≤ c.2.2 ∧ c.2.2 ≤ cur.2.2 + 7 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have hk := k.isLt
  have hp' : ¬ 13 ≤ prev.2.1 := by omega
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [shP, hp'] <;> omega

/-- The bridge cells of a downward crossing at `cur` (from `prev`, `prev.z = cur.z`). -/
theorem bridge_down_cells {prev cur c : Pt} (hp : 13 ≤ prev.2.1) (hz : prev.2.2 = cur.2.2)
    (hc : c ∈ bridge (shP prev) (shP cur) false) :
    c.1 = cur.1 ∧ c.2.1 = cur.2.1 ∧ cur.2.2 ≤ c.2.2 ∧ c.2.2 ≤ cur.2.2 + 7 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have hk := k.isLt
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [shP, hp] <;> omega

/-- The shear after a covered cell `prev`, along a path whose crossings are unit `y`-steps. -/
theorem covers_shearGo (S : List (Pt × Pt)) :
    ∀ (rest : List Pt) (prev : Pt), List.IsChain Step (prev :: rest) →
      (∀ q ∈ prev :: rest, ∃ bx ∈ S, InBox bx.1 bx.2 q) →
      Covers (shearGo prev (shP prev) rest) (shearBoxes S)
  | [], prev, _, hS => by
    intro c hc
    simp only [shearGo, List.mem_singleton] at hc
    subst hc
    obtain ⟨bx, hbx, hin⟩ := hS prev (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨b, hb, hb'⟩ := shP_mem hin
    exact ⟨b, mem_shearBoxes hbx hb, hb'⟩
  | cur :: rest, prev, hch, hS => by
    obtain ⟨hstep, hrest⟩ := List.isChain_cons_cons.mp hch
    have ih := covers_shearGo S rest cur hrest
      (fun q hq => hS q (List.mem_cons.mpr (Or.inr hq)))
    have hprev : ∃ b ∈ shearBoxes S, InBox b.1 b.2 (shP prev) := by
      obtain ⟨bx, hbx, hin⟩ := hS prev (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨b, hb, hb'⟩ := shP_mem hin
      exact ⟨b, mem_shearBoxes hbx hb, hb'⟩
    obtain ⟨bc, hbc, hinc⟩ :=
      hS cur (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
    intro c hc
    unfold shearGo at hc
    by_cases hu : crossUp prev cur = true
    · rw [if_pos hu, List.mem_append, List.mem_cons] at hc
      obtain ⟨-, hz, hy⟩ := hstep.1 hu
      rcases hc with (hc | hc) | hc
      · subst hc; exact hprev
      · have hp : prev.2.1 < 13 := by
          simp only [crossUp, decide_eq_true_eq] at hu
          exact hu.1
        obtain ⟨e1, e2, e3, e4⟩ := bridge_up_cells hp hz hc
        obtain ⟨b, hb, hb'⟩ := bridge_mem hinc (Or.inr hy) e1 e2 ⟨e3, e4⟩
        exact ⟨b, mem_shearBoxes hbc hb, hb'⟩
      · exact ih c hc
    · rw [if_neg hu] at hc
      by_cases hd : crossDown prev cur = true
      · rw [if_pos hd, List.mem_append, List.mem_cons] at hc
        obtain ⟨-, hz, hy⟩ := hstep.2 hd
        rcases hc with (hc | hc) | hc
        · subst hc; exact hprev
        · have hp : 13 ≤ prev.2.1 := by
            simp only [crossDown, decide_eq_true_eq] at hd
            exact hd.1
          obtain ⟨e1, e2, e3, e4⟩ := bridge_down_cells hp hz hc
          obtain ⟨b, hb, hb'⟩ := bridge_mem hinc (Or.inl hy) e1 e2 ⟨e3, e4⟩
          exact ⟨b, mem_shearBoxes hbc hb, hb'⟩
        · exact ih c hc
      · rw [if_neg hd, List.mem_cons] at hc
        rcases hc with hc | hc
        · subst hc; exact hprev
        · exact ih c hc

/-- **A sheared path is covered by the sheared boxes** of a cover of the path, when its
crossings of the cut are unit `y`-steps. -/
theorem covers_shear {L : List Pt} {S : List (Pt × Pt)} (hch : List.IsChain Step L)
    (hS : Covers L S) : Covers (shear L) (shearBoxes S) := by
  cases L with
  | nil => intro c hc; simp [shear] at hc
  | cons a rest => exact covers_shearGo S rest a hch hS

/-- A unit step is a `Step`. -/
theorem step_of_unit {a b : Pt}
    (h : (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
      (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1)) ∨
      (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ (a.2.2 + 1 = b.2.2 ∨ b.2.2 + 1 = a.2.2))) : Step a b := by
  refine ⟨fun hu => ?_, fun hd => ?_⟩
  · simp only [crossUp, decide_eq_true_eq] at hu
    rcases h with ⟨h1, h2⟩ | h | h
    · have := congrArg Prod.fst h1; omega
    · omega
    · omega
  · simp only [crossDown, decide_eq_true_eq] at hd
    rcases h with ⟨h1, h2⟩ | h | h
    · have := congrArg Prod.fst h1; omega
    · omega
    · omega

theorem step_of_cutAdj {a b : Pt} (h : CutAdj a b) : Step a b := by
  refine ⟨fun hu => ?_, fun hd => ?_⟩
  · simp only [crossUp, decide_eq_true_eq] at hu
    rcases h with h | ⟨h1, h2, h3⟩
    · have := h.mpr hu.2
      omega
    · exact ⟨h1, h2, by omega⟩
  · simp only [crossDown, decide_eq_true_eq] at hd
    rcases h with h | ⟨h1, h2, h3⟩
    · have := h.mp hd.1
      omega
    · exact ⟨h1, h2, by omega⟩

theorem isChain_step {L : List Pt} (h : List.IsChain CutAdj L) : List.IsChain Step L :=
  h.imp fun _ _ hab => step_of_cutAdj hab

theorem cutAdj_above {a b : Pt} (ha : 13 ≤ a.2.1) (hb : 13 ≤ b.2.1) : CutAdj a b :=
  Or.inl ⟨fun _ => hb, fun _ => ha⟩

theorem cutAdj_below {a b : Pt} (ha : a.2.1 ≤ 12) (hb : b.2.1 ≤ 12) : CutAdj a b :=
  Or.inl ⟨fun h => by omega, fun h => by omega⟩

/-- A chain from a relation that holds between any two members. -/
theorem isChain_of_forall {α : Type} {R : α → α → Prop} :
    ∀ (L : List α), (∀ a ∈ L, ∀ b ∈ L, R a b) → List.IsChain R L
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    refine List.IsChain.cons_cons (h a (by simp) b (by simp)) (isChain_of_forall (b :: rest) ?_)
    intro x hx y hy
    exact h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

/-- A path above the cut. -/
theorem isChain_above (L : List Pt) (h : ∀ a ∈ L, 13 ≤ a.2.1) : List.IsChain CutAdj L :=
  isChain_of_forall L fun a ha b hb => cutAdj_above (h a ha) (h b hb)

/-- A path below the cut. -/
theorem isChain_below (L : List Pt) (h : ∀ a ∈ L, a.2.1 ≤ 12) : List.IsChain CutAdj L :=
  isChain_of_forall L fun a ha b hb => cutAdj_below (h a ha) (h b hb)

/-- A vertical run upwards. -/
theorem isChain_up (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) := by
  rw [List.isChain_map]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.isChain_range_succ]
    intro k _
    refine Or.inr ⟨rfl, rfl, Or.inl ?_⟩
    dsimp only
    omega

/-- A vertical run downwards. -/
theorem isChain_down (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) := by
  rw [List.isChain_map]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.isChain_range_succ]
    intro k _
    refine Or.inr ⟨rfl, rfl, Or.inr ?_⟩
    dsimp only
    omega

/-- A list of naturals cast to integers through the list monad (the elaborated form of
`(List.range n).map fun k => (.., (k : Int), ..)` when the binder is read as an integer), mapped:
the same as mapping the casts. -/
theorem map_bind_cast {β : Type} (f : ℤ → β) :
    ∀ l : List ℕ,
      List.map f (l >>= fun a => pure (a : ℤ)) = l.map (fun a : ℕ => f (a : ℤ))
  | [] => rfl
  | a :: l => by
    have h : ((a :: l) >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) =
        (a : ℤ) :: (l >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) := rfl
    rw [h]
    simp only [List.map_cons, map_bind_cast f l]

/-- A `finRange` list is the `range` list of the values. -/
theorem map_finRange_val {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f :=
  List.ext_getElem (by simp) (fun k h1 h2 => by simp)

/-- A vertical run upwards, indexed by `Fin n`. -/
theorem isChain_upF (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact isChain_up x y0 z n

/-- **Chains over a `flatMap`**: each block a chain, every cell of a block related to every
cell of the next block. -/
theorem isChain_flatMap {α β : Type} {R : β → β → Prop} (g : α → List β) :
    ∀ (l : List α), (∀ a ∈ l, g a ≠ [] ∧ List.IsChain R (g a)) →
      List.IsChain (fun a b => ∀ x ∈ g a, ∀ y ∈ g b, R x y) l →
        List.IsChain R (l.flatMap g)
  | [], _, _ => by simp
  | [a], h, _ => by simpa using (h a (by simp)).2
  | a :: b :: rest, h, hc => by
    have hab := (List.isChain_cons_cons.mp hc).1
    have ih := isChain_flatMap g (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (List.isChain_cons_cons.mp hc).2
    rw [List.flatMap_cons]
    refine List.isChain_append.mpr ⟨(h a (by simp)).2, ih, fun x hx y hy => ?_⟩
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (h b (by simp)).1] at hy
    exact hab x (List.mem_of_getLast? hx) y (List.mem_of_mem_head? hy)

/-- The first element of a `flatMap`. -/
theorem head?_flatMap_of {α β : Type} (g : α → List β) (l : List α) (a : α)
    (hl : l.head? = some a) (hg : g a ≠ []) : (l.flatMap g).head? = (g a).head? := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at hl
    subst hl
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ hg]

/-- The last element of a `flatMap`. -/
theorem getLast?_flatMap_of {α β : Type} (g : α → List β) :
    ∀ (l : List α) (a : α), l.getLast? = some a → g a ≠ [] →
      (l.flatMap g).getLast? = (g a).getLast?
  | [], _, hl, _ => by simp at hl
  | [x], a, hl, hg => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp
  | x :: y :: rest, a, hl, hg => by
    have hl' : (y :: rest).getLast? = some a := hl
    have ih := getLast?_flatMap_of g (y :: rest) a hl' hg
    rw [List.flatMap_cons, List.getLast?_append, ih, List.getLast?_eq_some_getLast hg]
    rfl

/-- The last element of an append whose right part ends in `a`. -/
theorem getLast?_append_some {α : Type} {l₁ l₂ : List α} {a : α}
    (h : l₂.getLast? = some a) :
    (l₁ ++ l₂).getLast? = some a := by
  rw [List.getLast?_append, h]
  rfl

/-- The last element of an append lies in its nonempty right part. -/
theorem mem_of_getLast?_append {α : Type} {l₁ l₂ : List α} {x : α} (h : l₂ ≠ [])
    (hx : x ∈ (l₁ ++ l₂).getLast?) : x ∈ l₂ := by
  rw [getLast?_append_some (List.getLast?_eq_some_getLast h)] at hx
  rw [Option.mem_def, Option.some.injEq] at hx
  rw [← hx]
  exact List.getLast_mem h

theorem head?_finRange {n : ℕ} (h : 0 < n) : (List.finRange n).head? = some ⟨0, h⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ, List.head?_cons]
    exact congrArg some (Fin.ext (by simp))

theorem getLast?_finRange {n : ℕ} (h : 0 < n) :
    (List.finRange n).getLast? = some ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ_last, getLast?_append_some (a := Fin.last k) (by simp)]
    exact congrArg some (Fin.ext (by simp))

theorem nsP_side {Y : ℤ} (hY : 14 ≤ Y) (q : Pt) : (13 ≤ (nsP Y q).2.1 ↔ 13 ≤ q.2.1) := by
  simp only [nsP]
  split_ifs <;> omega

theorem nsP_cutAdj {Y : ℤ} (hY : 14 ≤ Y) {a b : Pt} (h : CutAdj a b) :
    CutAdj (nsP Y a) (nsP Y b) := by
  by_cases hs : (13 ≤ a.2.1 ↔ 13 ≤ b.2.1)
  · refine Or.inl ?_
    rw [nsP_side hY, nsP_side hY]
    exact hs
  · rcases h with h | ⟨h1, h2, h3⟩
    · exact absurd h hs
    · have ha : a.2.1 ≤ 13 := by
        by_contra hc
        exact hs ⟨fun _ => by omega, fun _ => by omega⟩
      have hb : b.2.1 ≤ 13 := by
        by_contra hc
        exact hs ⟨fun _ => by omega, fun _ => by omega⟩
      refine Or.inr ?_
      simp only [nsP, if_neg (show ¬ Y ≤ a.2.1 by omega), if_neg (show ¬ Y ≤ b.2.1 by omega),
        add_zero]
      exact ⟨h1, h2, h3⟩

/-- **North shift with bridge cells keeps a cut-adjacent chain**: every cell moved by `nsP Y`
(`Y ≥ 14`), cells above the cut inserted before or after a cell at `y ≥ 14`. -/
theorem isChain_ins {α : Type} {Y : ℤ} (hY : 14 ≤ Y) (v : α → Pt)
    (pre post : α → List Pt)
    (hins : ∀ a, pre a ++ post a ≠ [] → 14 ≤ (v a).2.1)
    (hup : ∀ a, ∀ d ∈ pre a ++ post a, 13 ≤ d.2.1) (l : List α)
    (h : List.IsChain (fun a b => CutAdj (v a) (v b)) l) :
    List.IsChain CutAdj (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) := by
  have hblk : ∀ a, ∀ x ∈ pre a ++ nsP Y (v a) :: post a,
      x = nsP Y (v a) ∨ (13 ≤ x.2.1 ∧ 14 ≤ (v a).2.1) := by
    intro a x hx
    rcases List.mem_append.mp hx with hx | hx
    · have hne : pre a ++ post a ≠ [] := by
        intro he
        rw [List.append_eq_nil_iff] at he
        rw [he.1] at hx
        simp at hx
      exact Or.inr ⟨hup a x (List.mem_append_left _ hx), hins a hne⟩
    · rcases List.mem_cons.mp hx with hx | hx
      · exact Or.inl hx
      · have hne : pre a ++ post a ≠ [] := by
          intro he
          rw [List.append_eq_nil_iff] at he
          rw [he.2] at hx
          simp at hx
        exact Or.inr ⟨hup a x (List.mem_append_right _ hx), hins a hne⟩
  have hsh : ∀ q : Pt, 13 ≤ q.2.1 → 13 ≤ (nsP Y q).2.1 := fun q hq => (nsP_side hY q).mpr hq
  apply isChain_flatMap
  · intro a _
    refine ⟨by simp, isChain_of_forall _ fun x hx y hy => ?_⟩
    rcases hblk a x hx with hx' | ⟨hx1, hx2⟩ <;> rcases hblk a y hy with hy' | ⟨hy1, hy2⟩
    · rw [hx', hy']
      exact Or.inl Iff.rfl
    · rw [hx']
      exact cutAdj_above (hsh _ (by omega)) hy1
    · rw [hy']
      exact cutAdj_above hx1 (hsh _ (by omega))
    · exact cutAdj_above hx1 hy1
  · refine h.imp fun a b hab x hx y hy => ?_
    rcases hblk a x hx with hx' | ⟨hx1, hx2⟩ <;> rcases hblk b y hy with hy' | ⟨hy1, hy2⟩
    · rw [hx', hy']
      exact nsP_cutAdj hY hab
    · have hva : 13 ≤ (v a).2.1 := by
        rcases hab with h' | ⟨-, -, h'⟩
        · exact h'.mpr (by omega)
        · omega
      rw [hx']
      exact cutAdj_above (hsh _ hva) hy1
    · have hvb : 13 ≤ (v b).2.1 := by
        rcases hab with h' | ⟨-, -, h'⟩
        · exact h'.mp (by omega)
        · omega
      rw [hy']
      exact cutAdj_above hx1 (hsh _ hvb)
    · exact cutAdj_above hx1 hy1

theorem nsP_mem {Y : ℤ} {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    InBox (nsB Y bx).1 (nsB Y bx).2 (nsP Y q) := by
  unfold InBox at h ⊢
  simp only [nsB, nsP]
  split_ifs <;> omega

/-- **Covers of a north shift with bridge cells**: the shifted boxes of a cover of the
unshifted cells, and boxes for the inserted cells. -/
theorem covers_ins {α : Type} (Y : ℤ) (v : α → Pt) (pre post : α → List Pt) (l : List α)
    {S D : List (Pt × Pt)} (hS : Covers (l.map v) S)
    (hD : ∀ a ∈ l, ∀ d ∈ pre a ++ post a, ∃ bx ∈ D, InBox bx.1 bx.2 d) :
    Covers (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) (S.map (nsB Y) ++ D) := by
  intro q hq
  obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
  have hq' : q = nsP Y (v a) ∨ q ∈ pre a ++ post a := by
    rcases List.mem_append.mp hq with h1 | h1
    · exact Or.inr (List.mem_append_left _ h1)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (List.mem_append_right _ h2)
  rcases hq' with hq' | hq'
  · obtain ⟨bx, hbx, hin⟩ := hS (v a) (List.mem_map_of_mem ha)
    rw [hq']
    exact ⟨nsB Y bx, List.mem_append_left _ (List.mem_map_of_mem hbx), nsP_mem hin⟩
  · obtain ⟨bx, hbx, hin⟩ := hD a ha q hq'
    exact ⟨bx, List.mem_append_right _ hbx, hin⟩

/-- Every cell in its own point box. -/
theorem covers_points (L : List Pt) : Covers L (L.map fun q => (q, q)) :=
  fun q hq => ⟨(q, q), List.mem_map_of_mem hq, inBox_self q⟩

theorem covers_up (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) [upBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, upBox]
  omega

theorem covers_upF (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) [upBox x y0 z n] := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact covers_up x y0 z n

theorem covers_down (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) [downBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, downBox]
  omega

end Tile.Geometry.Shear



end

-- source: Tile.Construction.Passes.Fan.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Driver

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralExcursion

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (p : Parity) (s : State) (b : Bool) :
    (rawStorePiece p s b).map Prod.fst =
      rawStorePositions p b (output s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (hbridge : bridge.1 = pos x y 2) :
    (xs.flatMap fun (q,t) =>
      let translated := (northShift y q, change q t)
      if q = pos x y 2 then [bridge,translated] else [translated]).map Prod.fst =
    (xs.map Prod.fst).flatMap (fun q =>
      if q = pos x y 2 then [pos x y 2,northShift y q]
      else [northShift y q]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨q,t⟩
      by_cases hq : q = pos x y 2
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, hbridge, ih]
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, ih]

theorem nativeStore_positions (p : Parity) (s : State) (b : Bool) :
    (nativeStorePiece p s b).map Prod.fst =
      nativeStorePositions p b (output s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (output s b).1) (storeX p)
      (rawStorePiece p s b) (changedStoreTile p s b)
      (storeBridge p s b) rfl

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (p : Parity) (s : State) (b : Bool) :
    (nativeReturnPiece p s b).map Prod.fst =
      nativeReturnPositions p (output s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath p s b).map Prod.fst =
      returnPathPositions p (output s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (output s b).1).length)
        (fun i => let q := returnPoint p (output s b).1 i;
          northShift (sourceStoreY (output s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile p s b)
        (crossesDown p (output s b).1)
        (returnBridge p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

theorem excursion_positions (p : Parity) (s : State) (b : Bool) :
    (excursionPiece p s b).map Prod.fst = excursionPositions (output s b) := by
  simp [excursionPiece, excursionPositions, List.map_map, Function.comp_def]

theorem stationPiece_positions (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).map Prod.fst =
      stationPositions p b (output s b) := by
  simp only [stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, excursion_positions, nativeReturn_positions]
  rfl

end Tile.Construction.Passes.Fan.Positions



end

-- source: Tile.Construction.Passes.Delay.PrefixAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry

/-- Successive values of an indexed unit walk form a chain, including its
zeroth point. This is independent of how long the interpolation runs. -/
theorem indexed_chain (f : Nat → Pt) (n : Nat)
    (hstep : ∀ i, i < n → Adjacent (f i) (f (i+1))) :
    List.IsChain Adjacent (f 0 :: (List.range n).map (fun i => f (i+1))) := by
  have h : List.IsChain Adjacent ((List.range (n+1)).map f) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact hstep i (by omega)
  simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Nat.succ_eq_add_one] using h

theorem x_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1+e*((i+1 : Nat):Int),a.2.1,a.2.2))) := by
  have h := indexed_chain (fun i => (a.1+e*(i:Int),a.2.1,a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem y_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1+e*((i+1 : Nat):Int),a.2.2))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1+e*(i:Int),a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem z_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1,a.2.2+e*((i+1 : Nat):Int)))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1,a.2.2+e*(i:Int))) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

/-- Every source axis interpolation is a unit walk from its source. -/
theorem axisSegment_chain (a b : Pt) : List.IsChain Adjacent (a :: axisSegment a b) := by
  simp only [axisSegment]
  split
  · exact x_chain a _ (by split_ifs <;> simp) _
  · split
    · exact y_chain a _ (by split_ifs <;> simp) _
    · exact z_chain a _ (by split_ifs <;> simp) _

/-- A finite indexed line ends at its final index. -/
theorem indexed_last (f : Nat → Pt) (n : Nat) :
    (f 0 :: (List.range n).map (fun i => f (i+1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i+1)) =
      (List.range (n+1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

/-- Signed interpolation traverses the entire endpoint difference. -/
theorem step_endpoint (a b : Int) :
    a + (if 0 < b-a then 1 else -1) * ((b-a).natAbs : Int) = b := by
  by_cases hp : 0 < b-a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg,
      Int.natAbs_of_nonneg (by omega)]
    omega

/-- Unlike arbitrary corner pairs, aligned corners interpolate to their
stated destination; this is the seam condition for polyline composition. -/
theorem axisSegment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1+(if 0 < b.1-a.1 then 1 else -1)*(i:Int),a.2.1,a.2.2))
      (b.1-a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1,a.2.1+(if 0 < b.2.1-a.2.1 then 1 else -1)*(i:Int),a.2.2))
        (b.2.1-a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1,a.2.1,a.2.2+(if 0 < b.2.2-a.2.2 then 1 else -1)*(i:Int)))
        (b.2.2-a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

theorem polyline_cons_head (a : Pt) (xs : List Pt) :
    polyline (a :: xs) = a :: (polyline (a :: xs)).tail := by
  cases xs <;> simp [polyline, List.cons_append]

/-- Alignment at source corners makes the concatenation of their axis
interpolations a unit walk. Shared segment endpoints are included only once. -/
theorem polyline_chain (xs : List Pt) (h : List.IsChain Aligned xs) :
    List.IsChain Adjacent (polyline xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact .singleton a
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp (axisSegment_last a b hab)
      change List.IsChain Adjacent ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1)
      rw [hp, List.append_assoc, List.singleton_append, List.drop_one]
      apply List.isChain_split.mpr
      constructor
      · rw [← hp]
        exact axisSegment_chain a b
      · rw [← polyline_cons_head]
        exact ih hr

theorem head_tail_last (b : Pt) (xs : List Pt) (h : xs.head? = some b) :
    ((xs.drop 1).getLast?).or (some b) = xs.getLast? := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst a
    cases rest <;> rfl

/-- Aligned interpolation preserves the last source corner. -/
theorem polyline_last (xs : List Pt) (h : List.IsChain Aligned xs) :
    (polyline xs).getLast? = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      change ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1).getLast? = _
      rw [List.getLast?_append, axisSegment_last a b hab,
        head_tail_last b (polyline (b :: rest)) (by cases rest <;> rfl)]
      simpa only [List.getLast?_cons_cons] using ih hr

end Tile.Construction.Passes.Delay.PrefixAdjacency



end

-- source: Tile.Construction.Passes.Lift.PolylineShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PolylineShear

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment Pt)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned polyline_chain polyline_last)

theorem isChain_of_alignedB : ∀ xs : List Pt, alignedB xs = true → List.IsChain Aligned xs
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    simp only [alignedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.IsChain.cons_cons h.1 (isChain_of_alignedB (b :: rest) h.2)

/-- **The source polyline is the polyline of `Tile.Geometry.Segments`.** -/
theorem polyline_eq_seg : ∀ xs : List Pt, polyline xs = Tile.Geometry.Segments.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    show a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 =
      Tile.Geometry.Segments.polyline (a :: b :: rest)
    rw [polyline_eq_seg (b :: rest)]
    rfl

/-- A source polyline lies in the segment boxes of its corners. -/
theorem covers_polyline (xs : List Pt) :
    Tile.Geometry.Segments.Covers (polyline xs) (Tile.Geometry.Segments.pieceBoxes xs) := by
  rw [polyline_eq_seg]
  exact Tile.Geometry.Segments.covers_polyline xs

/-- Through aligned corners, the crossings of the shear cut are unit `y`-steps. -/
theorem step_chain {xs : List Pt} (h : List.IsChain Aligned xs) :
    List.IsChain Tile.Geometry.Shear.Step (polyline xs) :=
  (polyline_chain xs h).imp fun _ _ hab => Tile.Geometry.Shear.step_of_unit hab

/-- The same with one more cell `d` after the last corner `c`. -/
theorem step_chain_append {xs : List Pt} {c d : Pt} (h : List.IsChain Aligned xs)
    (hl : xs.getLast? = some c) (hd : Tile.Geometry.Shear.Step c d) :
    List.IsChain Tile.Geometry.Shear.Step (polyline xs ++ [d]) := by
  rw [List.isChain_append]
  refine ⟨step_chain h, .singleton d, ?_⟩
  intro x hx y hy
  rw [polyline_last xs h, hl] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
  subst hx
  subst hy
  exact hd

end Tile.Construction.Passes.Lift.PolylineShear



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt)

open Tile.Geometry.Segments (pieceBoxes Covers covers_single InBox)

open Tile.Geometry.Shear (shear shearBoxes covers_shear)

open Tile.Construction.Passes.Lift.PolylineShear (covers_polyline step_chain step_chain_append isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

/-- **Annotating keeps the cells.** -/
theorem annotateR_cells : ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map EntR.c = L.map cellR
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotateR, List.map_cons, cellR, annotateR_cells (P3 m.1) rest]

theorem bridgeMovesR_cells (a b : MoveR) (g : LR) (up : Bool) :
    (bridgeMovesR a b g up).map cellR = Tile.Geometry.Shear.bridge (cellR a) (cellR b) up := by
  simp only [bridgeMovesR, Tile.Geometry.Shear.bridge, List.map_map]
  rfl

/-- **The shear commutes with the cells.** -/
theorem shearGoR_cells : ∀ (L : List MoveR) (prev sprev : MoveR),
    (shearGoR prev sprev L).map cellR =
      Tile.Geometry.Shear.shearGo (cellR prev) (cellR sprev) (L.map cellR)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpR prev cur = Tile.Geometry.Shear.crossUp (cellR prev) (cellR cur) := rfl
    have hd : crossesDownR prev cur = Tile.Geometry.Shear.crossDown (cellR prev) (cellR cur) :=
      rfl
    have hs : cellR (shiftedR cur) = Tile.Geometry.Shear.shP (cellR cur) := rfl
    have hbb : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (beforeBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (afterBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have ih := shearGoR_cells rest
    simp only [shearGoR, Tile.Geometry.Shear.shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesR_cells, hbb, hab, hs, ih]

theorem shearMovesR_cells (L : List MoveR) :
    (shearMovesR L).map cellR = shear (L.map cellR) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesR, shear, List.map_cons]
    exact shearGoR_cells rest a (shiftedR a)

/-- The cells of a serial piece are its points. -/
theorem serialPieceR_cells (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) :
    (serialPieceR xs producer incoming edge finalPort).map cellR = xs := by
  have h : (serialPieceR xs producer incoming edge finalPort).map cellR =
      (List.finRange xs.length).map xs.get := by
    simp only [serialPieceR, List.map_map]
    rfl
  rw [h]
  first
    | exact List.finRange_map_get xs
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp)

theorem eT_cells :
    eT.map EntR.c =
      shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline tailCR ++ [(31, 8, 5)]) := by
  rw [eT, annotateR_cells, TR, shearMovesR_cells, List.map_append, tailPieceR, serialPieceR_cells]
  all_goals rfl

theorem eLo_cells (first : Bool) :
    (eLo first).map EntR.c = shear (lowerPoints 31 0 first) := by
  rw [eLo, annotateR_cells, LoR, shearMovesR_cells, lowerPieceR, serialPieceR_cells]

theorem eH_cells : eH.map EntR.c = shear (headPoints (-1) 0) := by
  rw [eH, annotateR_cells, HR, shearMovesR_cells, headPieceR, serialPieceR_cells]

theorem coverT : Covers (eT.map EntR.c) boxT := by
  rw [eT_cells]
  exact covers_shear
    (step_chain_append (c := (32, 8, 5)) (isChain_of_alignedB _ (by decide)) rfl (by decide))
    ((covers_polyline tailCR).append (covers_single _))

theorem coverLo (first : Bool) : Covers ((eLo first).map EntR.c) (boxLo first) := by
  rw [eLo_cells]
  exact covers_shear (step_chain (isChain_of_alignedB _ (by cases first <;> decide)))
    (covers_polyline _)

theorem coverH : Covers (eH.map EntR.c) boxH := by
  rw [eH_cells]
  exact covers_shear (step_chain (isChain_of_alignedB _ (by decide))) (covers_polyline _)

theorem coverW : Covers (eW.map EntR.c) boxW := by
  rw [eW, annotateR_cells, WR, List.map_append, westPieceR, List.map_map]
  refine Covers.append ?_ (covers_single _)
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hi := i.isLt
  refine ⟨((29, 8, 5), (0, 8, 5)), by simp, ?_⟩
  show InBox (29, 8, 5) (0, 8, 5) (31 - 2 - ((i.val : ℕ) : ℤ), 8, 5)
  simp only [InBox]
  omega

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Lift.Lift1StationShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1StationShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Geometry.Segments (Covers InBox pieceBoxes covers_single inBox_self)

open Tile.Geometry.Shear

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt MoveL LL P3 Ent annotate ents stationL stationPieceL nativeStationPieceL readerPieceL nativeStorePieceL rawStorePieceL nativeReturnPieceL nativeReturnPathL loPieceL guidePieceL forkTileL storeBridgeL returnBridgeL shearMovesL shearGoL shiftedL crossesUpL crossesDownL crossedGlueL beforeBridgeL afterBridgeL bridgeMovesL)

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown)

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint)

theorem annotate_cells : ∀ (pr : Pt) (l : List MoveL), (annotate pr l).map Ent.c = l.map cellL
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotate, List.map_cons, cellL, annotate_cells (P3 m.1) rest]

theorem bridgeMovesL_cells (a b : MoveL) (g : LL) (up : Bool) :
    (bridgeMovesL a b g up).map cellL = bridge (cellL a) (cellL b) up := by
  simp only [bridgeMovesL, bridge, List.map_map]
  rfl

theorem shearGoL_cells : ∀ (L : List MoveL) (prev sprev : MoveL),
    (shearGoL prev sprev L).map cellL = shearGo (cellL prev) (cellL sprev) (L.map cellL)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpL prev cur = crossUp (cellL prev) (cellL cur) := rfl
    have hd : crossesDownL prev cur = crossDown (cellL prev) (cellL cur) := rfl
    have hs : cellL (shiftedL cur) = shP (cellL cur) := rfl
    have hbb : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (beforeBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (afterBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have ih := shearGoL_cells rest
    simp only [shearGoL, shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesL_cells, hbb, hab, hs, ih]

theorem shearMovesL_cells (L : List MoveL) : (shearMovesL L).map cellL = shear (L.map cellL) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesL, shear, List.map_cons]
    exact shearGoL_cells rest a (shiftedL a)

/-- **The station cells are the shear of the unsheared station cells.** -/
theorem ents_shear (p : Parity) (b w : Bool) :
    (ents p b w).map Ent.c = shear ((stationPieceL p b w).map cellL) := by
  rw [Tile.Construction.Passes.Lift.Lift1J.ents, annotate_cells,
      Tile.Construction.Passes.Lift.Lift1J.stationL, shearMovesL_cells]

theorem reader_cells (b : Bool) : (readerPieceL b).map cellL = readerC b := by
  cases b <;> rfl

theorem rawStore_cells (p : Parity) (b w : Bool) :
    (rawStorePieceL p b w).map cellL = startC p b ++ runC p b w ++ termC p w := by
  cases p <;> simp only [rawStorePieceL, startC, runC, termC, List.map_append, List.map_map] <;> rfl

theorem map_flatMap' {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, map_flatMap' f g l]

theorem store_cells (p : Parity) (b w : Bool) :
    (nativeStorePieceL p b w).map cellL = storeC p b w := by
  rw [nativeStorePieceL, map_flatMap', storeC]
  congr 1
  funext m
  dsimp only
  unfold preS
  split_ifs <;> rfl

theorem return_cells (p : Parity) (w : Bool) : (nativeReturnPathL p w).map cellL = retC p w := by
  rw [nativeReturnPathL, map_flatMap', retC]
  congr 1
  funext i
  dsimp only
  unfold postR
  cases crossesDown p w i <;> rfl

theorem lo_cells (p : Parity) : (loPieceL p).map cellL = loC p := by
  cases p <;> rfl

theorem guide_cells : guidePieceL.map cellL = guideC := by
  simp only [guidePieceL, guideC, List.map_map]
  rfl

/-- **The unsheared station cells, piece by piece.** -/
theorem cells_eq (p : Parity) (b w : Bool) :
    (stationPieceL p b w).map cellL =
      readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC ++ [(31, 1, 0)] := by
  rw [stationPieceL, nativeStationPieceL, Tile.Construction.Passes.Lift.Lift1J.nativeReturnPieceL]
  simp only [List.map_append, reader_cells, store_cells, return_cells, lo_cells, guide_cells,
    List.map_cons, List.map_nil]
  rfl

theorem storeY_ge (w : Bool) : 16 ≤ sourceStoreY w := by cases w <;> decide

theorem reader_below (b : Bool) : ∀ q ∈ readerC b, q.2.1 ≤ 12 := by
  cases b <;> decide

theorem start_below (p : Parity) (b : Bool) : ∀ q ∈ startC p b, q.2.1 ≤ 12 := by
  cases p <;> cases b <;> decide

theorem term_above (p : Parity) (w : Bool) : ∀ q ∈ termC p w, 13 ≤ q.2.1 := by
  cases p <;> cases w <;> decide

theorem lo_below (p : Parity) : ∀ q ∈ loC p, q.2.1 ≤ 12 := by
  cases p <;> decide

theorem guidePoints_eq :
    Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
      Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCorners := rfl

theorem mem_guidePoints (i : Fin 63) :
    thisPoint i ∈ Tile.Construction.Passes.Fan.StructuralGuide.guidePoints := by
  unfold thisPoint Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint
  exact List.getElem_mem ..

theorem cover_guide : Covers guideC (pieceBoxes guideCorners) := by
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have h := mem_guidePoints i
  rw [guidePoints_eq] at h
  exact Tile.Construction.Passes.Lift.PolylineShear.covers_polyline guideCorners _ h

theorem guide_below : ∀ q ∈ guideC, q.2.1 ≤ 12 := by
  intro q hq
  have h := Tile.Geometry.Segments.region_of_covers cover_guide
    (x0 := 7) (x1 := 31) (y0 := 1) (y1 := 9) (z0 := 0) (z1 := 7) (by decide) q hq
  unfold Tile.Geometry.Segments.InReg at h
  omega

theorem guideC_ne : guideC ≠ [] := by
  simp [guideC]

/-- The first source store move. -/
theorem rawStore_head (p : Parity) (b w : Bool) :
    ∃ t, (rawStorePieceL p b w).head? = some (pos 0 (sourceStartY b) 0, t) :=
  ⟨Tile.Construction.Passes.Lift.Lift1J.startTileL p b, rfl⟩

/-- The last source store move. -/
theorem rawStore_last (p : Parity) (b w : Bool) :
    ∃ t, (rawStorePieceL p b w).getLast? = some (pos 2 (sourceStoreY w) 0, t) := by
  cases p <;>
    exact ⟨_, by
      rw [rawStorePieceL]
      simp only [List.getLast?_append]
      rfl⟩

theorem pos_ne_z {a b c a' b' c' : ℤ} (h : c ≠ c') : pos a b c ≠ pos a' b' c' := by
  intro he
  have h2 := congrFun he 2
  exact h h2

theorem store_head_below (p : Parity) (b w : Bool) :
    ∀ y ∈ (storeC p b w).head?, y.2.1 ≤ 12 := by
  obtain ⟨t, ht⟩ := rawStore_head p b w
  intro y hy
  rw [storeC, head?_flatMap_of
    (fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []) _ _ ht (by simp)] at hy
  have hpre : preS p w (pos 0 (sourceStartY b) 0, t) = [] := by
    unfold preS
    exact if_neg (pos_ne_z (by decide))
  rw [hpre] at hy
  simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  change sourceStartY b + (if sourceStoreY w ≤ sourceStartY b then 1 else 0) ≤ 12
  cases b <;> cases w <;> decide

theorem store_last_above (p : Parity) (b w : Bool) :
    ∀ x ∈ (storeC p b w).getLast?, 13 ≤ x.2.1 := by
  obtain ⟨t, ht⟩ := rawStore_last p b w
  intro x hx
  rw [storeC, getLast?_flatMap_of
    (fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []) _ _ ht (by simp)] at hx
  have hpre : preS p w (pos 2 (sourceStoreY w) 0, t) = [] := by
    unfold preS
    exact if_neg (pos_ne_z (by decide))
  rw [hpre] at hx
  simp only [List.nil_append, List.getLast?_singleton, Option.mem_def,
    Option.some.injEq] at hx
  rw [← hx]
  change 13 ≤ sourceStoreY w + (if sourceStoreY w ≤ sourceStoreY w then 1 else 0)
  cases w <;> decide

theorem returnPoints_pos (p : Parity) (w : Bool) : 0 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

theorem ret_head_above (p : Parity) (w : Bool) :
    ∀ y ∈ (retC p w).head?, 13 ≤ y.2.1 := by
  intro y hy
  rw [retC, head?_flatMap_of
    (fun i => ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i) _ _
    (head?_finRange (returnPoints_pos p w)) (by simp)] at hy
  simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  have h0 : (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 = sourceStoreY w := by
    cases p <;> cases w <;> rfl
  change 13 ≤ (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 +
    (if sourceStoreY w ≤ (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 then 1 else 0)
  rw [h0]
  have := storeY_ge w
  split_ifs <;> omega

theorem ret_last_below (p : Parity) (w : Bool) :
    ∀ x ∈ (retC p w).getLast?, x.2.1 ≤ 12 := by
  intro x hx
  rw [retC, getLast?_flatMap_of
    (fun i => ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i) _ _
    (getLast?_finRange (returnPoints_pos p w)) (by simp)] at hx
  have hc : crossesDown p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩ = false := by
    cases p <;> cases w <;> rfl
  have h1 : (returnPoint p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩).2.1 = 1 := by
    cases p <;> cases w <;> rfl
  have hpost : postR p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩ = [] := by
    unfold postR
    rw [hc]
    rfl
  rw [hpost] at hx
  simp only [List.nil_append, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
  rw [← hx]
  simp only [nsP]
  rw [h1]
  have := storeY_ge w
  split_ifs <;> omega

theorem chain_rawStore (p : Parity) (b w : Bool) :
    List.IsChain CutAdj (startC p b ++ runC p b w ++ termC p w) := by
  have hn : 0 < northRunCount b w := by cases b <;> cases w <;> decide
  have hrunH : (runC p b w).head? = some (storeX p, sourceStartY b + 1 + 0, 2) := by
    rw [runC, List.head?_map, head?_finRange hn]
    rfl
  have hrunL : (runC p b w).getLast? =
      some (storeX p, sourceStartY b + 1 + ((northRunCount b w - 1 : ℕ) : ℤ), 2) := by
    rw [runC, List.getLast?_map, getLast?_finRange hn]
    rfl
  have hstartL : (startC p b).getLast? = some (storeX p, sourceStartY b, 2) := by
    rw [startC]
    exact getLast?_append_some rfl
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨isChain_below _ (start_below p b),
    isChain_upF (storeX p) (sourceStartY b + 1) 2 (northRunCount b w), fun x hx y hy => ?_⟩,
    isChain_above _ (term_above p w),
    fun x hx y hy => ?_⟩
  · rw [hstartL, Option.mem_def, Option.some.injEq] at hx
    rw [hrunH, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact Or.inr ⟨rfl, rfl, Or.inl (by dsimp only; omega)⟩
  · rw [getLast?_append_some hrunL, Option.mem_def, Option.some.injEq] at hx
    refine cutAdj_above ?_ (term_above p w y (List.mem_of_mem_head? hy))
    rw [← hx]
    change 13 ≤ sourceStartY b + 1 + ((northRunCount b w - 1 : ℕ) : ℤ)
    cases b <;> cases w <;> decide

/-- The even return points, by pieces. -/
theorem even_pieces (w : Bool) :
    Tile.Construction.Passes.Delay.Return.evenReturnPoints w =
      ((if w then [(3, sourceStoreY w, 0), (3, 17, 0), (3, 18, 0)] else [(3, sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      (List.range 17).map (fun k : ℕ => ((3 : ℤ), (17 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)] := by
  unfold Tile.Construction.Passes.Delay.Return.evenReturnPoints
  rfl

/-- The odd return points, by pieces. -/
theorem odd_pieces (w : Bool) :
    Tile.Construction.Passes.Delay.Return.oddReturnPoints w =
      ([(3, sourceStoreY w, 0), (4, sourceStoreY w, 0), (4, sourceStoreY w, 1),
        (4, sourceStoreY w, 2), (4, sourceStoreY w, 3)] ++
        (List.range (19 - sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), sourceStoreY w + 1 + (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      (List.range 18).map (fun k : ℕ => ((5 : ℤ), (18 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)] := by
  unfold Tile.Construction.Passes.Delay.Return.oddReturnPoints
  simp only [map_bind_cast]

theorem returnPoints_even (w : Bool) :
    returnPoints .even w = Tile.Construction.Passes.Delay.Return.evenReturnPoints w := rfl

theorem returnPoints_odd (w : Bool) :
    returnPoints .odd w = Tile.Construction.Passes.Delay.Return.oddReturnPoints w := rfl

/-- A path `A ++ D ++ B`: `A` above the cut ending above, `D` a run whose first cell is above and
whose last cell is below, `B` below the cut. -/
theorem chain_ADB {A D B : List Pt} (hA : ∀ q ∈ A, 13 ≤ q.2.1) (hD : List.IsChain CutAdj D)
    (hB : ∀ q ∈ B, q.2.1 ≤ 12) {d₀ d₁ : Pt} (h0 : D.head? = some d₀)
    (h1 : D.getLast? = some d₁)
    (h0' : 13 ≤ d₀.2.1) (h1' : d₁.2.1 ≤ 12) : List.IsChain CutAdj (A ++ D ++ B) := by
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨isChain_above A hA, hD,
    fun x hx y hy => ?_⟩, isChain_below B hB, fun x hx y hy => ?_⟩
  · rw [h0, Option.mem_def, Option.some.injEq] at hy
    rw [hy] at h0'
    exact cutAdj_above (hA x (List.mem_of_getLast? hx)) h0'
  · rw [getLast?_append_some h1, Option.mem_def, Option.some.injEq] at hx
    rw [hx] at h1'
    exact cutAdj_below h1' (hB y (List.mem_of_mem_head? hy))

theorem chain_return (p : Parity) (w : Bool) : List.IsChain CutAdj (returnPoints p w) := by
  cases p
  · rw [returnPoints_even, even_pieces]
    exact chain_ADB (by cases w <;> decide) (isChain_down 3 17 3 17) (by decide)
      (d₀ := (3, 17, 3)) (d₁ := (3, 1, 3)) (by decide) (by decide) (by decide) (by decide)
  · rw [returnPoints_odd, odd_pieces]
    exact chain_ADB (by cases w <;> decide) (isChain_down 5 18 3 18) (by decide)
      (d₀ := (5, 18, 3)) (d₁ := (5, 1, 3)) (by decide) (by decide) (by decide) (by decide)

theorem finRange_returnPoint (p : Parity) (w : Bool) :
    (List.finRange (returnPoints p w).length).map (returnPoint p w) = returnPoints p w := by
  first
    | exact List.finRange_map_get (returnPoints p w)
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp [returnPoint])

theorem mem_postR {p : Parity} {w : Bool} {i : Fin (returnPoints p w).length} {d : Pt}
    (hd : d ∈ postR p w i) :
    crossesDown p w i = true ∧ d = (if p = .odd then 5 else 3, sourceStoreY w, 3) := by
  unfold postR at hd
  cases hc : crossesDown p w i
  · rw [hc] at hd
    simp at hd
  · rw [hc] at hd
    exact ⟨rfl, List.mem_singleton.mp hd⟩

theorem chain_store (p : Parity) (b w : Bool) : List.IsChain CutAdj (storeC p b w) := by
  have hY := storeY_ge w
  refine isChain_ins (by omega) cellL (preS p w) (fun _ => []) ?_ ?_ _ ?_
  · intro m hm
    simp only [List.append_nil, preS] at hm
    split_ifs at hm with h
    · change 14 ≤ m.1 1
      rw [h]
      change 14 ≤ sourceStoreY w
      omega
    · exact absurd rfl hm
  · intro m d hd
    simp only [List.append_nil, preS] at hd
    split_ifs at hd
    · rw [List.mem_singleton] at hd
      rw [hd]
      change 13 ≤ sourceStoreY w
      omega
    · simp at hd
  · have h := chain_rawStore p b w
    rw [← rawStore_cells] at h
    rwa [List.isChain_map] at h

theorem chain_ret (p : Parity) (w : Bool) : List.IsChain CutAdj (retC p w) := by
  have hY := storeY_ge w
  refine isChain_ins (by omega) (returnPoint p w) (fun _ => []) (postR p w) ?_ ?_ _ ?_
  · intro i hi
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hi
    simp only [List.nil_append] at hd
    have h := (mem_postR hd).1
    simp only [crossesDown, decide_eq_true_eq] at h
    have := h.1
    omega
  · intro i d hd
    simp only [List.nil_append] at hd
    rw [(mem_postR hd).2]
    change 13 ≤ sourceStoreY w
    omega
  · have h := chain_return p w
    rw [← finRange_returnPoint] at h
    rwa [List.isChain_map] at h

/-- **Every crossing of the cut by the unsheared station is a unit `y`-step.** -/
theorem chain_cells (p : Parity) (b w : Bool) :
    List.IsChain CutAdj ((stationPieceL p b w).map cellL) := by
  rw [cells_eq]
  have hst := chain_store p b w
  have hrt := chain_ret p w
  have hstne : storeC p b w ≠ [] := by
    obtain ⟨t, ht⟩ := rawStore_head p b w
    have hm : nsP (sourceStoreY w) (cellL (pos 0 (sourceStartY b) 0, t)) ∈ storeC p b w := by
      unfold storeC
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_mem_head? ht, by simp⟩
    exact List.ne_nil_of_mem hm
  have hrtne : retC p w ≠ [] := by
    have hm :
        nsP (sourceStoreY w) (returnPoint p w ⟨0, returnPoints_pos p w⟩) ∈ retC p w := by
      unfold retC
      exact List.mem_flatMap.mpr ⟨⟨0, returnPoints_pos p w⟩, List.mem_finRange _, by simp⟩
    exact List.ne_nil_of_mem hm
  have hloL : (loC p).getLast? = some (7, 1, 0) := by cases p <;> rfl
  -- reader ++ store
  have h1 : List.IsChain CutAdj (readerC b ++ storeC p b w) :=
    List.isChain_append.mpr ⟨isChain_below _ (reader_below b), hst, fun x hx y hy =>
      cutAdj_below (reader_below b x (List.mem_of_getLast? hx)) (store_head_below p b w y hy)⟩
  -- return ++ LO tail
  have h2 : List.IsChain CutAdj (retC p w ++ loC p) :=
    List.isChain_append.mpr ⟨hrt, isChain_below _ (lo_below p), fun x hx y hy =>
      cutAdj_below (ret_last_below p w x hx) (lo_below p y (List.mem_of_mem_head? hy))⟩
  have h3 : List.IsChain CutAdj (readerC b ++ storeC p b w ++ (retC p w ++ loC p)) :=
    List.isChain_append.mpr ⟨h1, h2, fun x hx y hy => by
      rw [getLast?_append_some (List.getLast?_eq_some_getLast hstne)] at hx
      have hx' : x ∈ (storeC p b w).getLast? := by
        rw [List.getLast?_eq_some_getLast hstne]
        exact hx
      exact cutAdj_above (store_last_above p b w x hx')
        (ret_head_above p w y (by
          rw [List.head?_append_of_ne_nil _ hrtne] at hy
          exact hy))⟩
  have h4 : List.IsChain CutAdj
      (readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC) :=
    List.isChain_append.mpr ⟨h3, isChain_below _ guide_below, fun x hx y hy =>
      cutAdj_below
        (by
          rw [getLast?_append_some (getLast?_append_some hloL), Option.mem_def,
            Option.some.injEq] at hx
          rw [← hx]
          decide)
        (guide_below y (List.mem_of_mem_head? hy))⟩
  exact List.isChain_append.mpr ⟨h4, .singleton _, fun x hx y hy => by
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]
    exact cutAdj_below (guide_below x (mem_of_getLast?_append guideC_ne hx)) (by decide)⟩

theorem cover_rawStore (p : Parity) (b w : Bool) :
    Covers ((rawStorePieceL p b w).map cellL) (rawStoreB p b w) := by
  rw [rawStore_cells]
  exact ((covers_points _).append (covers_upF _ _ _ _)).append (covers_points _)

theorem cover_return (p : Parity) (w : Bool) : Covers (returnPoints p w) (rawReturnB p w) := by
  cases p
  · rw [returnPoints_even, even_pieces]
    exact ((covers_points _).append (covers_down 3 17 3 17)).append (covers_points _)
  · rw [returnPoints_odd, odd_pieces]
    exact ((covers_points _).append (covers_down 5 18 3 18)).append (covers_points _)

theorem cover_store (p : Parity) (b w : Bool) :
    Covers (storeC p b w) ((rawStoreB p b w).map (nsB (sourceStoreY w)) ++
      [((storeX p, sourceStoreY w, 2), (storeX p, sourceStoreY w, 2))]) := by
  refine covers_ins (sourceStoreY w) cellL (preS p w) (fun _ => []) _ (cover_rawStore p b w) ?_
  intro m _ d hd
  simp only [List.append_nil, preS] at hd
  split_ifs at hd
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact ⟨_, List.mem_singleton_self _, inBox_self _⟩
  · simp at hd

theorem cover_ret (p : Parity) (w : Bool) :
    Covers (retC p w) ((rawReturnB p w).map (nsB (sourceStoreY w)) ++
      [((if p = .odd then 5 else 3, sourceStoreY w, 3),
        (if p = .odd then 5 else 3, sourceStoreY w, 3))]) := by
  refine covers_ins (sourceStoreY w) (returnPoint p w) (fun _ => []) (postR p w) _ ?_ ?_
  · rw [finRange_returnPoint]
    exact cover_return p w
  · intro i _ d hd
    simp only [List.nil_append] at hd
    rw [(mem_postR hd).2]
    exact ⟨_, List.mem_singleton_self _, inBox_self _⟩

/-- **The unsheared station cells lie in the station boxes.** -/
theorem cover_cells (p : Parity) (b w : Bool) :
    Covers ((stationPieceL p b w).map cellL) (stBoxes p b w) := by
  rw [cells_eq]
  exact ((((covers_points _).append (cover_store p b w)).append
    ((cover_ret p w).append (covers_points _))).append cover_guide).append (covers_single _)

/-- **The station cells lie in the sheared station boxes.** -/
theorem ents_cover (p : Parity) (b w : Bool) :
    Covers ((ents p b w).map Ent.c) (shearBoxes (stBoxes p b w)) := by
  rw [ents_shear]
  exact covers_shear (isChain_step (chain_cells p b w)) (cover_cells p b w)

end Tile.Construction.Passes.Lift.Lift1StationShear



end

-- source: Tile.Construction.Passes.Fup.Cells
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Cells

open Tile.Construction.Passes.Lift.Lift1J (Pt P3)

open Tile.Geometry.Segments (Covers InReg BoxIn InBox region_of_covers)

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR cellR annotateR_cells TR LoR WR HR eT eLo eW eH boxT boxLo boxW boxH coverT coverLo coverW coverH)

/-- The cells of the reset tail and its fork are covered by `boxT`. -/
theorem coverTR : Covers (TR.map cellR) boxT := by
  rw [← annotateR_cells (31, 1, 0) TR]
  exact coverT

/-- The cells of a segment (lower path and west chain) are covered by its boxes. -/
theorem coverSeg (east : Bool) : Covers ((LoR east ++ WR).map cellR) (boxLo east ++ boxW) := by
  rw [List.map_append, ← annotateR_cells (31, 8, 5) (LoR east), ← annotateR_cells (30, 8, 5) WR]
  exact (coverLo east).append coverW

/-- The cells of the head are covered by `boxH`. -/
theorem coverHR : Covers (HR.map cellR) boxH := by
  rw [← annotateR_cells (-1, 8, 5) HR]
  exact coverH

open Tile.Geometry.Shear (shP shear shearGo getLast?_append_some)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned axisSegment_last polyline_last)

open Tile.Construction.Passes.Lift.PolylineShear (isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (headCorners lowerCorners)

open Tile.Geometry.Segments (covers_single)

open Tile.Construction.Passes.Lift.Lift1J (Parity MoveL ents stationL)

open Tile.Construction.Passes.Lift.Lift1StationShear (cellL annotate_cells ents_cover stBoxes)

/-- The cells of a station are covered by its sheared boxes. -/
theorem coverSt (p : Parity) (b w : Bool) :
    Covers ((stationL p b w).map cellL) (Tile.Geometry.Shear.shearBoxes (stBoxes p b w)) := by
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)]
  exact ents_cover p b w

open Tile.Construction.Passes.Lift.Lift1StationShear (ents_shear cells_eq rawStore_cells storeC termC)

open Tile.Geometry.Shear (nsP)

open Tile.Geometry.Shear (crossDown crossUp Step bridge_up_cells bridge_down_cells isChain_step isChain_of_forall isChain_flatMap nsP_side map_finRange_val)

open Tile.Construction.Passes.Lift.Lift1StationShear (chain_cells cover_cells cover_ret cover_guide readerC loC guideC retC startC runC preS reader_below start_below term_above storeY_ge)

end Tile.Construction.Passes.Fup.Cells



end

-- source: Tile.Construction.Passes.Fup.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.Tables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Tables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

@[simp] theorem shiftEntry_cell (n : ℕ) (e : Entry) : (shiftEntry n e).cell = e.cell := (rfl)

@[simp] theorem shiftEntry_row (n : ℕ) (e : Entry) : (shiftEntry n e).row = e.row + n := (rfl)

/-- Placing a typed move by `entOf 0` keeps its cell. -/
theorem cells_entOf0 {α : Type} (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab)
    (L : List (Position 3 × PhysicalTile 3 α)) :
    (L.map (Tile.Construction.Passes.Fup.TypedTables.entOf 0 g)).map Entry.cell =
      L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, Tile.Construction.Passes.Fup.TypedTables.entOf,
    Entry.cell, Tile.Construction.Passes.Lift.Lift1J.P3, Int.add_zero]

/-- **The pass-0 station cells are the station's cells.** -/
theorem stationTable_cells0 (p b : Bool) :
    (stationTable 0 p b).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) b b).map
          Tile.Construction.Passes.Lift.Lift1StationShear.cellL := by
  cases p <;> cases b
  all_goals exact cells_entOf0 _ _

end Tile.Construction.Passes.Fup.Tables



end

-- source: Tile.Construction.Passes.Fup.RouteTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

/-- Placing a typed move by `entOf dx` and shifting back by `-dx` keeps its cell. -/
theorem cell_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (m) :
    Entry.cell (shiftX sx (Tile.Construction.Passes.Fup.TypedTables.entOf dx g m)) =
      Tile.Construction.Passes.Lift.Lift1J.P3 m.1 := by
  simp only [Tile.Construction.Passes.Fup.TypedTables.entOf, shiftX, Entry.cell,
    Tile.Construction.Passes.Lift.Lift1J.P3]
  congr 1
  omega

/-- The cells of a list of placed and shifted-back typed moves. -/
theorem cells_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (L : List _) :
    ((L.map (Tile.Construction.Passes.Fup.TypedTables.entOf dx g)).map (shiftX sx)).map
      Entry.cell = L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  exact List.map_congr_left fun m _ => cell_entOf dx sx hs g m

/-- **The pass-0 prefix cells are the reset tail's cells.** -/
theorem prefixTable_cells0 (p : Bool) :
    (prefixTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf (-31) 31 (by decide) _ _
  · exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 segment cells are the segment piece's cells.** -/
theorem segTable_cells0 (p east : Bool) :
    (segTable 0 p east).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR east ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p <;> cases east
  all_goals exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 head cells are the head piece's cells.** -/
theorem headTable_cells0 (p : Bool) :
    (headTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf 1 (-1) (by decide) _ _
  · exact cells_entOf 1 (-1) (by decide) _ _

end Tile.Construction.Passes.Fup.RouteTables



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

open Tile.Geometry.Segments (axisSegment polyFrom)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- `disjB` from a cell-pair fact (`disjB` keeps the pairs at offset `v`). -/
theorem _root_.Tile.Construction.Passes.Cbp.GridNodup.disjB_of_forall {A B : List Pt} {v : Pt}
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ b + v) : disjB A B v = true := by
  unfold disjB
  simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq]
  intro a ha b hb
  exact h a ha.1 b hb.1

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

-- source: Tile.Construction.Passes.Fup.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt cbpLevel writeRead)

/-- A row shift does not move the cells of a table. -/
theorem entryPts_shiftEntries (n : ℕ) (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    entryPts (Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries n t) = entryPts t := by
  simp only [entryPts, Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries, List.map_map]
  rfl

/-- Nor does it after a column shift. -/
theorem entryPts_shiftX_shiftEntries (dx : ℤ) (n : ℕ)
    (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    entryPts ((Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries n t).map
      (Tile.Construction.Passes.Fup.RouteTables.shiftX dx)) =
      entryPts (t.map (Tile.Construction.Passes.Fup.RouteTables.shiftX dx)) := by
  simp only [entryPts, Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries, List.map_map]
  rfl

theorem stationPts_eq (j : Fin 9) (p b : Bool) :
    entryPts (Tile.Construction.Passes.Fup.Tables.stationTable j p b) = stationPts0 p b := by
  unfold stationPts0
  fin_cases j <;> cases p <;> cases b <;>
    first | exact entryPts_shiftEntries _ _ | rfl

theorem prefixPts_eq (j : Fin 9) (p : Bool) :
    entryPts (Tile.Construction.Passes.Fup.RouteTables.prefixTable j p) = prefixPts0 p := by
  unfold prefixPts0 Tile.Construction.Passes.Fup.RouteTables.prefixTable
  fin_cases j <;> cases p <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

theorem segPts_eq (j : Fin 9) (p east : Bool) :
    entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable j p east) = segPts0 p east := by
  unfold segPts0 Tile.Construction.Passes.Fup.RouteTables.segTable
  fin_cases j <;> cases p <;> cases east <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

theorem headPts_eq (j : Fin 9) (p : Bool) :
    entryPts (Tile.Construction.Passes.Fup.RouteTables.headTable j p) = headPts0 p := by
  unfold headPts0 Tile.Construction.Passes.Fup.RouteTables.headTable
  fin_cases j <;> cases p <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

/-- **Every FUP pass is the pass-`0` level.** -/
theorem fupLevel_eq (j : Fin 9) (p : Bool) : fupLevel j p = fupLevel 0 p := by
  simp only [fupLevel, stationPts_eq, prefixPts_eq, segPts_eq, headPts_eq]

section Covers

open Tile.Geometry.Segments (Covers InReg BoxesShiftApart)

/-- The cells of a FUP entry table are the entries' cells. -/
theorem entryPts_eq (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    entryPts t = t.map Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell := by
  unfold entryPts
  refine List.map_congr_left fun e _ => ?_
  simp [toPt, Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry]

/-- The pass-`0` level in piece cells. -/
theorem fupLevel_zero (p : Bool) : fupLevel 0 p =
    { dom := fupDom
      S := fun d => (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) d.1
                      d.1).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL
      Lst := Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            Tile.Construction.Passes.Lift.Lift1RouteJ.cellR
      NL := (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR
      Fst := Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR } := by
  simp only [fupLevel, entryPts_eq, Tile.Construction.Passes.Fup.Tables.stationTable_cells0,
    Tile.Construction.Passes.Fup.RouteTables.prefixTable_cells0,
        Tile.Construction.Passes.Fup.RouteTables.segTable_cells0,
    Tile.Construction.Passes.Fup.RouteTables.headTable_cells0]

/-- Every installed pass has the same rule-origin geometry. -/
theorem fupGeom_eq (j : Fin 9) (p : Bool) : fupGeom p = fupLevel j p := by
  exact ((fupLevel_eq j p).trans (fupLevel_zero p)).symm

theorem fupGeom_dom (p : Bool) : (fupGeom p).dom = fupDom := rfl

theorem covLst : Covers (Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
    (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR)
    (Tile.Construction.Passes.Lift.Lift1RouteJ.boxT ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.boxLo true ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.boxW)) :=
  Tile.Construction.Passes.Fup.Cells.coverTR.append (Tile.Construction.Passes.Fup.Cells.coverSeg
      true)

end Covers

end Tile.Construction.Passes.Fup.Level



end

-- source: Tile.Construction.Passes.Fan.Level
section

set_option autoImplicit false

set_option Elab.async false

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

/-- The cells of a station are the source station positions of the transition's written bits
(`Tile.Construction.Passes.Fan.Positions.stationPiece_positions`): the control state enters only
through `output s b`. -/
theorem pts_stationPiece (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    pts (Tile.Construction.Passes.Fan.Station.stationPiece p s b) =
      (Tile.Construction.Passes.Fan.Positions.stationPositions p b
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b)).map toPt := by
  rw [← Tile.Construction.Passes.Fan.Positions.stationPiece_positions, List.map_map]
  rfl

end Tile.Construction.Passes.Fan.Level

namespace Tile.Construction.Passes.Fan.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

open Tile.Checker.SegmentBoxes (Box Cover inBoxB inBoxB_segBox segBox segBox_left cornerBoxes cover_polyline segsOf cover_segsOf apartAllB ne_shift_of_covers)

theorem disjB_of_covers {A B : List Pt} {S T : List Box} {v : Pt} (hA : Cover A S) (hB : Cover B T)
    (h : apartAllB S T v = true) : disjB A B v = true :=
  Tile.Construction.Passes.Cbp.GridNodup.disjB_of_forall fun _ ha _ hb => ne_shift_of_covers hA hB
    h ha hb

/-- The FAN geometry's `axisSegment` is the library one (same body). -/
theorem axisSegment_eq (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b =
        Tile.Checker.SegmentBoxes.axisSegment
      a b := rfl

/-- The FAN geometry's `polyline` is the library one. -/
theorem polyline_eq : ∀ xs : List Pt,
    Tile.Construction.Passes.Fan.StructuralGuide.polyline xs = Tile.Checker.SegmentBoxes.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [Tile.Geometry.Segments.polyline_cons_cons]
    simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
    rw [axisSegment_eq, polyline_eq (b :: rest)]

/-- **A FAN polyline lies in the boxes of its corner segments.** -/
theorem cover_fpolyline (xs : List Pt) :
    Cover (Tile.Construction.Passes.Fan.StructuralGuide.polyline xs) (cornerBoxes xs) := by
  rw [polyline_eq]
  exact cover_polyline xs

/-- A single cell in its point box. -/
theorem inBoxB_of_eq {a c : Pt} (h : c = a) : inBoxB (segBox a a) c = true := by
  rw [h]
  exact segBox_left a a

theorem toPt_pos (q : Pt) : toPt (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2) = q := by
  obtain ⟨x, y, z⟩ := q
  simp [toPt, Tile.Checker.TreeStock.pos]

theorem mem_pts {α : Type} {l : List (Position 3 × α)} {q : Pt} :
    q ∈ pts l ↔ ∃ m ∈ l, toPt m.1 = q := by
  simp [pts]

/-- The cells of a serial piece are its points. -/
theorem serial_sub (xs : List Pt) (pr : Pt) (inc : _) (edge : _) (fp : _)
    (m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 _) (hm : m ∈
      Tile.Construction.Passes.Fan.Route.serialPiece xs pr inc edge fp) :
    toPt m.1 ∈ xs := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  simp only
  rw [toPt_pos]
  exact List.getElem_mem _

/-- **The head prefix and the bay gate lie in the head's corner boxes**, for every bay at once. -/
theorem cover_Fst (p : Bool) (bay : Fin 3) : Cover (fanLevel p bay).Fst (segsFst bay) := by
  intro q hq
  simp only [fanLevel, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · obtain ⟨m, hm, rfl⟩ := mem_pts.mp hq
    have hm' := List.mem_of_mem_take hm
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead, List.mem_map] at hm'
    obtain ⟨i, -, rfl⟩ := hm'
    simp only
    rw [toPt_pos]
    have hmem : Tile.Construction.Passes.Fan.Route.point
      (Tile.Construction.Passes.Fan.Route.headPoints (-1)) i ∈
        Tile.Construction.Passes.Fan.StructuralGuide.polyline headCs := List.getElem_mem _
    obtain ⟨s, hs, hin⟩ := cover_fpolyline headCs _ hmem
    exact ⟨s, List.mem_append_left _ hs, hin⟩
  · exact ⟨segBox (gate bay) (gate bay), List.mem_append_right _ (List.mem_singleton.mpr rfl),
      segBox_left _ _⟩

/-- The west run of a route segment at column `x`: 30 cells `(x - 2 - i, 8, 5)`. -/
theorem west_cover (p : Bool) (x : ℤ) (m : Position 3 ×
  Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 _)
    (hm : m ∈ Tile.Construction.Passes.Fan.Route.westRoutePiece p x) :
    inBoxB (segBox (x - 2, 8, 5) (x - 31, 8, 5)) (toPt m.1) = true := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  have hi := i.isLt
  have e : toPt (Tile.Checker.TreeStock.pos (x - 2 - (i.val : Int)) 8 5) = (x - 2 - (i.val :
    Int), 8, 5) :=
    toPt_pos (x - 2 - (i.val : Int), 8, 5)
  change inBoxB _ (toPt (Tile.Checker.TreeStock.pos (x - 2 - (i.val : Int)) 8 5)) = true
  rw [e]
  apply inBoxB_segBox
  · change (x - 2 ≤ x - 2 - (i.val : Int) ∧ x - 2 - (i.val : Int) ≤ x - 31) ∨
      (x - 31 ≤ x - 2 - (i.val : Int) ∧ x - 2 - (i.val : Int) ≤ x - 2)
    omega
  · exact Tile.Checker.SegmentBoxes.between_left _ _
  · exact Tile.Checker.SegmentBoxes.between_left _ _

theorem cover_segment (p first : Bool) :
    Cover (pts (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1)) (segsSeg first) := by
  intro q hq
  obtain ⟨m, hm, rfl⟩ := mem_pts.mp hq
  simp only [Tile.Construction.Passes.Fan.Route.segmentPiece, List.mem_append,
    List.mem_singleton] at hm
  have hx : Tile.Construction.Passes.Fan.Route.routeColumn 1 = 31 := by
    simp [Tile.Construction.Passes.Fan.Route.routeColumn]
  rcases hm with (hm | hm) | rfl
  · simp only [Tile.Construction.Passes.Fan.Route.lowerPiece] at hm
    have h := serial_sub _ _ _ _ _ m hm
    rw [hx] at h
    obtain ⟨s, hs, hin⟩ := cover_fpolyline _ _ h
    exact ⟨s, List.mem_append_left _ hs, hin⟩
  · have h := west_cover p _ m hm
    rw [hx] at h
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, h⟩
  · refine ⟨segBox (31 - 32, 8, 5) (31 - 32, 8, 5),
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)),
        inBoxB_of_eq ?_⟩
    rw [hx]
    exact toPt_pos (31 - 32, 8, 5)

theorem cover_NL (p : Bool) (bay : Fin 3) : Cover (fanLevel p bay).NL (segsSeg false) := by
  simpa only [fanLevel] using cover_segment p false

theorem cover_Lst (p : Bool) (bay : Fin 3) : Cover (fanLevel p bay).Lst segsLst := by
  intro q hq
  obtain ⟨m, hm, rfl⟩ := mem_pts.mp hq
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset, List.mem_map] at hm
  obtain ⟨m0, hm0, rfl⟩ := hm
  simp only [List.mem_append, List.mem_singleton] at hm0
  rcases hm0 with (hm0 | rfl) | hm0
  · simp only [Tile.Construction.Passes.Fan.Route.tailPiece] at hm0
    have h := List.mem_of_mem_dropLast (serial_sub _ _ _ _ _ m0 hm0)
    obtain ⟨s, hs, hin⟩ := cover_fpolyline tailCs _ (by simpa [tailCs] using h)
    exact ⟨s, List.mem_append_left _ (List.mem_append_left _ hs), hin⟩
  · exact ⟨segBox (31, 8, 5) (31, 8, 5),
      List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
      inBoxB_of_eq (by
        exact toPt_pos (31, 8, 5))⟩
  · obtain ⟨s, hs, hin⟩ := cover_segment p true (toPt m0.1) (mem_pts.mpr ⟨m0, by simpa using
    hm0, rfl⟩)
    exact ⟨s, List.mem_append_right _ hs, hin⟩

/-- The straight-run boxes of the readers, stores and returns (short literal lists, one `coverB`
check per case). -/
theorem cover_readers (b : Bool) :
    Cover ((Tile.Construction.Passes.Fan.Positions.readerPositions b).map toPt)
      (segsOf ((Tile.Construction.Passes.Fan.Positions.readerPositions b).map toPt)) := by
  cases b <;> exact cover_segsOf (by decide +kernel)

theorem cover_stores (p b w : Bool) :
    Cover ((Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b w).map toPt)
      (segsOf ((Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b w).map toPt)) := by
  cases p <;> cases b <;> cases w <;> exact cover_segsOf (by decide +kernel)

theorem cover_returns (p w : Bool) :
    Cover ((Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p w).map toPt)
      (segsOf ((Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p w).map toPt)) := by
  cases p <;> cases w <;> exact cover_segsOf (by decide +kernel)

theorem guidePoints_eq : Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
    Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCs := rfl

/-- **A station lies in the boxes of its excursion and guide corners and of its short literal
parts.** -/
theorem cover_S (p : Bool) (bay : Fin 3) (d : Bits) : Cover ((fanLevel p bay).S d) (segsS p d) := by
  intro q hq
  have hq' : q ∈ (Tile.Construction.Passes.Fan.Positions.stationPositions p d.1
      (Tile.Construction.Passes.Fan.StructuralMachine.output (repState d.2.2) d.1)).map toPt := by
    rw [← pts_stationPiece]
    exact hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq'
  simp only [Tile.Construction.Passes.Fan.Positions.stationPositions, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | rfl
  · obtain ⟨s, hs, hin⟩ := cover_readers _ (toPt x) (List.mem_map_of_mem hx)
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_append_left _ <| List.mem_append_left _ hs, hin⟩
  · obtain ⟨s, hs, hin⟩ := cover_stores _ _ _ (toPt x) (List.mem_map_of_mem hx)
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_append_left _ (List.mem_append_right _ hs), hin⟩
  · simp only [Tile.Construction.Passes.Fan.Positions.excursionPositions, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rw [toPt_pos]
    have hmem : Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint _ i ∈
        Tile.Construction.Passes.Fan.StructuralGuide.polyline
          (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners _) :=
      List.getElem_mem _
    obtain ⟨s, hs, hin⟩ := cover_fpolyline _ _ hmem
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _
      (List.mem_append_right _ hs), hin⟩
  · obtain ⟨s, hs, hin⟩ := cover_returns _ _ (toPt x) (List.mem_map_of_mem hx)
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ (List.mem_append_right _ hs), hin⟩
  · simp only [Tile.Construction.Passes.Fan.Positions.guidePositions, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rw [toPt_pos]
    have hmem : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i ∈
        Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCs := by
      rw [← guidePoints_eq]
      exact List.getElem_mem _
    obtain ⟨s, hs, hin⟩ := cover_fpolyline _ _ hmem
    exact ⟨s, List.mem_append_left _ (List.mem_append_right _ hs), hin⟩
  · exact ⟨segBox (31, 1, 0) (31, 1, 0), List.mem_append_right _ (List.mem_singleton.mpr rfl),
      inBoxB_of_eq (by
        exact toPt_pos (31, 1, 0))⟩

/-- A cover by unoriented corner pairs gives a cover by normalized boxes. -/
theorem cover_of_covers {L : List Pt} {bs : List (Pt × Pt)}
    (h : Tile.Geometry.Segments.Covers L bs) :
    Cover L (bs.map fun ab => segBox ab.1 ab.2) := by
  intro q hq
  obtain ⟨ab, hab, hin⟩ := h q hq
  refine ⟨segBox ab.1 ab.2, List.mem_map.mpr ⟨ab, hab, rfl⟩, ?_⟩
  apply (Tile.Checker.SegmentBoxes.inBoxB_iff _ _).2
  rcases hin with ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩
  exact ⟨⟨⟨⟨⟨hx0, hx1⟩, hy0⟩, hy1⟩, hz0⟩, hz1⟩

theorem cover_fupGeomS (p : Bool) (d : Bits) :
    Cover ((Tile.Construction.Passes.Fup.Level.fupGeom p).S d) (fupSegsS p d) := by
  exact cover_of_covers (Tile.Construction.Passes.Fup.Cells.coverSt _ _ _)

theorem cover_fupGeomLst (p : Bool) :
    Cover (Tile.Construction.Passes.Fup.Level.fupGeom p).Lst fupSegsLst := by
  exact cover_of_covers Tile.Construction.Passes.Fup.Level.covLst

theorem cover_fupGeomNL (p : Bool) :
    Cover (Tile.Construction.Passes.Fup.Level.fupGeom p).NL fupSegsNL := by
  exact cover_of_covers (Tile.Construction.Passes.Fup.Cells.coverSeg false)

theorem cover_fupGeomFst (p : Bool) :
    Cover (Tile.Construction.Passes.Fup.Level.fupGeom p).Fst fupSegsFst := by
  exact cover_of_covers Tile.Construction.Passes.Fup.Cells.coverHR

theorem fanLevel_dom (p : Bool) (bay : Fin 3) : (fanLevel p bay).dom = fanDom := rfl

end Tile.Construction.Passes.Fan.Level.Boxes

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

open Boxes

theorem fup_fan_ok_false_1_same_0 :
    pairSameAt (fupLevel 8 false) (fanLevel true 1) 7 readRead (false, false, 0) = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_false_1_same_1 :
    pairSameAt (fupLevel 8 false) (fanLevel true 1) 7 readRead (true, false, 0) = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_false_1_rest : pairSameRest (fupLevel 8 false) (fanLevel true 1) 7 = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_false_1_right_geom :
    pairRight (Tile.Construction.Passes.Fup.Level.fupGeom false) (fanLevel true 1) 7 = true := by
  simp only [pairRight, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _)
      (by decide +kernel))

theorem fup_fan_ok_false_1_right : pairRight (fupLevel 8 false) (fanLevel true 1) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_false_1_right_geom

theorem fup_fan_ok_false_1_left_geom :
    pairLeft (Tile.Construction.Passes.Fup.Level.fupGeom false) (fanLevel true 1) 7 = true := by
  simp only [pairLeft, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _
        | with_reducible exact Boxes.cover_fupGeomLst _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _)
      (by decide +kernel))

theorem fup_fan_ok_false_1_left : pairLeft (fupLevel 8 false) (fanLevel true 1) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_false_1_left_geom

theorem fup_fan_ok_false_1 : pairOK (fupLevel 8 false) (fanLevel true 1) 7 readRead = true := by
  refine pairOK_of_parts (fun d hd => ?_)
    fup_fan_ok_false_1_rest fup_fan_ok_false_1_right fup_fan_ok_false_1_left
  simp only [fupLevel, Tile.Construction.Passes.Fup.Level.fupDom, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [fup_fan_ok_false_1_same_0, fup_fan_ok_false_1_same_1]

theorem fup_fan_ok_false_2_same_0 :
    pairSameAt (fupLevel 8 false) (fanLevel true 2) 7 readRead (false, false, 0) = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_false_2_same_1 :
    pairSameAt (fupLevel 8 false) (fanLevel true 2) 7 readRead (true, false, 0) = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_false_2_rest : pairSameRest (fupLevel 8 false) (fanLevel true 2) 7 = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_false_2_right_geom :
    pairRight (Tile.Construction.Passes.Fup.Level.fupGeom false) (fanLevel true 2) 7 = true := by
  simp only [pairRight, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _)
      (by decide +kernel))

theorem fup_fan_ok_false_2_right : pairRight (fupLevel 8 false) (fanLevel true 2) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_false_2_right_geom

theorem fup_fan_ok_false_2_left_geom :
    pairLeft (Tile.Construction.Passes.Fup.Level.fupGeom false) (fanLevel true 2) 7 = true := by
  simp only [pairLeft, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _
        | with_reducible exact Boxes.cover_fupGeomLst _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _)
      (by decide +kernel))

theorem fup_fan_ok_false_2_left : pairLeft (fupLevel 8 false) (fanLevel true 2) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_false_2_left_geom

theorem fup_fan_ok_false_2 : pairOK (fupLevel 8 false) (fanLevel true 2) 7 readRead = true := by
  refine pairOK_of_parts (fun d hd => ?_)
    fup_fan_ok_false_2_rest fup_fan_ok_false_2_right fup_fan_ok_false_2_left
  simp only [fupLevel, Tile.Construction.Passes.Fup.Level.fupDom, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [fup_fan_ok_false_2_same_0, fup_fan_ok_false_2_same_1]

theorem fup_fan_ok_true_1_same_0 :
    pairSameAt (fupLevel 8 true) (fanLevel false 1) 7 readRead (false, false, 0) = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_true_1_same_1 :
    pairSameAt (fupLevel 8 true) (fanLevel false 1) 7 readRead (true, false, 0) = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_true_1_rest : pairSameRest (fupLevel 8 true) (fanLevel false 1) 7 = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_true_1_right_geom :
    pairRight (Tile.Construction.Passes.Fup.Level.fupGeom true) (fanLevel false 1) 7 = true := by
  simp only [pairRight, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _)
      (by decide +kernel))

theorem fup_fan_ok_true_1_right : pairRight (fupLevel 8 true) (fanLevel false 1) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_true_1_right_geom

theorem fup_fan_ok_true_1_left_geom :
    pairLeft (Tile.Construction.Passes.Fup.Level.fupGeom true) (fanLevel false 1) 7 = true := by
  simp only [pairLeft, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _
        | with_reducible exact Boxes.cover_fupGeomLst _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _)
      (by decide +kernel))

theorem fup_fan_ok_true_1_left : pairLeft (fupLevel 8 true) (fanLevel false 1) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_true_1_left_geom

theorem fup_fan_ok_true_1 : pairOK (fupLevel 8 true) (fanLevel false 1) 7 readRead = true := by
  refine pairOK_of_parts (fun d hd => ?_)
    fup_fan_ok_true_1_rest fup_fan_ok_true_1_right fup_fan_ok_true_1_left
  simp only [fupLevel, Tile.Construction.Passes.Fup.Level.fupDom, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [fup_fan_ok_true_1_same_0, fup_fan_ok_true_1_same_1]

theorem fup_fan_ok_true_2_same_0 :
    pairSameAt (fupLevel 8 true) (fanLevel false 2) 7 readRead (false, false, 0) = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_true_2_same_1 :
    pairSameAt (fupLevel 8 true) (fanLevel false 2) 7 readRead (true, false, 0) = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_true_2_rest : pairSameRest (fupLevel 8 true) (fanLevel false 2) 7 = true := by
  ((
      (
          simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
            Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
            Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
                Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
            Tile.Construction.Passes.Cbp.GridNodup.pairRight,
                Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
            Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
                decide_eq_true_eq,
            Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
            Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
                Tile.Construction.Passes.Fan.Level.fanDom,
            Tile.Construction.Passes.Fup.Level.fupDom]
          repeat' apply And.intro
          all_goals first
            | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))))
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel))
            | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
                (by ((
                        first
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                            | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by ((
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
                                               | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
                                               | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel)))) (by decide +kernel)))
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
            | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
            | (left; decide +kernel))))

theorem fup_fan_ok_true_2_right_geom :
    pairRight (Tile.Construction.Passes.Fup.Level.fupGeom true) (fanLevel false 2) 7 = true := by
  simp only [pairRight, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _)
      (by decide +kernel))

theorem fup_fan_ok_true_2_right : pairRight (fupLevel 8 true) (fanLevel false 2) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_true_2_right_geom

theorem fup_fan_ok_true_2_left_geom :
    pairLeft (Tile.Construction.Passes.Fup.Level.fupGeom true) (fanLevel false 2) 7 = true := by
  simp only [pairLeft, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _
        | with_reducible exact Boxes.cover_fupGeomLst _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _)
      (by decide +kernel))

theorem fup_fan_ok_true_2_left : pairLeft (fupLevel 8 true) (fanLevel false 2) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_true_2_left_geom

theorem fup_fan_ok_true_2 : pairOK (fupLevel 8 true) (fanLevel false 2) 7 readRead = true := by
  refine pairOK_of_parts (fun d hd => ?_)
    fup_fan_ok_true_2_rest fup_fan_ok_true_2_right fup_fan_ok_true_2_left
  simp only [fupLevel, Tile.Construction.Passes.Fup.Level.fupDom, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [fup_fan_ok_true_2_same_0, fup_fan_ok_true_2_same_1]

theorem fup_fan_ok_proof (p : Bool) (bay : Fin 3) :
    pairOK (fupLevel 8 p) (fanLevel (!p) bay) 7 readRead = true := by
  fin_cases bay <;> cases p
  · exact fup_fan_ok_false_0
  · exact fup_fan_ok_true_0
  · exact fup_fan_ok_false_1
  · exact fup_fan_ok_true_1
  · exact fup_fan_ok_false_2
  · exact fup_fan_ok_true_2

end Tile.Construction.Passes.Fan.Level



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.Level in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Cbp.GridNodup in
open Tile.Construction.Passes.Cbp.Level (toPt) in
open Tile.Construction.Passes.Fup.Level (fupLevel readRead) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Cbp.GridNodup in
open Tile.Construction.Passes.Cbp.Level (toPt) in
open Tile.Construction.Passes.Fup.Level (fupLevel readRead) in
open Tile.Checker.SegmentBoxes (Box Cover inBoxB segBox cornerBoxes segsOf apartAllB) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Cbp.GridNodup in
open Tile.Construction.Passes.Cbp.Level (toPt) in
open Tile.Construction.Passes.Fup.Level (fupLevel readRead) in
open Tile.Construction.Passes.Fan.Level.Boxes in
theorem solution :
    ∀ (p : Bool) (bay : Fin 3),
    pairOK (fupLevel 8 p) (fanLevel (!p) bay) 7 readRead = true :=
  @Tile.Construction.Passes.Fan.Level.fup_fan_ok_proof
end
