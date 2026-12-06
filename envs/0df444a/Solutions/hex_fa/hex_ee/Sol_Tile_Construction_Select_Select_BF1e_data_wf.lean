-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF1e.data_wf
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:09:11.034261+00:00
-- url     : https://prove2.me/submissions/f73a6b7a-4b40-4d87-8e6b-7003f3279777

import Definitions.hex_21.hex_bd.Def_Tile_Construction_Select_BF1oGenerated_grp
import Definitions.hex_5e.hex_a0.Def_Tile_Construction_Select_Transfer
import Definitions.hex_93.hex_77.Def_Tile_Construction_Select_Station
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Computability.Primrec.List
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

-- source: Tile.Construction.Select.Side
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- Overwriting entries preserves the number of option rows. -/
theorem setRows_length (t : List (List (Bool × Nat)))
    (rows : List (Nat × List (Bool × Nat))) :
    (setRows t rows).length = t.length := by
  induction rows generalizing t with
  | nil => rfl
  | cons row rows ih =>
      change (setRows (t.set row.1 row.2) rows).length = t.length
      rw [ih, List.length_set]

/-- A row predicate survives an overwrite when it holds for the new row. -/
theorem all_set (p : List (Bool × Nat) → Bool) (t : List (List (Bool × Nat)))
    (index : Nat) (row : List (Bool × Nat))
    (ht : t.all p = true) (hr : p row = true) :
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

/-- Every overwrite preserves a row predicate certified for each replacement. -/
theorem setRows_all (p : List (Bool × Nat) → Bool)
    (t : List (List (Bool × Nat))) (rows : List (Nat × List (Bool × Nat)))
    (ht : t.all p = true) (hr : rows.all (fun row => p row.2) = true) :
    (setRows t rows).all p = true := by
  induction rows generalizing t with
  | nil => exact ht
  | cons row rows ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hr
      change (setRows (t.set row.1 row.2) rows).all p = true
      exact ih _ (all_set p t row.1 row.2 ht hr.1) hr.2

/-- The side-digit changes preserve the number of rows for every base table. -/
theorem optTable_length (base : List (List (Bool × Nat))) (d : Nat) :
    (optTable base d).length = base.length := by
  simp only [optTable, setRows_length]

/-- Side-digit changes preserve any row property shared by the base and the
six replacement rows, without inspecting the generated table. -/
theorem optTable_all (p : List (Bool × Nat) → Bool)
    (base : List (List (Bool × Nat))) (d : Nat)
    (hb : base.all p = true)
    (hzero : bit0Rows.all (fun row => p row.2) = true)
    (hone : bit1Rows.all (fun row => p row.2) = true) :
    (optTable base d).all p = true := by
  have hzero' : (if d % 2 = 1 then bit0Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hzero
    · rfl
  have hone' : (if d / 2 % 2 = 1 then bit1Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hone
    · rfl
  unfold optTable
  exact setRows_all p _ _ (setRows_all p base _ hb hzero') hone'

end Tile.Construction.Select.Select.BFSide



end

-- source: Tile.Checker.TreeStockFast
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

theorem tripleKey_injective : Function.Injective tripleKey := by
  intro p q h
  simp only [tripleKey, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem tripleKey_eq_iff (p q : Position 3) : tripleKey p = tripleKey q ↔ p = q :=
    tripleKey_injective.eq_iff

theorem mem_map_tripleKey (p : Position 3) (l : List (Position 3)) :
    tripleKey p ∈ l.map tripleKey ↔ p ∈ l := List.mem_map_of_injective tripleKey_injective

namespace Stock

variable (s : Stock)

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Select.Fast
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Checker.IndexTree

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT optsT keyT_eq optsT_eq build build_spec)

section Tree

variable (t : T Rec)

end Tree

namespace Data

variable (D : Data) (h : TreeOK D)

include h

end Data

section Codes

variable {σ : Type}

end Codes

section Fast

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Fast

section Cells

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (tripleKey tripleKey_eq_iff mem_map_tripleKey)

theorem routeDirectionF_eq (current next : Position 3) :
    routeDirectionF current next = routeDirection current next := by
  unfold routeDirectionF routeDirection
  simp only [tripleKey_eq_iff]

theorem geomF_eq (p : Position 3) : geomF p = Data.geomB p := by
  simp only [geomF, Data.geomB, tripleKey_eq_iff]

namespace Data

variable (D : Data)

theorem othersF_eq (occ : List (Position 3)) (p : Position 3) (κ : Kind) (o : Direction 3) :
    D.othersF (occ.map tripleKey) p κ o = D.othersB occ p κ o := by
  simp only [othersF, othersB, mem_map_tripleKey]

/-- **The triple route check computes the same Boolean as `routeB`.** -/
theorem routeF_eq (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      D.routeF b bp final (occ.map tripleKey) l = D.routeB b bp final occ l
  | [], _ => rfl
  | [x], occ => by
      simp only [routeF, routeB, mem_map_tripleKey, othersF_eq]
  | x :: y :: rest, occ => by
      have ih := routeF_eq b bp final (y :: rest) (x.1 :: occ)
      simp only [List.map_cons] at ih
      obtain ⟨py, κy, my⟩ := y
      cases my <;>
        simp only [routeF, routeB, routeDirectionF_eq, tripleKey_eq_iff, mem_map_tripleKey,
            othersF_eq, ih]

end Data

end Cells

end Tile.Construction.Select.Select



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

theorem withTable_luKind : (D.withTable kt ot).luKind = D.luKind := rfl

theorem withTable_choiceKind : (D.withTable kt ot).choiceKind = D.choiceKind := rfl

/-- The class-site check reads the stock only. -/
theorem withTable_completeB : (D.withTable kt ot).completeB = D.completeB := rfl

/-- The route check reads the stock only (by the recursion of `routeB`). -/
theorem withTable_routeB_apply (b bp final : Bool) :
    ∀ (occ : List (Tile.Geometry.Position 3)) (l : List Slot),
      (D.withTable kt ot).routeB b bp final occ l = D.routeB b bp final occ l
  | _, [] => by simp only [routeB]
  | occ, [x] => by
      simp only [routeB]
      rfl
  | occ, x :: y :: rest => by
      simp only [routeB, withTable_routeB_apply b bp final (x.1 :: occ) (y :: rest)]
      rfl

theorem withTable_routeB : (D.withTable kt ot).routeB = D.routeB := by
  funext b bp final occ l
  exact withTable_routeB_apply D kt ot b bp final occ l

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

/-- The fork slot carries the choice kind (one entry per shape). -/
theorem fork_kind (odd b bp : Bool) :
    (((stock odd).slots b bp)[forkIdx b]?).map (fun s => s.2.1) =
      some ((stock odd).choiceKind b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

/-- **No shape repeats a cell**: the half-open segment boxes are pairwise apart and the first
corner lies in none of them. -/
theorem station_nodup (odd b bp : Bool) : (polyline (stationCorners odd b bp)).Nodup := by
  cases odd <;> cases b <;> cases bp <;>
    exact nodup_polyline (by decide +kernel) (by decide +kernel)

theorem geomB_eq (p : Position 3) : Data.geomB p = geomPt (tripleKey p) := by
  rw [← geomF_eq]
  have h1 : tripleKey (pos (-1) 1 0) = (-1, 1, 0) := rfl
  have h2 : tripleKey (pos 31 1 0) = (31, 1, 0) := rfl
  unfold geomF geomPt
  rw [h1, h2]
  all_goals rfl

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

/-- A slot entered as `Mode.choice` is the fork slot. -/
theorem slot_mode_choice (odd b bp : Bool) (i : ℕ) (hi : i < ((stock odd).slots b bp).length)
    (hm : (((stock odd).slots b bp)[i]).2.2 = Mode.choice) : i = forkIdx b := by
  have h := congrArg (fun l => l[i]?) (station_rule odd b bp).2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi] at h
  by_contra hne
  rw [modeRule, List.getElem?_set_ne (Ne.symm hne), List.getElem?_replicate] at h
  split at h <;> simp_all

/-- No shape repeats a cell, and the exit cell is not on it (`Data.WF.nodup`). -/
theorem data_nodup (odd : Bool) : ∀ b bp final : Bool,
    ((((stock odd).slots b bp).map Prod.fst) ++ [Data.exitPos final]).Nodup := by
  intro b bp final
  apply List.Nodup.of_map tripleKey
  rw [List.map_append, List.map_cons, List.map_nil, (station_rule odd b bp).1]
  exact Tile.Geometry.Segments.nodup_append_single (station_nodup odd b bp)
    (exit_not_mem odd b bp final)

/-- Every cell of a shape passes the extent test (`Data.WF.geometry`). -/
theorem data_geometry (odd : Bool) : ∀ b bp : Bool,
    ((stock odd).slots b bp).all (fun x => Data.geomB x.1) = true := by
  intro b bp
  apply List.all_eq_true.mpr
  intro x hx
  simp only [geomB_eq]
  apply station_geom odd b bp
  rw [← (station_rule odd b bp).1]
  exact List.mem_map_of_mem (List.mem_map_of_mem hx)

/-- The fork slot is in its shape and carries the choice kind. -/
theorem fork_mem (odd b bp : Bool) :
    ∃ i, ∃ hi : i < ((stock odd).slots b bp).length, i = forkIdx b ∧
      (((stock odd).slots b bp)[i]).2.1 = (stock odd).choiceKind b bp := by
  have h := fork_kind odd b bp
  rcases hx : ((stock odd).slots b bp)[forkIdx b]? with _ | x
  · rw [hx] at h
    simp at h
  · rw [hx] at h
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hx
    refine ⟨forkIdx b, hi, rfl, ?_⟩
    rw [hget]
    simpa using h

/-- A slot entered as `Mode.choice` carries the choice kind (`Data.WF.choice`). -/
theorem data_choice (odd : Bool) : ∀ b bp : Bool, ((stock odd).slots b bp).all (fun x =>
    !(decide (x.2.2 = Mode.choice)) || decide (x.2.1 = (stock odd).choiceKind b bp)) = true := by
  intro b bp
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  by_cases hm : (((stock odd).slots b bp)[i]).2.2 = Mode.choice
  · have hi' := slot_mode_choice odd b bp i hi hm
    obtain ⟨j, hj, hjf, hk⟩ := fork_mem odd b bp
    subst hi' hjf
    simp [hk]
  · simp [hm]

/-- Some slot carries the choice kind (`Data.WF.choiceMem`). -/
theorem data_choiceMem (odd : Bool) : ∀ b bp : Bool,
    ((stock odd).slots b bp).any (fun x => decide (x.2.1 = (stock odd).choiceKind b bp)) =
      true := by
  intro b bp
  obtain ⟨i, hi, -, hk⟩ := fork_mem odd b bp
  apply List.any_eq_true.mpr
  exact ⟨_, List.getElem_mem hi, by simp [hk]⟩

end Tile.Construction.Select.Select.BFStation



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by decide +kernel

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by decide +kernel

theorem data_optsFun : data.optTable.all (fun l => decide ((l.map Prod.fst).Nodup)) = true := by
  decide +kernel

theorem data_complete : data.completeB = true := by decide +kernel

theorem data_route_ff0 : data.routeB false false false (occList false false)
    (data.slots false false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_ff1 : data.routeB false false true (occList false true)
    (data.slots false false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_ft0 : data.routeB false true false (occList false false)
    (data.slots false true) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_ft1 : data.routeB false true true (occList false true) (data.slots false true) =
    true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_tf0 : data.routeB true false false (occList true false) (data.slots true false) =
    true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_tf1 : data.routeB true false true (occList true true) (data.slots true false) =
    true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_tt0 : data.routeB true true false (occList true false) (data.slots true true) =
    true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_tt1 : data.routeB true true true (occList true true) (data.slots true true) =
    true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_routes : ∀ b bp final : Bool,
    data.routeB b bp final (occList b final) (data.slots b bp) = true := by
  intro b bp final
  cases b <;> cases bp <;> cases final
  exacts [data_route_ff0, data_route_ff1, data_route_ft0, data_route_ft1,
    data_route_tf0, data_route_tf1, data_route_tt0, data_route_tt1]

/-- No shape repeats a cell and no exit cell lies on a shape: the shapes are corner polylines
(`BFStation.station_rule`, `BFStation.data_nodup`). -/
theorem data_nodup : ∀ b bp final : Bool,
    (((data.slots b bp).map Prod.fst) ++ [exitPos final]).Nodup :=
  BFStation.data_nodup false

theorem data_head : ∀ b bp : Bool,
    (data.slots b bp).head? = some (pos (-1) 1 1, data.luKind, Mode.plain) := by decide +kernel

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

/-- Only the fork slot is entered as `Mode.choice`, and it carries the choice kind
(`BFStation.data_choice`). -/
theorem data_choice : ∀ b bp : Bool, (data.slots b bp).all (fun x =>
    !(decide (x.2.2 = Mode.choice)) || decide (x.2.1 = data.choiceKind b bp)) = true :=
  BFStation.data_choice false

theorem data_choiceMem : ∀ b bp : Bool,
    (data.slots b bp).any (fun x => decide (x.2.1 = data.choiceKind b bp)) = true :=
  BFStation.data_choiceMem false

theorem data_luClosed : closedB data.luKind [Sel.s] = true := by decide +kernel

/-- Every cell of a shape passes the extent test: so does every segment box of its corners
(`BFStation.data_geometry`). -/
theorem data_geometry : ∀ b bp : Bool, (data.slots b bp).all (fun x => geomB x.1) = true :=
  BFStation.data_geometry false

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

/-- Any row invariant transfers through the three source-side rewires. -/
theorem data_optAll (p : List (Bool × Nat) → Bool)
    (base : BF.data.optTable.all p = true)
    (bit0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (bit1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    data.optTable.all p = true :=
  BFSide.optTable_all p BF.optTable 1 base bit0 bit1

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 1).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by
  apply data_optAll
  · exact BF.data_opts
  · change (BFSide.bit0Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide
  · change (BFSide.bit1Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide

theorem data_optsFun : data.optTable.all (fun l => decide ((l.map Prod.fst).Nodup)) = true := by
  apply data_optAll
  · exact BF.data_optsFun
  · decide
  · decide

/-- **The class sites of the BF1e stock are complete** (the `BF` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF.data_complete

/-- **The BF1e routes** (the `BF` stock): along each of the four shapes, for
both exits, every step is a unique-receiver step or the choice step. -/
theorem data_routes : ∀ b bp final : Bool,
    data.routeB b bp final (occList b final) (data.slots b bp) = true := by
  rw [data_eq, Data.withTable_routeB, Data.withTable_slots]
  exact BF.data_routes

theorem data_nodup : ∀ b bp final : Bool,
    (((data.slots b bp).map Prod.fst) ++ [exitPos final]).Nodup := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_nodup

theorem data_head : ∀ b bp : Bool,
    (data.slots b bp).head? = some (pos (-1) 1 1, data.luKind, Mode.plain) := by
  rw [data_eq, Data.withTable_slots, Data.withTable_luKind]
  exact BF.data_head

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

theorem data_choice : ∀ b bp : Bool, (data.slots b bp).all (fun x =>
    !(decide (x.2.2 = Mode.choice)) || decide (x.2.1 = data.choiceKind b bp)) = true := by
  rw [data_eq, Data.withTable_slots, Data.withTable_choiceKind]
  exact BF.data_choice

theorem data_choiceMem : ∀ b bp : Bool,
    (data.slots b bp).any (fun x => decide (x.2.1 = data.choiceKind b bp)) = true := by
  rw [data_eq, Data.withTable_slots, Data.withTable_choiceKind]
  exact BF.data_choiceMem

theorem data_luClosed : closedB data.luKind [Sel.s] = true := by
  rw [data_eq, Data.withTable_luKind]
  exact BF.data_luClosed

theorem data_geometry : ∀ b bp : Bool, (data.slots b bp).all (fun x => geomB x.1) = true := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_geometry

/-- **The generated BF1e data is well formed.** -/
theorem data_wf_proof : data.WF where
  optLen := data_optLen
  opts := data_opts
  optsFun := data_optsFun
  complete := data_complete
  routes := data_routes
  nodup := data_nodup
  head := data_head
  last := data_last
  choice := data_choice
  choiceMem := data_choiceMem
  luClosed := data_luClosed
  geometry := data_geometry

end Tile.Construction.Select.Select.BF1e



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF1e in
open Tile.Geometry in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.Data in
theorem solution :
    data.WF :=
  @Tile.Construction.Select.Select.BF1e.data_wf_proof
end
