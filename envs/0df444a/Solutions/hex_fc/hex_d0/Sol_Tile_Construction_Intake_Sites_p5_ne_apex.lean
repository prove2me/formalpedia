-- Prove2me | solution 1 for Tile.Construction.Intake.Sites.p5_ne_apex
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:03:17.817782+00:00
-- url     : https://prove2.me/submissions/ce3a51eb-9db4-4557-8b91-22c35b994eb6

import Definitions.hex_36.hex_41.Def_Tile_Construction_Intake_Sites
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Definitions.hex_8e.hex_52.Def_Tile_Construction_Intake_ProbeTailApexWriteSeparation
import Definitions.hex_28.hex_b7.Def_Tile_Construction_Probe_RowHistorySeparation
import Definitions.hex_9c.hex_1f.Def_Tile_Construction_Prefix_ReaderProbeLedgerSeparation
import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Definitions.hex_ce.hex_26.Def_Tile_Construction_Native_ProbeTailLawU
import Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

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

end Tile.Geometry.Segments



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

end Tile.Construction.Probe.Word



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

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Source interpolation stays in the endpoint box. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q :=
  Tile.Geometry.Segments.axisSegment_inBox a b q hq

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Prefix.GeometrySegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

/-- Every geometry index other than the eight station shapes is empty. -/
theorem pgeom_mem_shape {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    ∃ p b w, q ∈ pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) := by
  match g, hq with
  | 0, hq => exact ⟨false, false, false, hq⟩
  | 1, hq => exact ⟨false, true, true, hq⟩
  | 2, hq => exact ⟨false, false, true, hq⟩
  | 3, hq => exact ⟨false, true, false, hq⟩
  | 4, hq => exact ⟨true, false, false, hq⟩
  | 5, hq => exact ⟨true, true, true, hq⟩
  | 6, hq => exact ⟨true, false, true, hq⟩
  | 7, hq => exact ⟨true, true, false, hq⟩
  | _ + 8, hq => simp [pgeom] at hq

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

theorem ResetBox.of_axisSegment {x0 x1 y0 y1 z0 z1 : Int} {a b q : Pt}
    (ha : ResetBox x0 x1 y0 y1 z0 z1 a) (hb : ResetBox x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : ResetBox x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

theorem polyline_take_one (ps : List Pt) : (polyline ps).take 1 = ps.take 1 := by
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

/-- A polyline stays in any box holding its waypoints. -/
theorem resetPolyline_box {x0 x1 y0 y1 z0 z1 : Int} {ps : List Pt}
    (h : ∀ c ∈ ps, ResetBox x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline ps, ResetBox x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  have hq' : q ∈ (polyline ps).take 1 ++ (polyline ps).drop 1 := by
    rw [List.take_append_drop]; exact hq
  rw [polyline_take_one, polyline_drop_one_eq_pairSegments] at hq'
  rcases List.mem_append.mp hq' with hq | hq
  · exact h q (List.mem_of_mem_take hq)
  · obtain ⟨⟨a, b⟩, hab, hq⟩ := List.mem_flatMap.mp hq
    have hp := List.of_mem_zip hab
    exact ResetBox.of_axisSegment (h a hp.1) (h b (List.mem_of_mem_tail hp.2)) hq

/-- A translated box. -/
theorem ResetBox.resetShift {x0 x1 y0 y1 z0 z1 : Int} {q : Pt} (d : Int)
    (h : ResetBox x0 x1 y0 y1 z0 z1 q) : ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1
        (resetShift d q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, h3, h4, h5, h6⟩
  · show x0 + d ≤ q.1 + d
    omega
  · show q.1 + d ≤ x1 + d
    omega

/-- Entries whose coordinates are a translated source path lie in the translated box. -/
theorem entry_box_of_points {L : List (Int × Int × Int × Nat)} {P : List Pt}
    {d x0 x1 y0 y1 z0 z1 : Int} (hL : L.map resetEntryPt = P.map (resetShift d))
    (hP : ∀ q ∈ P, ResetBox x0 x1 y0 y1 z0 z1 q) {e : Int × Int × Int × Nat} (he : e ∈ L) :
    ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1 (resetEntryPt e) := by
  have hk : resetEntryPt e ∈ L.map resetEntryPt := List.mem_map_of_mem he
  rw [hL] at hk
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
  rw [← hqe]
  exact (hP q hq).resetShift d

theorem resetTail_points (p : Parity) :
    (resetTail p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .tail).map (resetShift 31) ++ [(31, 8, 5)] := by
  cases p <;> rfl

theorem resetLowerFirst_points (p : Parity) :
    (resetLowerFirst p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) := by
  cases p <;> rfl

theorem resetLowerMid_points (p : Parity) :
    (resetLowerMid p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) := by
  cases p <;> rfl

theorem resetWest_points (p : Parity) :
    (resetWest p).map resetEntryPt = (Tile.Construction.Prefix.Stitch.points .west).map
        (resetShift 31) := by
  cases p <;> rfl

theorem resetMfork_points (p : Parity) : (resetMfork p).map resetEntryPt = [(-1, 8, 5)] := by
  cases p <;> rfl

theorem resetHead_points (p : Parity) :
    (resetHead p).map resetEntryPt =
      (Tile.Construction.Prefix.ProbeResetLN.points .head).map (resetShift (-1)) := by
  cases p <;> rfl

theorem tail_points_box : ∀ q ∈ Tile.Construction.Prefix.Stitch.points .tail,
    ResetBox 0 1 2 8 0 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points, Tile.Construction.Prefix.Stitch.tailCorners]
      at hq
  exact resetPolyline_box (by decide) q (List.mem_of_mem_dropLast hq)

theorem lowerFirst_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerFirst, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem lowerMiddle_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerMiddle, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerMiddleCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem west_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .west, ResetBox (-31) (-2) 8 8 5 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points] at hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem head_points_box :
    ∀ q ∈ Tile.Construction.Prefix.ProbeResetLN.points .head, ResetBox (-2) 2 8 25 (-1) 11 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.ProbeResetLN.points,
      Tile.Construction.Prefix.Stitch.headCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem resetTail_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetTail p) :
    31 ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 0 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  have hk : resetEntryPt e ∈ (resetTail p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetTail_points, List.mem_append] at hk
  rcases hk with hk | hk
  · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
    have hb := (tail_points_box q hq).resetShift 31
    rw [hqe] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · have hfork : resetEntryPt e = (31, 8, 5) := List.mem_singleton.mp hk
    have h1 : e.1 = 31 := congrArg Prod.fst hfork
    have h2 : e.2.1 = 8 := congrArg (fun r : Pt => r.2.1) hfork
    have h3 : e.2.2.1 = 5 := congrArg (fun r : Pt => r.2.2) hfork
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem resetLower_cells {p : Parity} {s : Bool} {e : Int × Int × Int × Nat}
    (he : e ∈ (if s then resetLowerFirst p else resetLowerMid p)) :
    30 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  cases s
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerMid_points p) lowerMiddle_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerFirst_points p) lowerFirst_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩

theorem resetWest_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetWest p) :
    0 ≤ e.1 ∧ e.1 ≤ 29 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 5 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetWest_points p) west_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

theorem resetMfork_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetMfork p) :
    e.1 = -1 ∧ e.2.1 = 8 ∧ e.2.2.1 = 5 := by
  have hk : resetEntryPt e ∈ (resetMfork p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetMfork_points] at hk
  have hfork : resetEntryPt e = (-1, 8, 5) := List.mem_singleton.mp hk
  exact ⟨congrArg Prod.fst hfork, congrArg (fun r : Pt => r.2.1) hfork,
    congrArg (fun r : Pt => r.2.2) hfork⟩

theorem resetHead_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetHead p) :
    -3 ≤ e.1 ∧ e.1 ≤ 1 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetHead_points p) head_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline InReg region_of_covers ClipApart)

/-- **The cells of every template are the polyline through its turning points.** -/
theorem cellsK_poly (k : CKind) : cellsK k = polyline (chainTurns k) := by
  cases k <;> decide +kernel

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Probe.GuideProducer
section

set_option autoImplicit false

namespace Tile.Construction.Probe.GuideProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end Hits

theorem pgeoOf_lt (p : Parity) (s : PState) (b : Bool) : pgeoOf p s b < 8 := by
  cases p <;> cases s <;> cases b <;> decide

end Tile.Construction.Probe.GuideProducer



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem pm_fst (x : CKind × ℤ) : (pm x).map Prod.fst = (cellsK x.1).map (cp x.2) := by
  simp only [pm, mv, atL, cellsK, List.map_map]
  rfl

theorem mem_route {p : Position 3} : ∀ {pl : List (CKind × ℤ)},
    p ∈ (route pl).map Prod.fst → ∃ x ∈ pl, p ∈ (pm x).map Prod.fst
  | [], h => by simp [route] at h
  | x :: r, h => by
      rw [show route (x :: r) = pm x ++ route r from rfl, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, hp⟩ := mem_route h
        exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.TemplateBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry Entry.cell cellsK cellsK_poly chainTurns)

open Tile.Geometry.Segments (Pt InBox InReg axisSegment axisSegment_inBox polyFrom polyline)

/-- A property closed under betweenness holds on every cell after the first corner. -/
theorem polyFrom_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ (a : Pt) (cs : List Pt), P a → (∀ c ∈ cs, P c) → ∀ q ∈ polyFrom a cs, P q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc : P c := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hP a c q ha hc (axisSegment_inBox a c q hq)
    · exact polyFrom_closed P hP c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A property closed under betweenness holds on a polyline once it holds on its corners.** -/
theorem polyline_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ xs : List Pt, (∀ c ∈ xs, P c) → ∀ q ∈ polyline xs, P q
  | [], _, q, hq => by simp [polyline] at hq
  | a :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with hq | hq
    · rw [hq]
      exact h a List.mem_cons_self
    · exact polyFrom_closed P hP a rest (h a List.mem_cons_self)
        (fun c hc => h c (List.mem_cons_of_mem _ hc)) q hq

theorem inChainBox_between (k : CKind) (a b q : Pt) (ha : InChainBox k a)
    (hb : InChainBox k b) (hq : InBox a b q) : InChainBox k q := by
  unfold InChainBox at ha hb ⊢
  unfold InBox at hq
  omega

/-- Every turning point of a chain template lies in its box. -/
theorem chainTurns_box (k : CKind) : ∀ c ∈ chainTurns k, InChainBox k c := by
  cases k <;> simp [chainTurns, InChainBox, chainLo, chainHi]

/-- **Every cell of a chain template lies in its box.** -/
theorem chainTmpl_box (k : CKind) : ∀ e ∈ chainTmpl k, InChainBox k (Entry.cell e) := by
  intro e he
  have hc : Entry.cell e ∈ polyline (chainTurns k) := by
    rw [← cellsK_poly]
    exact List.mem_map_of_mem he
  exact polyline_closed (InChainBox k) (inChainBox_between k) _ (chainTurns_box k) _ hc

end Tile.Construction.Chain.TemplateBoxes



end

-- source: Tile.Construction.Probe.Reset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cp_zero (u : Cell) : cp 0 u = cellPos u := by
  obtain ⟨x, y, z⟩ := u
  simp [cp, addCell, col]

theorem cp_congr {a b : ℤ} (h : a = b) (u : Cell) : cp a u = cp b u := by rw [h]

theorem translate_col_cp (a c : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cp c u) = cp (a + c) u := by
  unfold cp
  rw [← cellPos_addCell]
  congr 1
  simp only [addCell, col, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem translate_col_cellPos (a : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cellPos u) = cp a u := by
  rw [← cp_zero u, translate_col_cp, add_zero]

theorem mem_cells_map {L : List Entry} {e : Entry} (he : e ∈ L) : e.cell ∈ L.map Entry.cell :=
  List.mem_map.mpr ⟨e, he, rfl⟩

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

/-- The cell `u` of the template of station `k` of the placed column driver. -/
theorem station_pos (p : Parity) (n k : ℕ) (u : Cell) :
    Position.translate ((resetDriver p n).origin k)
      (Position.translate (cellPos (col (-(n : ℤ)))) (cellPos u)) = cp ((k : ℤ) - n) u := by
  rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin,
      translate_col_cellPos,
    translate_col_cp]
  exact cp_congr (by ring) u

set_option backward.isDefEq.respectTransparency false in
theorem return_state_false (p : Parity) (n : ℕ) (u : List Bool) :
    ∀ t ∈ (resetDriver p n).stations false u, t.1 = false := by
  induction u with
  | nil => simp
  | cons b' u ih =>
      intro t ht
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact ih t ht

set_option backward.isDefEq.respectTransparency false in
/-- The stations of the column pass: the first (`true`) with `n` columns after
it, every later one (`false`) further west. -/
theorem reset_stations (p : Parity) (n : ℕ) :
    ∀ t ∈ (resetDriver p n).stations true (resetWord n),
      (t.1 = true ∧ t.2.2.length = n) ∨ (t.1 = false ∧ t.2.2.length < n) := by
  intro t ht
  rw [resetWord, List.replicate_succ, Tile.Construction.Passes.Driver.Driver.stations_cons,
      List.mem_cons] at ht
  rcases ht with rfl | ht
  · left
    exact ⟨rfl, by simp⟩
  · right
    refine ⟨return_state_false p n _ t ht, ?_⟩
    have := (resetDriver p n).stations_length_lt _ _ t ht
    simpa using this

/-- Every placement of the column pass is a column entry at its column. -/
theorem col_placement (S : System 3 Label) (p : Parity) (n : ℕ)
    (pl : S.Placement) (hpl : pl ∈ (resetDriver p n).passSchedule S true (resetWord n)) :
    ∃ k : ℕ, ∃ e, ((k = n ∧ e ∈ colT p true) ∨ (k < n ∧ e ∈ colT p false)) ∧
      pl.position = cp ((k : ℤ) - n) e.cell := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((resetDriver p n).mem_passSchedule S true _ pl).mp hpl
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq0
  refine ⟨t.2.2.length, e, ?_, ?_⟩
  · have he' : e ∈ colT p t.1 := he
    rcases reset_stations p n t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at he'; exact Or.inl ⟨h2, he'⟩
    · rw [h1] at he'; exact Or.inr ⟨h2, he'⟩
  · exact station_pos p n _ _

theorem tail_placement (S : System 3 Label) (p : Parity) (pl : S.Placement)
    (hpl : pl ∈ (tailMoves p).map (Move.toPlacement S)) :
    ∃ e ∈ resetTail p, pl.position = cp 0 (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact ⟨e, he, (cp_zero _).symm⟩

theorem head_placement (S : System 3 Label) (p : Parity) (n : ℕ) (pl : S.Placement)
    (hpl : pl ∈ (headMoves p n).map (Move.toPlacement S)) :
    ∃ e ∈ resetHead p, pl.position = cp (-(n : ℤ)) (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  exact ⟨e, he, rfl⟩

theorem probe_origin_cp (p : Parity) (m : ℕ) (u : Cell) :
    Position.translate ((probeDriver p).origin m) (cellPos u) = cp (-(m : ℤ)) u := by
  have h : (probeDriver p).origin m = cellPos (col (-(m : ℤ))) := by
    funext i
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases i <;> simp [probeDriver, cellPos, col, pos] <;> ring
  rw [h, translate_col_cellPos]

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.RowReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Probe.GuideProducer (guideCell pgeoOf_lt)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes sepAllB shift shiftBox segBox)

open Tile.Construction.Prefix.PathGeometry (polyline_drop_one_eq_pairSegments)

open Tile.Construction.Probe.ResetBoxes

theorem cellPos_posCell (q : Position 3) : cellPos (posCell q) = q := by
  funext i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every placement of a PROBE6 row is a cell of one of the eight geometries
at the column `-j` of its station `j < length`. -/
theorem probe_placement (S : System 3 Label) (p : Parity) (s0 : PState) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ (probeDriver p).passSchedule S s0 w) :
    ∃ j : ℕ, j < w.length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g, pl.position = cp (-(j : ℤ)) c := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((probeDriver p).mem_passSchedule S s0 w pl).mp hpl
  refine ⟨t.2.2.length, (probeDriver p).stations_length_lt _ _ t ht,
    ⟨pgeoOf p t.1 t.2.1, pgeoOf_lt p t.1 t.2.1⟩, posCell q.1, ?_, ?_⟩
  · have hlen := plen_ok p t.1 t.2.1
    have hgeom : (localMoves p t.1 t.2.1).map Prod.fst = pgeom (pgeoOf p t.1 t.2.1) := by
      rw [localMoves_fst]
      unfold ptemplate
      rw [List.map_fst_zip (le_of_eq hlen)]
    have hmem : q.1 ∈ pgeom (pgeoOf p t.1 t.2.1) := by
      rw [← hgeom]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · show Position.translate ((probeDriver p).origin t.2.2.length) q.1 = _
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp p _ _

end Tile.Construction.Probe.RowReset



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The parity changes exactly once between adjacent generations. -/
@[simp] theorem rowParity_succ (k : ℕ) : rowParity (k + 1) = (rowParity k).flip := rfl

/-- Each value digit occupies six stations in the encoded probe word. -/
theorem bitSymbols_length (ds : List Bool) :
    (ds.flatMap Tile.Construction.Prefix.ReaderWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Tile.Construction.Prefix.ReaderWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Tile.Construction.Prefix.ReaderWord.sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

/-- All generations contain the same number of probe stations. -/
theorem probeWord_row_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 6 * ds.length + 19 := by
  rw [probeWord_eq_cons_tail, List.length_cons, probeTail_length]

/-- The machine's initial word/chain coupling propagates to every generation
because decrement preserves the number of value digits. -/
theorem row_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeWord (rowWord ds k)).length = m + 2 := by
  rw [probeWord_row_length] at hlen ⊢
  exact hlen

/-- Under the machine coupling, the tail has exactly `m + 1` stations. -/
theorem tail_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeTail ds k).length = m + 1 := by
  have h := row_length_of_coupling m ds hlen k
  rw [probeWord_eq_cons_tail, List.length_cons] at h
  omega

/-- On the coupled machine domain, every row's rightmost station is at
column `n + 1`, the same column as the last Q6SER station. -/
theorem rowOffset_of_coupling (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    rowOffset n m ds k = pos (32 * ((n : ℤ) + 1)) (17 * ((k : ℤ) + 1)) (-14) := by
  rw [rowOffset, tail_length_of_coupling m ds hlen k]
  funext i
  fin_cases i <;> simp [pos] <;> ring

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

-- source: Tile.Construction.Probe.LedgerChainSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Probe.LedgerChainSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain Tile.Construction.Chain.ProbeCut

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.RowReset Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.ResetBoxes (tailBoxes colBoxes headBoxes)

open Tile.Construction.Probe.RowLedger Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox)

/-- Every chain cell is below the next probe generation: each template lies in its corner box
(`Tile.Construction.Chain.TemplateBoxes.chainTmpl_box`), whose top is at height at most 25. -/
theorem chain_y_checked (k : CKind) :
    (cellsK k).all (fun c => decide (c.2.1 ≤ 25)) = true := by
  rw [List.all_eq_true]
  intro c hc
  unfold cellsK at hc
  obtain ⟨e, he, hce⟩ := List.mem_map.mp hc
  subst hce
  have hb := (Tile.Construction.Chain.TemplateBoxes.chainTmpl_box k e he).2.2.2.1
  have htop : (Tile.Construction.Chain.TemplateBoxes.chainHi k).2.1 ≤ 25 := by
    cases k <;> simp [Tile.Construction.Chain.TemplateBoxes.chainHi]
  exact decide_eq_true (le_trans hb htop)

end Tile.Construction.Probe.LedgerChainSeparation



end

-- source: Tile.Construction.Probe.RowHistorySeparation
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowHistorySeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Probe

open Tile.Construction.Probe.Reset Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowTransport Tile.Construction.Probe.RowReset

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation

open Tile.Construction.Probe.GuideProducer (pgeoOf_lt)

/-- An absolute probe placement is one of eight geometry classes at a
station column between the first station and the final station. -/
theorem probe_schedule_cell (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver n m ds i).passSchedule S pInitial (true :: probeTail ds i)) :
    ∃ j : ℕ, j ≤ (probeTail ds i).length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g,
      pl.position = Position.translate (rowOffset n m ds i) (cp (-(j : ℤ)) c) := by
  change pl ∈ ((probeDriver (rowParity i)).offset (rowOffset n m ds i)).passSchedule
    S pInitial (true :: probeTail ds i) at hpl
  set_option backward.isDefEq.respectTransparency false in
    rw [offset_passSchedule] at hpl
  obtain ⟨pl₀, hpl₀, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨j, hj, g, c, hc, heq⟩ :=
    probe_placement S (rowParity i) pInitial (true :: probeTail ds i) pl₀ hpl₀
  refine ⟨j, by simpa only [List.length_cons, Nat.lt_succ_iff] using hj, g, c, hc, ?_⟩
  simpa only [shiftPlacement, heq]

/-- Every reset placement belongs to one of its four write classes, with
the column restrictions derived from `resetSchedule`, not assumed. -/
theorem reset_schedule_cell (S : System 3 Label) (p : Parity) (r : ℕ)
    (pl : S.Placement) (hpl : pl ∈ resetSchedule S p r) :
    ∃ k : Fin 4, ∃ a : ℤ, ∃ c ∈ resetClassCells p k,
      resetColumn r k a ∧ pl.position = cp a c := by
  rcases List.mem_append.mp hpl with hpl | hpl
  · rcases List.mem_append.mp hpl with hpl | hpl
    · obtain ⟨e, he, hpos⟩ := tail_placement S p pl hpl
      exact ⟨0, 0, Entry.cell e, mem_cells_map he, by simp [resetColumn], hpos⟩
    · obtain ⟨j, e, he, hpos⟩ := col_placement S p r pl hpl
      rcases he with ⟨hj, he⟩ | ⟨hj, he⟩
      · refine ⟨1, (j : ℤ) - r, Entry.cell e, mem_cells_map he, ?_, hpos⟩
        subst j
        simp [resetColumn]
      · refine ⟨2, (j : ℤ) - r, Entry.cell e, mem_cells_map he, ?_, hpos⟩
        norm_num [resetColumn] <;> omega
  · obtain ⟨e, he, hpos⟩ := head_placement S p r pl hpl
    exact ⟨3, -(r : ℤ), Entry.cell e, mem_cells_map he, by simp [resetColumn], hpos⟩

end Tile.Construction.Probe.RowHistorySeparation



end

-- source: Tile.Construction.Probe.TailScheduleBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

/-- The column piece (lower path, west chain, middle fork) lies in the box of its source
paths (`Tile.Construction.Prefix.ResetSegments`). -/
theorem colT_cells {p : Parity} {s : Bool} {e : Entry} (he : e ∈ colT p s) :
    -1 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  simp only [colT, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetLower_cells he
    exact ⟨by omega, h2, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetWest_cells he
    exact ⟨by omega, by omega, h3, by omega, by omega, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := resetMfork_cells he
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end Tile.Construction.Probe.ScheduleIdx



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

-- source: Tile.Construction.Native.IntakeSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Native.IntakeSeparation

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

open Tile.Construction.Native.ProbeTailLawU (refP5)

open Tile.Construction.Prefix.ReaderRetFrame (qFrame retBase)

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Probe.RowsRegionalComplete (completeSchedule)

noncomputable section

/-- Tile.Construction.Return.RetNativeJ.lean:497-498: claimPos has source height zero. -/
theorem apexLocal_z (C M m : ℕ) (k : Fin 55) : apexLocal C M m k 2 = -14 := by
  have hclaim : Tile.Construction.Return.RetNativeJ.claimPos (M + 1) m 2 = 0 := rfl
  have hoff : apexOff k 2 = 0 := by
    unfold apexOff
    split_ifs <;> rfl
  change (-14 : ℤ) + (apexOff k 2 + Tile.Construction.Return.RetNativeJ.claimPos (M + 1) m 2) = -14
  rw [hclaim, hoff]
  norm_num

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Native.IntakeSeparation



end

-- source: Tile.Construction.Intake.TailRuns
section

open Tile.Construction.Return.RetNativeJ (rotD rotP claimPos)

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Intake.TailRuns

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

section Coupling

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Model.Params (paddedBitsLE)

/-- The value of padded little-endian digits. -/
theorem val_paddedBitsLE : ∀ (w v : ℕ), val (paddedBitsLE w v) = v % 2 ^ w
  | 0, v => by simp [paddedBitsLE, val, Nat.mod_one]
  | w + 1, v => by
      simp only [paddedBitsLE, val]
      rw [val_paddedBitsLE w (v / 2), pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

/-- **The height fits its width** (the width fixed point). -/
theorem heightR5_lt (n : ℕ) : Tile.Construction.Model.Scale.heightR5 n < 2 ^
    (Tile.Construction.Model.Scale.widths n).2 := by
  have hf := congrArg Prod.snd (Tile.Construction.Model.Scale.widths_fixed n)
  simp only [Tile.Construction.Model.Scale.widthStep] at hf
  have hs := Nat.lt_size_self (Tile.Construction.Model.Scale.heightR5 n)
  have hle : Nat.size (Tile.Construction.Model.Scale.heightR5 n) ≤
      (Tile.Construction.Model.Scale.widths n).2 := by
    rw [← hf]; exact le_max_right _ _
  exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hle)

/-- **The delivered probe digits encode the block height.** -/
theorem val_seedProbe (n : ℕ) :
    val (Tile.Construction.Seed.MacroSeedWord.seedProbe n) =
        Tile.Construction.Model.Scale.heightR5 n := by
  rw [Tile.Construction.Seed.MacroSeedWord.seedProbe, val_paddedBitsLE]
  exact Nat.mod_eq_of_lt (heightR5_lt n)

end Coupling

section Bridge

open Tile.Construction.Race.Race55Source (aIn aOut nativeTile)

open Tile.Construction.Intake.TailConcrete (apexOff apexTile)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

open Tile.Construction.Passes.Choice (Entry)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Bridge

end Tile.Construction.Intake.TailRuns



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

/-- Closed symbolic bound on the apex route's y offset. No finite scan. -/
theorem apexOff_y_lower (k : Fin 55) : (-37 : ℤ) ≤ apexOff k 1 := by
  unfold apexOff
  split_ifs with hk
  · simp
  · simp
    omega

/-- Native apex cells lie above the whole Q6 write box, in the source lane frame. -/
theorem apexLocal_y_lower (C M m : ℕ) (k : Fin 55) :
    17 * (m : ℤ) + 19 ≤ apexLocal C M m k 1 := by
  have h := apexOff_y_lower k
  change 17 * (m : ℤ) + 19 ≤
    17 + (apexOff k 1 + (17 * (m : ℤ) + 39))
  omega

/-- Existing scale arithmetic supplies this bound uniformly, including n=0. -/
theorem native_height_lower (n : ℕ) : 16 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have h := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  change Tile.Construction.Model.Scale.passRows n + 16 ≤
      Tile.Construction.Model.Scale.heightR5 n at h
  omega

end Tile.Construction.Native.ApexGeometryReduction



end

-- source: Tile.Construction.Intake.ProbeTailApexWriteSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProbeTailApexWriteSeparation

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Passes.Driver Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.RowReset (pgCells)

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells)

open Tile.Construction.Probe.RowHistorySeparation (resetColumn)

/-- A box holding two waypoints holds the source segment between them. -/
theorem InEastBox.of_axisSegment {r : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ} {a b q : ProbePoint}
    (ha : InEastBox r a) (hb : InEastBox r b)
    (hq : q ∈ Tile.Construction.Prefix.Guide.axisSegment a b) : InEastBox r q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := Tile.Construction.Prefix.PathGeometry.axisSegment_inBox a
      b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

/-- Each two consecutive source waypoints of a station geometry lie together in one of
`eastBoxes` (at most 31 waypoints per flag triple). -/
theorem probeSegments_east (p b w : Bool) :
    ∀ ab ∈ probeSegments p b w, ∃ r ∈ eastBoxes, InEastBox r ab.1 ∧ InEastBox r ab.2 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- **East of the fork column a station writes only on the row `y = 1` of the floor**: every
cell of a station geometry has `x ≤ 31`, and at `x = 31`, `z = 0` it has `y = 1`. -/
theorem pgeom_east {g : ℕ} {q : Position 3} (hq : q ∈ pgeom g) :
    q 0 ≤ 31 ∧ (31 ≤ q 0 → q 2 = 0 → q 1 = 1) := by
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  rw [pgeom_shape_segments] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨a, c⟩, hac, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨box, hbox, ha, hc⟩ := probeSegments_east p b w (a, c) hac
  have hrb : InEastBox box r := InEastBox.of_axisSegment ha hc hr
  change r.1 ≤ 31 ∧ (31 ≤ r.1 → r.2.2 = 0 → r.2.1 = 1)
  simp only [eastBoxes, List.mem_cons, List.not_mem_nil, or_false] at hbox
  rcases hbox with rfl | rfl | rfl <;> simp only [InEastBox] at hrb <;> omega

/-- Fixed local coordinates only: the rightmost z=0 probe write is the fork,
at y=1. It is deliberately not excluded from the chronology. -/
theorem probe_east_checked (g : Fin 8) :
    (pgCells g).all (fun c => decide
      (c.1 ≤ 31 ∧ (31 ≤ c.1 → c.2.2 = 0 → c.2.1 = 1))) = true :=
  List.all_eq_true.mpr fun c hc => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    exact decide_eq_true (pgeom_east hq)

/-- The lower path of the first column stays at `y ≤ 18` (its waypoints do). -/
theorem lowerFirst_points_y18 :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerFirst, ResetBox (-1) 1 8 18 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners] at hq
  exact resetPolyline_box (by decide) q hq

/-- The coordinates of an entry's cell. -/
theorem cell_coords (e : Entry) :
    (Entry.cell e).1 = e.1 ∧ (Entry.cell e).2.1 = e.2.1 ∧ (Entry.cell e).2.2 = e.2.2.1 :=
  ⟨rfl, rfl, rfl⟩

/-- The reset classes, by their source paths: every cell has `x ≤ 32`; the head has `x ≤ 1`;
the tail and the first column have `y ≤ 18` wherever `x ≥ 31`. -/
theorem reset_east_cells (p : Parity) : ∀ k : ℕ, k < 4 → ∀ c ∈ resetClassCells p k,
    c.1 ≤ 32 ∧ (k = 3 → c.1 ≤ 1) ∧ (k = 0 ∨ k = 1 → 31 ≤ c.1 → c.2.2 = 0 → c.2.1 ≤ 18)
  | 0, _, c, hc => by
    change c ∈ (resetTail p).map Entry.cell at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c1, c2, -⟩ := cell_coords e
    obtain ⟨-, h2, -, h4, -, -⟩ := resetTail_cells he
    exact ⟨by omega, fun h => by omega, fun _ _ _ => by omega⟩
  | 1, _, c, hc => by
    change c ∈ (colT p true).map Entry.cell at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c1, c2, -⟩ := cell_coords e
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · have he' : e ∈ resetLowerFirst p := he
        obtain ⟨-, h2, -, h4, -, -⟩ :=
          entry_box_of_points (resetLowerFirst_points p) lowerFirst_points_y18 he'
        dsimp only [resetEntryPt] at h2 h4
        exact ⟨by omega, fun h => by omega, fun _ _ _ => by omega⟩
      · obtain ⟨-, h2, -, -, -, -⟩ := resetWest_cells he
        exact ⟨by omega, fun h => by omega, fun _ _ _ => by omega⟩
    · obtain ⟨h1, -, -⟩ := resetMfork_cells he
      exact ⟨by omega, fun h => by omega, fun _ _ _ => by omega⟩
  | 2, _, c, hc => by
    change c ∈ (colT p false).map Entry.cell at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c1, -, -⟩ := cell_coords e
    obtain ⟨-, h2, -, -, -, -⟩ := Tile.Construction.Probe.ScheduleIdx.colT_cells he
    exact ⟨by omega, fun h => by omega, fun h => by omega⟩
  | 3, _, c, hc => by
    change c ∈ (resetHead p).map Entry.cell at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c1, -, -⟩ := cell_coords e
    obtain ⟨-, h2, -, -, -, -⟩ := resetHead_cells he
    exact ⟨by omega, fun _ => by omega, fun h => by omega⟩
  | _ + 4, hk, _, _ => absurd hk (by omega)

/-- Fixed reset geometry, keeping the first/middle column distinction.
The middle class is allowed its y=19 write; its strictly west column is used
later. The head has x<=1. Only the tail/first classes need the y<=18 bound. -/
theorem reset_east_checked (p : Parity) (k : Fin 4) :
    (resetClassCells p k).all (fun c => decide
      (c.1 ≤ 32 ∧ (k = 3 → c.1 ≤ 1) ∧
        (k = 0 ∨ k = 1 → 31 ≤ c.1 → c.2.2 = 0 → c.2.1 ≤ 18))) = true :=
  List.all_eq_true.mpr fun c hc => by
    obtain ⟨h1, h2, h3⟩ := reset_east_cells p k k.isLt c hc
    exact decide_eq_true ⟨h1, fun h => h2 (congrArg Fin.val h),
      fun h => h3 (h.imp (congrArg Fin.val) (congrArg Fin.val))⟩

theorem probe_east_y (j : ℕ) (g : Fin 8) (c : Cell) (hc : c ∈ pgCells g)
    (hx : 31 ≤ -32 * (j : ℤ) + c.1) (hz : c.2.2 = 0) :
    c.2.1 = 1 := by
  have hb := List.all_eq_true.mp (probe_east_checked g) c hc
  simp only [decide_eq_true_eq] at hb
  have hj : (0 : ℤ) ≤ j := by positivity
  exact hb.2 (by omega) hz

theorem reset_east_y (p : Parity) (r : ℕ) (k : Fin 4) (a : ℤ)
    (c : Cell) (hc : c ∈ resetClassCells p k) (ha : resetColumn r k a)
    (hx : 31 ≤ 32 * a + c.1) (hz : c.2.2 = 0) :
    c.2.1 ≤ 18 := by
  have hb := List.all_eq_true.mp (reset_east_checked p k) c hc
  simp only [decide_eq_true_eq] at hb
  have ha0 := ha.2.1
  by_cases h2 : k = 2
  · have hneg : a < 0 := ha.2.2.2.1 (congrArg Fin.val h2)
    omega
  · by_cases h3 : k = 3
    · have hx1 := hb.2.1 h3
      omega
    · have hk : k = 0 ∨ k = 1 := by
        have hlt := k.isLt
        have hn2 : k.val ≠ 2 := fun h => h2 (Fin.ext h)
        have hn3 : k.val ≠ 3 := fun h => h3 (Fin.ext h)
        have hn : k.val = 0 ∨ k.val = 1 := by omega
        exact hn.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
      exact hb.2.2 hk (by omega) hz

/-- The actual row coordinates at every generation on the existing coupled
word domain. No bound on the number of columns or target size is used. -/
theorem row_coords (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (a : ℤ) (c : Cell) :
    (Position.translate (rowOffset C M ds i) (cp a c)) 0 =
        32 * ((C : ℤ) + 1) + 32 * a + c.1 ∧
      (Position.translate (rowOffset C M ds i) (cp a c)) 1 =
        17 * ((i : ℤ) + 1) + c.2.1 ∧
      (Position.translate (rowOffset C M ds i) (cp a c)) 2 = -14 + c.2.2 := by
  rw [rowOffset_of_coupling C M ds hlen i]
  simp [Position.translate_apply, cp, cellPos, addCell, col, pos, add_assoc]

theorem probe_row_east_y (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i)))
    (hx : 32 * ((C : ℤ) + 1) + 31 ≤ pl.position 0)
    (hz : pl.position 2 = -14) :
    pl.position 1 = 17 * ((i : ℤ) + 1) + 1 := by
  rw [probeWord_eq_cons_tail] at hpl
  obtain ⟨j, _, g, c, hc, he⟩ :=
    Tile.Construction.Probe.RowHistorySeparation.probe_schedule_cell S C M ds i pl hpl
  have hcoords := row_coords C M ds hlen i (-(j : ℤ)) c
  rw [he, hcoords.1] at hx
  rw [he, hcoords.2.2] at hz
  have hcy := probe_east_y j g c hc (by omega) (by omega)
  rw [he, hcoords.2.1, hcy]

theorem reset_row_east_y (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length)
    (hx : 32 * ((C : ℤ) + 1) + 31 ≤ pl.position 0)
    (hz : pl.position 2 = -14) :
    pl.position 1 ≤ 17 * ((i : ℤ) + 1) + 18 := by
  obtain ⟨pl0, hp0, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨k, a, c, hc, ha, he⟩ :=
    Tile.Construction.Probe.RowHistorySeparation.reset_schedule_cell S (rowParity i)
      (probeTail ds i).length pl0 hp0
  change 32 * ((C : ℤ) + 1) + 31 ≤
    (Position.translate (rowOffset C M ds i) pl0.position) 0 at hx
  change (Position.translate (rowOffset C M ds i) pl0.position) 2 = -14 at hz
  change (Position.translate (rowOffset C M ds i) pl0.position) 1 ≤ _
  have hcoords := row_coords C M ds hlen i a c
  rw [he, hcoords.1] at hx
  rw [he, hcoords.2.2] at hz
  have hcy := reset_east_y (rowParity i) (probeTail ds i).length k a c hc ha
    (by omega) (by omega)
  rw [he, hcoords.2.1]
  omega

/-- Reuse the existing actual-chain geometry certificate. -/
theorem chain_y (S : System 3 Label) (C M : ℕ)
    (pl : S.Placement) (hpl : pl ∈ (walkMoves C M).map (Move.toPlacement S)) :
    pl.position 1 ≤ 25 := by
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hpl
  have hm : mv.1 ∈ (walkMoves C M).map Prod.fst := List.mem_map.mpr ⟨mv, hmv, rfl⟩
  obtain ⟨part, _, hp⟩ := mem_route hm
  rw [pm_fst] at hp
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hp
  have hb := List.all_eq_true.mp (Tile.Construction.Probe.LedgerChainSeparation.chain_y_checked
      part.1) c hc
  simp only [decide_eq_true_eq] at hb
  change mv.1 1 ≤ 25
  rw [← he]
  simpa only [cp, cellPos_one, addCell, col, zero_add] using hb

/-- Every earlier actual round obeys the terminal east-plane ceiling.
The strict i<h is what excludes the otherwise colliding terminal reset. -/
theorem round_east_y (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (i h : ℕ) (hih : i < h)
    (pl : S.Placement) (hpl : pl ∈ roundSchedule S C M ds i)
    (hx : 32 * ((C : ℤ) + 1) + 31 ≤ pl.position 0)
    (hz : pl.position 2 = -14) :
    pl.position 1 ≤ 17 * ((h : ℤ) + 1) + 1 := by
  rcases List.mem_append.mp hpl with hp | hr
  · have hh := probe_row_east_y S C M ds hlen i pl hp hx hz
    have hi : (i : ℤ) < h := by exact_mod_cast hih
    omega
  · have hh := reset_row_east_y S C M ds hlen i pl hr hx hz
    have hi : (i : ℤ) < h := by exact_mod_cast hih
    omega

theorem entry_east_y (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (h : ℕ) (hh : 1 ≤ h) :
    ∀ (i : ℕ), i ≤ h → ∀ pl ∈ entrySchedule S C M ds i,
      32 * ((C : ℤ) + 1) + 31 ≤ pl.position 0 →
      pl.position 2 = -14 →
      pl.position 1 ≤ 17 * ((h : ℤ) + 1) + 1
  | 0, _, pl, hpl, _, _ => by
      have hb := chain_y S C M pl hpl
      have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
      omega
  | i + 1, hi, pl, hpl, hx, hz => by
      rcases List.mem_append.mp hpl with hp | hr
      · exact entry_east_y S C M ds hlen h hh i (by omega) pl hp hx hz
      · exact round_east_y S C M ds hlen i h (by omega) pl hr hx hz

/-- Uniform symbolic bound for the complete, original chronology, including
the terminal fork and excluding only the reset the schedule never executes. -/
theorem complete_east_y (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (hh : 1 ≤ val ds)
    (pl : S.Placement) (hpl : pl ∈ completeSchedule S C M ds)
    (hx : 32 * ((C : ℤ) + 1) + 31 ≤ pl.position 0)
    (hz : pl.position 2 = -14) :
    pl.position 1 ≤ 17 * ((val ds : ℕ) : ℤ) + 18 := by
  rcases List.mem_append.mp hpl with hp | hr
  · have hb := entry_east_y S C M ds hlen (val ds) hh (val ds) le_rfl pl hp hx hz
    omega
  · have hb := probe_row_east_y S C M ds hlen (val ds) pl hr hx hz
    omega

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Native.IntakeSeparation (apexLocal)

/-- Every apex cell is at or east of the fork column. -/
theorem apexLocal_x_lower (C M h : ℕ) (k : Fin 55) :
    32 * ((C : ℤ) + 1) + 31 ≤ apexLocal C M h k 0 := by
  have hk : (-18 : ℤ) ≤ apexOff k 0 := by
    unfold apexOff
    split_ifs <;> simp <;> omega
  change 32 * ((C : ℤ) + 1) + 31 ≤
    32 * ((C : ℤ) - M) + (apexOff k 0 + (32 * ((M + 1 : ℕ) : ℤ) + 49))
  push_cast
  omega

/-- No apex cell is written by the complete source P5 chronology. -/
theorem complete_off_apex (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (hh : 1 ≤ val ds)
    (k : Fin 55) (pl : Tile.Construction.Native.ProbeTailLawU.refP5.Placement)
    (hpl : pl ∈ completeSchedule Tile.Construction.Native.ProbeTailLawU.refP5 C M ds) :
    apexLocal C M (val ds) k ≠ pl.position := by
  intro he
  have hx := apexLocal_x_lower C M (val ds) k
  have hz := Tile.Construction.Native.IntakeSeparation.apexLocal_z C M (val ds) k
  rw [he] at hx hz
  have hp := complete_east_y Tile.Construction.Native.ProbeTailLawU.refP5 C M ds hlen hh pl hpl hx
      hz
  have ha := Tile.Construction.Native.ApexGeometryReduction.apexLocal_y_lower C M (val ds) k
  rw [he] at ha
  omega

end Tile.Construction.Intake.ProbeTailApexWriteSeparation



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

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

/-- The APEX rotation `rotP 2 s` on a flat offset is the lane turn `rotSide (opp s)`. -/
theorem rotP_flat (s : Fin 4) (a : Position 3) (ha : a 2 = 0) :
    ((Tile.Construction.Return.RetNativeJ.rotP 2 s a 0,
        Tile.Construction.Return.RetNativeJ.rotP 2 s a 1, Tile.Construction.Return.RetNativeJ.rotP 2
        s a 2 - 14) :
        Tile.Construction.Model.Scale.Pt) = rotSide (opp s) (a 0, a 1, -14) := by
  fin_cases s <;>
    simp [Tile.Construction.Return.RetNativeJ.rotP, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
      QuarterTurn.rotatePosition, opp, rotSide, ha]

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

open Tile.Construction.Intake.Bands (place_eq_at at_inj rotP_flat)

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

/-- An APEX tile is the lane point `(a₀+32L+17, a₁+17h+56, -14)`. -/
theorem apex_lane (context : ReceiverContext code) (index : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.apex index)).1 =
      context.place ![Tile.Construction.Intake.TailConcrete.apexOff index 0 + 32 *
          Lz code.tiles.length + 17,
        Tile.Construction.Intake.TailConcrete.apexOff index 1 + 17 * hz code.tiles.length + 56,
            -14] := by
  show Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)) = _
  have hz0 : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  rw [Position.translate, add_comm, ← Position.translate, context_centre,
    translate_centre_eq_at, rotP_flat context.side _ hz0, place_eq_at]
  congr 2
  simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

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

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Intake.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.OwnIntakeRet (place_inj)

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.ProbeTailLawU (refP5)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem map_get_comp {α β : Type} (l : List α) (f : Fin l.length → β) (g : β → α)
    (hf : ∀ i, g (f i) = l.get i) : ((List.finRange l.length).map f).map g = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hf]
    rfl

theorem finRange_flatMap {α : Type} :
    ∀ (L : ℕ) (F : ℕ → List α),
      (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

theorem row_move (c : ReceiverContext code) (row : Fin (c.height+1)) :
    ((List.finRange (c.probeMoves hcode hseed row).length).map
        (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ++
      resetRolesAt hcode hseed c row).map ReceiverRole.move =
      rowMoves hcode hseed c row.val := by
  rw [List.map_append, map_get_comp (c.probeMoves hcode hseed row)
    (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl)]
  unfold resetRolesAt rowMoves
  by_cases h : row.val < c.height
  · rw [dif_pos h, if_pos h, map_get_comp (c.resetMoves hcode hseed ⟨row.val,h⟩)
      (fun i => (ReceiverRole.reset ⟨row.val,h⟩ i : ReceiverRole hcode hseed c))
      ReceiverRole.move (fun _ => rfl)]
    unfold ReceiverContext.probeMoves ReceiverContext.resetMoves
    rfl
  · rw [dif_neg h, if_neg h, List.map_nil]
    unfold ReceiverContext.probeMoves
    rfl

theorem rows_move (c : ReceiverContext code) :
    ((List.finRange (c.height+1)).flatMap fun row =>
        (List.finRange (c.probeMoves hcode hseed row).length).map
          (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ++
          resetRolesAt hcode hseed c row).map ReceiverRole.move =
      (List.range (c.height+1)).flatMap (rowMoves hcode hseed c) := by
  rw [List.map_flatMap, ← finRange_flatMap]
  congr 1
  funext row
  exact row_move c row

theorem rows_range (c : ReceiverContext code) :
    ∀ k, k ≤ c.height →
      (List.range k).flatMap (rowMoves hcode hseed c) =
        ((List.range k).flatMap (Tile.Construction.Probe.TailSchedule.roundScheduleS
            (simulator code hcode hseed)
          c.side c.C c.M c.fields.ds)).map (laneMove hcode hseed c)
  | 0, _ => by simp
  | k+1, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, rows_range c k (by omega),
      List.map_append]
    refine congrArg₂ (· ++ ·) rfl ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold rowMoves Tile.Construction.Probe.TailSchedule.roundScheduleS ReceiverContext.probeWord
    rw [if_pos (by omega : k < c.height), List.map_append]

theorem entry_eq (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    ∀ k, Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds k =
      Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds 0 ++
        (List.range k).flatMap (Tile.Construction.Probe.TailSchedule.roundScheduleS S s n m ds)
  | 0 => by simp
  | k+1 => by
    show Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds k ++
      Tile.Construction.Probe.TailSchedule.roundScheduleS S s n m ds k = _
    rw [entry_eq S s n m ds k, List.range_succ, List.flatMap_append, List.append_assoc]
    simp

theorem chain_eq (c : ReceiverContext code) :
    c.chainMoves = (Tile.Construction.Probe.TailSchedule.entryScheduleS (simulator code hcode hseed)
        c.side c.C c.M
      c.fields.ds 0).map (laneMove hcode hseed c) := by
  unfold ReceiverContext.chainMoves
  simp only [Tile.Construction.Probe.TailSchedule.entryScheduleS, List.map_map]
  rfl

theorem height_val (c : ReceiverContext code) : Tile.Construction.Probe.Word.val c.fields.ds =
    c.height := by
  rw [c.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
  show _ = receiverHeight _
  rw [receiverHeight_eq]

/-- **The P5 part of `I(c)` is the structural complete chronology in the lane.** -/
theorem p5_move (c : ReceiverContext code) :
    (p5Roles hcode hseed c).map ReceiverRole.move =
      (Tile.Construction.Probe.TailSchedule.completeScheduleS (simulator code hcode hseed) c.side
          c.C c.M
        c.fields.ds).map (laneMove hcode hseed c) := by
  unfold p5Roles
  rw [List.map_append, map_get_comp c.chainMoves
    (fun i => (ReceiverRole.chain i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl), rows_move, List.range_succ,
    List.flatMap_append, rows_range c c.height le_rfl]
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  rw [height_val c, entry_eq, List.map_append, List.map_append, ← chain_eq c]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rowMoves,
    lt_self_iff_false, if_false, List.append_assoc, ReceiverContext.probeWord]

/-- A P5 site is the lane point of a numeric complete-schedule cell. -/
theorem p5_local (c : ReceiverContext code) {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) :
    ∃ pl ∈ Tile.Construction.Probe.RowsRegionalComplete.completeSchedule refP5 c.C c.M c.fields.ds,
      r.move.1 = c.place pl.position := by
  have hm : r.move ∈ (p5Roles hcode hseed c).map ReceiverRole.move := List.mem_map_of_mem hr
  rw [p5_move] at hm
  obtain ⟨pl, hpl, he⟩ := List.mem_map.mp hm
  have hp := List.mem_map_of_mem (f := fun pl : (simulator code hcode hseed).Placement =>
    pl.position) hpl
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _ refP5] at hp
  obtain ⟨pl0, hpl0, hpos⟩ := List.mem_map.mp hp
  refine ⟨pl0, hpl0, ?_⟩
  rw [← he]
  show c.place pl.position = c.place pl0.position
  rw [hpos]

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- The APEX lane point is the native `apexLocal` of the receiver's parameters. -/
theorem apexLocal_eq (n C M m : ℕ) (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (k : Fin 55) :
    Tile.Construction.Native.IntakeSeparation.apexLocal C M m k =
      ![Tile.Construction.Intake.TailConcrete.apexOff k 0 + 32 * Lz n + 17,
        Tile.Construction.Intake.TailConcrete.apexOff k 1 + 17 * hz n + 56, -14] := by
  have hz0 : Tile.Construction.Intake.TailConcrete.apexOff k 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  funext i
  fin_cases i <;>
    simp [Tile.Construction.Native.IntakeSeparation.apexLocal, claimPos, retBase,
        Position.translate_apply, cellPos,
      addCell, aAnchor, claimCell, claimEntry, Entry.cell, Tile.Construction.Return.Generated.pos,
      Tile.Checker.TreeStock.pos, hz0] <;> linarith

end Apex

theorem p5_ne_apex_proof (c : ReceiverContext code) {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) (k : Fin 55) :
    r.move.1 ≠ (ReceiverRole.apex k : ReceiverRole hcode hseed c).move.1 := by
  obtain ⟨pl, hpl, hpos⟩ := p5_local c hr
  rw [hpos, Tile.Construction.Intake.OwnIntakeRet.apex_lane]
  intro h
  have hq := place_inj c h
  have hh : 1 ≤ Tile.Construction.Probe.Word.val c.fields.ds := by
    rw [height_val]
    show 1 ≤ receiverHeight _
    rw [receiverHeight_eq]
    exact Tile.Construction.Intake.OwnIntakeRet.height_pos _
  have hC : (c.C : ℤ) + 2 = Lz code.tiles.length := by
    show ((receiverC code.tiles.length : ℕ) : ℤ) + 2 = _
    rw [receiverC_eq]
    unfold Tile.Construction.Chain.RetentionHome.Lz
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  have hm : (Tile.Construction.Probe.Word.val c.fields.ds : ℤ) = hz code.tiles.length := by
    rw [height_val]
    show ((receiverHeight code.tiles.length : ℕ) : ℤ) = _
    rw [receiverHeight_eq]
    rfl
  apply Tile.Construction.Intake.ProbeTailApexWriteSeparation.complete_off_apex c.C c.M c.fields.ds
      c.fields.probe_length hh k pl hpl
  rw [hq, apexLocal_eq code.tiles.length _ _ _ hC hm]

end

end Tile.Construction.Intake.Sites



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.Sites in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Progress.CaseHeadNoClaim in
open Tile.Construction.Model.ServiceInstallLayout (opp) in
open Tile.Construction.Chain.RetentionHome (Lz hz) in
open Tile.Construction.Native.ProbeTailLawU (refP5) in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Return.RetNativeJ in
open Tile.Construction.Return.Generated in
open Tile.Construction.Return.WinnerReturnForced in
open Tile.Construction.Prefix.ReaderRetFrame (retBase) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (c : ReceiverContext code) {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) (k : Fin 55),
    r.move.1 ≠ (ReceiverRole.apex k : ReceiverRole hcode hseed c).move.1 :=
  @Tile.Construction.Intake.Sites.p5_ne_apex_proof
end
