-- Prove2me | solution 1 for Tile.Construction.Native.WritersFull.q6_not_cross
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:11:24.028286+00:00
-- url     : https://prove2.me/submissions/f9ecc2bc-bf3a-4471-9d22-344cea7f9905

import Definitions.hex_5f.hex_cd.Def_Tile_Construction_Prefix_StationCellBounds
import Definitions.hex_91.hex_e0.Def_Tile_Construction_Head_EvenTemplates
import Definitions.hex_07.hex_e3.Def_Tile_Construction_Native_WritersFull
import Definitions.hex_46.hex_8b.Def_Tile_Construction_Native_RegionShallow
import Definitions.hex_a4.hex_0f.Def_Tile_Construction_Native_Writers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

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

-- source: Tile.Construction.Passes.Tdn.KCells
section

set_option autoImplicit false

open Tile.Geometry

namespace Tile.Construction.Passes.Tdn.TDNPieceGenerated

end Tile.Construction.Passes.Tdn.TDNPieceGenerated

namespace Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Passes.Tdn.TDNKGenerated

open Tile.Geometry.Segments (polyline polyFrom pieceBoxes Covers covers_polyline InReg BoxIn InBox region_of_covers PointOff axisSegment)

namespace Corners

end Corners

theorem stationTurns_eq (p b : Bool) : Rule.stationTurns p b = Corners.stationTurns p b := rfl

theorem segTurns_eq (east : Bool) : Rule.segTurns east = Corners.segTurns east := rfl

/-- The station cells as the polyline of their corners. -/
theorem stationCells_corners (p b : Bool) :
    stationCells p b = polyline (Corners.stationTurns p b) := by
  rw [stationCells_poly, stationTurns_eq]

theorem prefixCells_corners (p : Bool) : prefixCells p = polyline Corners.prefixTurns := by
  cases p <;> rfl

theorem segCells_corners (p east : Bool) : segCells p east = polyline (Corners.segTurns east) := by
  rw [segCells_poly, segTurns_eq]

theorem headCells_corners (p : Bool) : headCells p = polyline Corners.headTurns := by
  cases p <;> rfl

end Tile.Construction.Passes.Tdn.KTables

namespace Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell cellPos)

open Tile.Construction.Passes.Tdn.KTables (stationCells prefixCells segCells headCells)

theorem pos_ext {p q : Position 3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) :
    p = q := by
  funext a; fin_cases a <;> assumption

theorem cAt_consumer (n k : ℕ) (c : Cell) :
    cAt (consumerBase n) (slot c k) =
      Tile.Construction.Passes.Tdn.TDNPieceGenerated.pos (c.1 - 32 * (k : ℤ) + 32 * (n : ℤ))
        (c.2.1 - 17) (c.2.2 + 7) := by
  apply pos_ext <;>
    simp [cAt, slot, consumerBase, Position.translate_apply,
      Tile.Construction.Passes.Tdn.TDNPieceGenerated.pos, cellPos] <;> ring

end Tile.Construction.Passes.Tdn.KPass



end

-- source: Tile.Construction.Passes.Tdn.KSep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.KSep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Geometry.Segments (pieceBoxes Covers covers_single InReg BoxIn region_of_covers ClipApart)

theorem mem_kinds (κ : Kind) : κ ∈ kinds := by
  cases κ with
  | st b => cases b <;> simp [kinds]
  | _ => simp [kinds]

theorem stationCells_covers_turns (p b : Bool) :
    Covers (stationCells p b) (pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.stationTurns
        p b)) := by
  rw [stationCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem prefixCells_covers_turns (p : Bool) :
    Covers (prefixCells p)
        (pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.prefixTurns) := by
  rw [prefixCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem segCells_covers_turns (p east : Bool) :
    Covers (segCells p east) (pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns
        east)) := by
  rw [segCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem headCells_covers_turns (p : Bool) :
    Covers (headCells p) (pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.headTurns) := by
  rw [headCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem kCells_covers (p : Bool) (κ : Kind) : Covers (kCells p κ) (kBoxes p κ) := by
  cases κ with
  | st b => exact stationCells_covers_turns p b
  | pre => exact prefixCells_covers_turns p
  | segE => exact segCells_covers_turns p true
  | segW => exact segCells_covers_turns p false
  | head => exact headCells_covers_turns p

theorem vCells_covers (p : Bool) (κ : Kind) : Covers (vCells p κ) (vBoxes p κ) := by
  cases κ with
  | st b => exact stationCells_covers_turns p b
  | pre => exact (prefixCells_covers_turns p).append (covers_single _)
  | segE => exact segCells_covers_turns p true
  | segW => exact segCells_covers_turns p false
  | head => exact (headCells_covers_turns p).append (covers_single _)

/-- The `x`/`y` region of the boxes of every piece, placed and needed-vacant. -/
theorem kv_boxIn : ∀ p ∈ [false, true], ∀ κ ∈ kinds,
    (∀ bx ∈ kBoxes p κ, BoxIn (-3) 32 (-1) 25 (-1000) 1000 bx) ∧
      (∀ bx ∈ vBoxes p κ, BoxIn (-3) 32 (-1) 25 (-1000) 1000 bx) := by
  decide +kernel

theorem bounds_true : ([false, true].all fun p => kinds.all fun κ =>
    boundsOK (kCells p κ) && boundsOK (vCells p κ)) = true := by
  simp only [List.all_eq_true, Bool.and_eq_true, boundsOK, decide_eq_true_eq]
  intro p hp κ hκ
  obtain ⟨h1, h2⟩ := kv_boxIn p hp κ hκ
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h := region_of_covers (kCells_covers p κ) h1 c hc
    unfold InReg at h
    omega
  · have h := region_of_covers (vCells_covers p κ) h2 c hc
    unfold InReg at h
    omega

theorem kCells_bounds (p : Bool) (κ : Kind) {c : Cell} (hc : c ∈ kCells p κ) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := bounds_true
  simp only [List.all_eq_true, Bool.and_eq_true, boundsOK, decide_eq_true_eq] at h
  exact (h p (by cases p <;> simp) κ (mem_kinds κ)).1 c hc

end Tile.Construction.Passes.Tdn.KSep

namespace Tile.Construction.Passes.Tdn.Chain

open Tile.Geometry

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero stationRunCells segRunCells fullCells)

open Tile.Construction.Passes.Tdn.KSep

/-- The stations of a row: the station with `k` symbols after it places the template of the
bit it reads at slot `k`. -/
theorem mem_stationRunCells {p : Bool} {u : Position 3} {q : Position 3} :
    ∀ (v : List Bool), q ∈ stationRunCells p u v →
      ∃ k < v.length, ∃ c ∈ stationCells p (v.getD (v.length - 1 - k) false),
        q = cAt u (slot c k)
  | [], h => by simp [stationRunCells] at h
  | x :: l, h => by
      simp only [stationRunCells, List.mem_append, List.mem_map] at h
      rcases h with ⟨c, hc, rfl⟩ | h
      · refine ⟨l.length, by simp, c, ?_, rfl⟩
        simpa using hc
      · obtain ⟨k, hk, c, hc, rfl⟩ := mem_stationRunCells l h
        refine ⟨k, by simp only [List.length_cons]; omega, c, ?_, rfl⟩
        have he : (x :: l).length - 1 - k = (l.length - 1 - k) + 1 := by
          simp only [List.length_cons]; omega
        rw [he, List.getD_cons_succ]
        exact hc

/-- The west segments of a row (state `false`): the segment of the station with `m` symbols
after it sits at slot `n - m`. -/
theorem mem_segRunCells_false {p : Bool} {u : Position 3} {n : ℕ} {q : Position 3} :
    ∀ (l : List Bool), q ∈ segRunCells p u n false l →
      ∃ m < l.length, ∃ c ∈ segCells p false, q = cAt u (slot c (n - m))
  | [], h => by simp [segRunCells] at h
  | _ :: l, h => by
      simp only [segRunCells, List.mem_append, List.mem_map] at h
      rcases h with ⟨c, hc, rfl⟩ | h
      · exact ⟨l.length, by simp, c, hc, rfl⟩
      · obtain ⟨m, hm, c, hc, rfl⟩ := mem_segRunCells_false l h
        exact ⟨m, by simp only [List.length_cons]; omega, c, hc, rfl⟩

/-- **Where the position schedule places** (row-free form of `placed_kind`): every position of
the pass over `b :: w` at `u` is a template cell of a piece at an admissible slot, a station
reading the row's bit at its slot. -/
theorem fullCells_kind {p b : Bool} {w : List Bool} {u : Position 3} {q : Position 3}
    (h : q ∈ fullCells p b w u) :
    ∃ κ k c, c ∈ kCells p κ ∧ PieceAt b w κ k ∧ q = cAt u (slot c k) := by
  simp only [fullCells, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨k, hk, c, hc, rfl⟩ := mem_stationRunCells (b :: w) h
    simp only [List.length_cons] at hk
    refine ⟨.st ((b :: w).getD (w.length - k) false), k, c, ?_, ⟨?_, ?_⟩, rfl⟩
    · have he : (b :: w).length - 1 - k = w.length - k := by
        simp only [List.length_cons]; omega
      rw [he] at hc
      exact hc
    · show k ≤ w.length
      omega
    · intro c' hc'
      cases hc'
      exact ⟨by omega, rfl⟩
  · simp only [List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨.pre, 0, c, hc, ⟨rfl, fun _ h => by cases h⟩, by rw [slot_zero]⟩
  · simp only [segRunCells, List.mem_append, List.mem_map] at h
    rcases h with ⟨c, hc, rfl⟩ | h
    · refine ⟨.segE, _, c, hc, ⟨?_, fun _ h => by cases h⟩, rfl⟩
      show _ = 0
      omega
    · obtain ⟨m, hm, c, hc, rfl⟩ := mem_segRunCells_false w h
      refine ⟨.segW, w.length - m, c, hc, ⟨?_, fun _ h => by cases h⟩, rfl⟩
      show 1 ≤ w.length - m ∧ w.length - m ≤ w.length
      omega
  · simp only [List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨.head, w.length, c, hc, ⟨rfl, fun _ h => by cases h⟩, rfl⟩

end Tile.Construction.Passes.Tdn.Chain



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

theorem rot1_iterate_z (k : ℕ) (p : Pt) : (rot1^[k] p).2.2 = p.2.2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem rot_z (p : Pt) (j : ℕ) : (rot p j).2.2 = p.2.2 := rot1_iterate_z _ p

theorem leg_place_z (n : ℕ) (s : Site) (i : ℤ) (u : Pt) :
    ((leg n s).place i u).2.2 = (leg n s).z + (leg n s).dz * i + u.2.2 := by
  cases s <;> simp [leg, Leg.place, rot_z]

theorem place_z (n : ℕ) (b : Position 3) (side : ℕ) (v : Pt) :
    place n b side v 2 = scaleInt (Tile.Construction.Model.Repr.blockScale n) * b 2 +
        Tile.Construction.Model.Repr.halfScale n + v.2.2 := by
  simp [place, vec, rot_z]

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

/-- The station row fits inside half a block: `32L + 20 < H`. -/
theorem width_lt_half (n : ℕ) : 32 * Lz n + 20 < 17 * hz n + 170 := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Lz hz
  omega

end Tile.Construction.Chain.RetentionHome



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

/-- Every source segment lies at depth `z ≤ -3` or at height `y ≤ 12`, and at height
`y ≥ 1`. -/
theorem segLow_of_mem {ab : Pt × Pt} (h : ab ∈ waypoints.zip waypoints.tail) :
    (max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.2 ab.2.2.2 ≤ -3 ∨
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 ≤ 12) ∧
      1 ≤ min (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 := by
  have h0 := profile_ok
  simp only [profile, Bool.and_eq_true, List.all_eq_true] at h0
  have hs := h0.1 ab h
  simp only [segBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  exact hs.2

end Tile.Construction.Prefix.Backwrite



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

theorem inCube_of_inStrip {H : ℤ} (hH : 124 ≤ H) {f : Fin 4} {w : Pt} (h : InStrip H f w) :
    InCube H w := by
  fin_cases f <;> simp only [InStrip, InCube] at h ⊢ <;> omega

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem half_ge' (n : ℕ) : 124 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have := half_ge n; omega

/-- **The strip certificate** (affine, pass index explicit, every `n`, all four
sides): a crossing-pass cell that leaves its sender's cube lies in the receiving
strip of the face it crosses. -/
theorem strip_of_outside (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side)) :
    InStrip (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side)) := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout ⊢
  rw [hc]
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, InStrip, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout ⊢ <;>
    omega

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

/-- Moving to the neighbour block in direction `f`. -/
theorem at_recv (n : ℕ) (b : Position 3) (f : Fin 4) (w : Pt) :
    at_ n b w = at_ n (b + vec (dirOf f)) (recv (Tile.Construction.Model.Scale.scaleR5 n) f w) := by
  funext k
  simp only [at_, scaleInt_eq, recv, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Native.RetentionNotch
section

set_option autoImplicit false

namespace Tile.Construction.Native.RetentionNotch

open Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- **Only TDN_12 reaches the notch** (affine, pass index explicit, every `n`, all
four sides, box templates).  A crossing cell outside its sender at receiver depth
at least 113 is a cell of the last TDN pass of chain 0, 1 or 3, at depth
`97 + u.y`, so `u.y ≥ 16`. -/
theorem notch_is_tdn12 (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side))
    (hd : 113 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side))) :
    ((s = .c0tdn ∧ i = 11) ∨ (s = .c1tdn ∧ i = 8) ∨ (s = .c3tdn ∧ i = 2)) ∧
      depthOf (Tile.Construction.Model.Repr.halfScale n) (face side s)
        (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
            (rot ((leg n s).place i u) side)) =
          97 + u.2.1 ∧
      16 ≤ u.2.1 := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout hd ⊢
  rw [hc] at hd ⊢
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, depthOf, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout hd ⊢ <;>
    omega

end Tile.Construction.Native.RetentionNotch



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

-- source: Tile.Construction.Chain.TdnBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TdnBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero fullCells)

/-- A station-frame cell `k` pitches west, in the leg-local frame. -/
theorem legLocal_cAt_slot (w : List Bool) (u : Position 3) (c : Cell) (k : ℕ) :
    legLocal w u (cAt u (slot c k)) =
      (c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ), c.2.1, c.2.2) := by
  simp only [legLocal, cAt, slot, Position.translate_apply, cellPos_zero, cellPos_one,
    cellPos_two, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end Tile.Construction.Chain.TdnBox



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

-- source: Tile.Construction.Prefix.StationCellBounds
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationCellBounds

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.PathGeometry (firstStep axisSegment_inHalfBox polyline_drop_one_eq_pairSegments)

theorem fits_pos {x y z : ℤ} (h : Fits x y z) : CellFits (pos x y z) := h

theorem fits_northShift {y a b c : ℤ} (h : Fits a (b + if y ≤ b then 1 else 0) c) :
    CellFits (Tile.Construction.Prefix.StationShift.northShift y (pos a b c)) := h

theorem fits_point {q : Pt} (h : Fits q.1 q.2.1 q.2.2) : CellFits (pos q.1 q.2.1 q.2.2) :=
  fits_pos h

theorem allFits_append {A B : List (Position 3)} (hA : AllFits A) (hB : AllFits B) :
    AllFits (A ++ B) := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hA u hu
  · exact hB u hu

theorem allFits_ite {c : Prop} [Decidable c] {A : List (Position 3)} (hA : AllFits A) :
    AllFits (if c then A else []) := by
  split
  · exact hA
  · intro u hu
    simp at hu

theorem allFits_singleton {u : Position 3} (h : CellFits u) : AllFits [u] := by
  intro v hv
  rw [List.mem_singleton] at hv
  subst hv
  exact h

/-- A cell of a half-open source segment fits when the box from its first step to its end does. -/
theorem fits_of_segment {a b q : Pt} (hq : q ∈ Tile.Construction.Prefix.Guide.axisSegment a b)
    (h : boxFitsB (firstStep a b) b = true) : Fits q.1 q.2.1 q.2.2 := by
  have hr := axisSegment_inHalfBox a b q hq
  simp only [Tile.Construction.Prefix.PathGeometry.InBox, Tile.Geometry.Segments.InBox] at hr
  simp only [boxFitsB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  generalize firstStep a b = f at hr h
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩ := hr
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold Fits
  refine ⟨by omega, by omega, by omega, fun ha hb => ?_, fun ha => ?_, fun ha hb hc hd => ?_, ?_⟩
  · rcases h3 with (h3 | h3) | ⟨h3, h3'⟩ <;> omega
  · rcases h4 with h4 | h4 <;> omega
  · rcases h5 with (((h5 | h5) | h5) | h5) | ⟨⟨h5, h5'⟩, h5''⟩ <;> omega
  · rintro ⟨hy, hz⟩
    rcases h6 with ((h6 | h6) | h6) | h6 <;> omega

/-- The guide cells after LO are the half-open segments of its source corners. -/
theorem guide_points_fit (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints) :
    Fits q.1 q.2.1 q.2.2 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.PathGeometry.guideCorners.zip
      Tile.Construction.Prefix.PathGeometry.guideCorners.tail, boxFitsB (firstStep ab.1 ab.2) ab.2 =
          true := by
    decide
  have hg : Tile.Construction.Prefix.Guide.guidePoints = (7, 1, 0) ::
      Tile.Construction.Prefix.Guide.guidePoints.drop 1 := rfl
  rw [hg, List.mem_cons] at hq
  rcases hq with rfl | hq
  · change Fits 7 1 0
    unfold Fits
    omega
  · have hd : Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
        (Tile.Construction.Prefix.PathGeometry.guideCorners.zip
          Tile.Construction.Prefix.PathGeometry.guideCorners.tail).flatMap
            (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) :=
      polyline_drop_one_eq_pairSegments Tile.Construction.Prefix.PathGeometry.guideCorners
    rw [hd] at hq
    obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
    exact fits_of_segment hq (hb ab hab)

/-- The marker cells are the half-open segments of its source corners after LO. -/
theorem marker_points_fit (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) :
    Fits q.1 q.2.1 q.2.2 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.PathGeometry.markerCorners.zip
      Tile.Construction.Prefix.PathGeometry.markerCorners.tail,
      boxFitsB (firstStep ab.1 ab.2) ab.2 = true := by
    decide
  have hm : Tile.Construction.Prefix.Tail.markerPoints =
      (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
        Tile.Construction.Prefix.PathGeometry.markerCorners.tail).flatMap
          (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
    rw [← polyline_drop_one_eq_pairSegments]
    rfl
  rw [hm] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  exact fits_of_segment hq (hb ab hab)

/-- The eight BACKWRITE pieces are the half-open segments of the 79 source waypoints. -/
theorem backwrite_segments :
    Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  unfold Tile.Construction.Prefix.Backwrite.backwritePoints
  simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
    Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
    Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
    Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
    Tile.Construction.Prefix.Backwrite.part, polyline_drop_one_eq_pairSegments]
  simp only [← List.flatMap_append]
  congr 1

/-- The BACKWRITE cells fit, by the bounds of the source segments. -/
theorem backwrite_points_fit (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    Fits q.1 q.2.1 q.2.2 := by
  rw [backwrite_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  simp only [Tile.Construction.Prefix.PathGeometry.InBox, Tile.Geometry.Segments.InBox,
    Tile.Construction.Prefix.PathGeometry.firstStep] at hr
  obtain ⟨hneg, -, hy25, -, -⟩ := Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab
  obtain ⟨hlow, hy1⟩ := Tile.Construction.Prefix.Backwrite.segLow_of_mem hab
  generalize Tile.Geometry.Segments.firstStep ab.1 ab.2 = f at hr hneg hy25 hlow hy1
  obtain ⟨hx0, hx1, hy0, hy1', hz0, hz1⟩ := hr
  unfold Fits
  rcases hlow with hl | hl <;> omega

theorem reader_fits (b : Bool) :
    AllFits (([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
          (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b)) := by
  intro u hu
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
  cases b <;>
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Tile.Construction.Prefix.PrefixStructuralReader.readerPos,
        Tile.Construction.Prefix.PrefixStructuralReader.branchY, Bool.false_eq_true,
      ↓reduceIte] <;>
    exact fits_pos (by unfold Fits; omega)

/-- A native store cell after the north shift. -/
theorem rawStore_fits (b w : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.rawStore b w) :
    CellFits (Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w) q) := by
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.rawStore, List.mem_append,
      List.mem_cons, List.mem_map,
    List.mem_finRange, true_and, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals apply fits_northShift
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · have hi := i.isLt
    cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Tile.Construction.Prefix.Store.northRunCount, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
      unfold Fits <;> (try split_ifs) <;> omega
  all_goals
    cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
      unfold Fits <;> omega

theorem store_fits (b w : Bool) : AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.store b
    w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.store, List.mem_flatMap] at hu
  obtain ⟨q, hq, hu⟩ := hu
  have hraw := rawStore_fits b w q hq
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · apply fits_pos
      cases w <;>
        simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
        unfold Fits <;> omega
    · exact hraw
  · simp only [List.mem_singleton] at hu
    subst hu
    exact hraw

/-- An entry of a run `List.range n` read as integers lies in `[0, n)`. -/
theorem castRange_bound {n : ℕ} {k : ℤ} (h : k ∈ ((List.range n : List ℕ) : List ℤ)) :
    0 ≤ k ∧ k < n := by
  simp only [List.mem_flatMap, List.bind_eq_flatMap, List.pure_def, List.mem_singleton,
    List.mem_range] at h
  obtain ⟨a, ha, rfl⟩ := h
  omega

/-- A point of the odd native return. -/
theorem oddReturn_fits (w : Bool) (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.NativeReturn.oddReturnPoints w) :
    Fits q.1 (q.2.1 + if Tile.Construction.Prefix.Store.sourceStoreY w ≤ q.2.1 then 1 else 0)
        q.2.2 := by
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl
  unfold Tile.Construction.Prefix.NativeReturn.oddReturnPoints at hq
  generalize Tile.Construction.Prefix.Store.sourceStoreY w = Y at hq hY ⊢
  simp only [List.mem_append] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> unfold Fits <;> split_ifs <;>
      omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := castRange_bound hk
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · simp only [List.mem_singleton] at hq
    subst hq
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := castRange_bound hk
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> unfold Fits <;> split_ifs <;> omega

theorem returning_fits (w : Bool) :
    AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.returning w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.returning, List.mem_flatMap,
      List.mem_finRange, true_and] at hu
  obtain ⟨i, hu⟩ := hu
  have hq : Tile.Construction.Prefix.NativeReturn.returnPoint true w i ∈
      Tile.Construction.Prefix.NativeReturn.oddReturnPoints w :=
    List.getElem_mem i.isLt
  have hfit := oddReturn_fits w _ hq
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact fits_northShift hfit
    · apply fits_pos
      cases w <;>
        simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
        unfold Fits <;> omega
  · simp only [List.mem_singleton] at hu
    subst hu
    exact fits_northShift hfit

/-- A point of the double store at height `y`. -/
theorem double_point (y : ℤ) (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.doublePoints y) :
    2 ≤ q.1 ∧ q.1 ≤ 4 ∧ q.2.1 = y ∧ -14 ≤ q.2.2 ∧ q.2.2 ≤ -1 := by
  simp only [Tile.Construction.Prefix.Tail.doublePoints, List.mem_append, List.mem_cons,
      List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at hq
  rcases hq with ((((⟨k, hk, rfl⟩ | (rfl | rfl)) | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) <;>
    dsimp only <;> refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> omega

theorem double_fits (w : Bool) : AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.double
    w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.double, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  have hq : Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i ∈
      Tile.Construction.Prefix.Tail.doublePoints (Tile.Construction.Prefix.Store.sourceStoreY w +
          1) :=
    List.getElem_mem _
  obtain ⟨h1, h2, h3, h4, h5⟩ := double_point _ _ hq
  apply fits_point
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl
  generalize Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i = q
    at h1 h2 h3 h4 h5 ⊢
  generalize Tile.Construction.Prefix.Store.sourceStoreY w = Y at h3 hY
  unfold Fits
  omega

theorem marker_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.marker := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.marker, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (marker_points_fit _ (List.getElem_mem _))

theorem backwrite_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.backwrite := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.backwrite, List.mem_map,
      List.mem_finRange, true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (backwrite_points_fit _ (List.getElem_mem _))

theorem guide_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.guide := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.guide, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (guide_points_fit _ (List.getElem_mem _))

/-- **Every cell of an odd station fits.** -/
theorem positions_fits (b w tail trigger : Bool) :
    AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trigger) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  refine allFits_append (allFits_append (allFits_append (allFits_append (allFits_append
    (allFits_append (allFits_append (allFits_append (reader_fits b) (store_fits b w))
    (allFits_ite (double_fits w))) (returning_fits w)) (allFits_singleton ?_))
    (allFits_ite marker_fits)) (allFits_ite backwrite_fits)) guide_fits)
    (allFits_singleton (fits_pos (by unfold Fits; omega)))
  apply fits_northShift
  cases w <;>
    simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
    unfold Fits <;> omega

/-- **Every cell of the seven odd station geometries fits.** -/
theorem qgeom_fits {g : ℕ} (hg : g < 7) : AllFits (Q6serGen.qgeom g) := by
  have h7 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by omega
  rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false false false false =
        Q6serGen.qgeom 0 := ordinary_geometry false false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true true false false =
        Q6serGen.qgeom 1 := ordinary_geometry true true
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true false false false =
        Q6serGen.qgeom 2 := ordinary_geometry true false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false true false false =
        Q6serGen.qgeom 3 := ordinary_geometry false true
    rw [← h]; exact positions_fits _ _ _ _
  · rw [← trigger_geometry]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false false true false =
        Q6serGen.qgeom 5 := tail_geometry false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true true true false =
        Q6serGen.qgeom 6 := tail_geometry true
    rw [← h]; exact positions_fits _ _ _ _

/-- The coordinate facts of a cell of an odd station geometry. -/
theorem qgeom_cell {g : ℕ} (hg : g < 7) {u : Position 3} (hu : u ∈ Q6serGen.qgeom g) :
    Fits (u 0) (u 1) (u 2) :=
  qgeom_fits hg u hu

end Tile.Construction.Prefix.StationCellBounds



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

/-- On `Tile.Construction.Encoding.GridLayout.slice` the planar step embeds as `vec (dirOf s)`. -/
theorem embed_sideStep (s : Side) : slice.embed (sideStep s) = vec (dirOf s) := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

/-- **The destination is the geometric neighbour across the face** used by
`Tile.Construction.Chain.RetentionCommit.transit_strip`. -/
theorem embed_destination (e : Edge) :
    slice.embed (destination e) = slice.embed e.1 + vec (dirOf e.2) := by
  simp only [destination, Position.translate, map_add, embed_sideStep]
  exact add_comm _ _

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

theorem embed_injective : Function.Injective slice.embed :=
  slice.project_embed.injective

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

/-- **Sender side of the seam** (affine, every `n`): a transit cell of sender
`q` lies in the neighbour across some face `f` at receiver depth at most 122. -/
theorem transit_depth_le {n : ℕ} {tpl : Tile.Construction.Chain.RetentionHome.PassTemplates n}
    {q p : Position 3}
    (h : Tile.Construction.Chain.RetentionHome.r5Transit n tpl q p) :
    ∃ f : Fin 4,
      blockIndex (Tile.Construction.Model.Repr.blockScale n) p = q +
          Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Chain.RetentionCommit.dirOf
          f) ∧
      Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (centred n (q + Tile.Construction.Chain.RetentionHome.vec
            (Tile.Construction.Chain.RetentionCommit.dirOf f)) p) ≤ 122 := by
  obtain ⟨⟨side, s, i, hlo, hhi, u, hu, rfl⟩, hne⟩ := h
  have hout : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s).place i u)
          side) := by
    intro hin
    exact hne (by rw [Tile.Construction.Chain.RetentionCommit.place_eq_at]; exact
                    Tile.Construction.Chain.RetentionCommit.blockIndex_at n q hin)
  have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n side s i u hlo hhi
      (tpl.box s i u hu) hout
  refine ⟨Tile.Construction.Chain.RetentionCommit.face side s, ?_, ?_⟩
  · rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n q
      (Tile.Construction.Chain.RetentionCommit.face side s)]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
          (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)
  · rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n q
      (Tile.Construction.Chain.RetentionCommit.face side s),
      centred_at]
    have hy := (tpl.box s i u hu).2.2.2.1
    by_cases hd : 113 ≤ Tile.Construction.Native.RetentionNotch.depthOf
        (Tile.Construction.Model.Repr.halfScale n) (Tile.Construction.Chain.RetentionCommit.face
        side s)
        (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
            (Tile.Construction.Chain.RetentionCommit.face side s)
          (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s).place
              i u) side))
    · obtain ⟨-, heq, -⟩ :=
        Tile.Construction.Native.RetentionNotch.notch_is_tdn12 n side s i u hlo hhi
            (tpl.box s i u hu) hout hd
      rw [heq]; omega
    · omega

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Intake.Lane
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Lane

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 SpatialOwner)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

/-- A lane cell inside the receiver cube lies in the receiver's block. -/
theorem laneCell_blockIndex (n : ℕ) (e : Edge) {q : Position 3}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) (lanePt n e.2 q)) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
        slice.embed (destination e) :=
  Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ h

variable {SL : Type} [DecidableEq SL]

section Cube

/-- **Bounds of every even Q6SER station geometry cell** (seven constant
geometries, one kernel check each). -/
theorem evenGeom_bounds : ∀ (g : ℕ), ∀ q ∈ Tile.Construction.Prefix.Q6serGenEven.qgeom g,
    -98 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 26 ∧ -16 ≤ q 2 ∧ q 2 ≤ 7
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | _ + 7 => by intro q hq; simp [Tile.Construction.Prefix.Q6serGenEven.qgeom] at hq

/-- Rotation by a side keeps a point with all coordinates in `(-H, H)` in the
cube. -/
theorem inCube_rotSide_of_bounds {H X Y Z : ℤ} (hX : -H < X ∧ X < H) (hY : -H < Y ∧ Y < H)
    (hZ : -H < Z ∧ Z < H) (s : Side) : InCube H (rotSide s (X, Y, Z)) := by
  fin_cases s <;> simp only [InCube, rotSide] <;> omega

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

end Cube

end

end Tile.Construction.Intake.Lane

namespace Tile.Construction.Intake.Lane

end Tile.Construction.Intake.Lane



end

-- source: Tile.Construction.Model.PayloadScale
section

set_option autoImplicit false

namespace Tile.Construction.Model.PayloadScale

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

theorem r5C_le (n : ℕ) : r5C n ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
  unfold r5C; omega

/-- **The `hC` premise**: the payload size is at most the R5 word length. -/
theorem r5C_le_Lz (n : ℕ) : (r5C n : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz n := by
  unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast r5C_le n

open Tile.Construction.Intake.Lane

open Tile.ATAM Tile.Geometry

open Tile.ATAM.R5Service (Tile3)

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Model.PayloadScale



end

-- source: Tile.Construction.Model.ServiceSeam
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceSeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.KSep

open Tile.Construction.Passes.Tdn.Chain

open Tile.Construction.Chain.Chain (cp)

open Tile.Construction.Probe.RowReset (posCell)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM.R5Service (Edge)

/-- Geometry extents used by the check: `y ≥ -1`. The odd geometries are the source station
cells (`Tile.Construction.Prefix.StationCellBounds.qgeom_cell`); the even ones are bounded by
`Tile.Construction.Intake.Lane.evenGeom_bounds`. -/
theorem qGeo_low (odd : Bool) {g : ℕ} (hg : g < 7) {q : Cell} (hq : q ∈ qGeo odd g) :
    -1 ≤ q.2.1 := by
  unfold qGeo at hq
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu
    exact (Tile.Construction.Intake.Lane.evenGeom_bounds g u hu).2.2.1
  · simp only [↓reduceIte] at hu
    exact (Tile.Construction.Prefix.StationCellBounds.qgeom_cell hg hu).1

/-- The consumer-frame coordinates of a TDN cell. -/
theorem cAt_consumer_coords (n k : ℕ) (c : Cell) :
    cAt (consumerBase n) (slot c k) 0 = c.1 - 32 * (k : ℤ) + 32 * (n : ℤ) ∧
    cAt (consumerBase n) (slot c k) 1 = c.2.1 - 17 ∧
    cAt (consumerBase n) (slot c k) 2 = c.2.2 + 7 := by
  rw [cAt_consumer]
  simp [pos]

theorem cp_coords (j : ℤ) (q : Cell) :
    cp j q 0 = 32 * j + q.1 ∧ cp j q 1 = q.2.1 ∧ cp j q 2 = q.2.2 := by
  simp [cp, Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
      Tile.Construction.Chain.Chain.col,
    Tile.Checker.TreeStock.pos]

theorem slotMeet_sound (n k j : ℕ) (κ : Kind) (hk : slotOK n k κ) (hj : j ≤ n) :
    slotMeet κ ((n : ℤ) - k - j) = true := by
  cases κ <;> simp only [slotOK] at hk <;> simp [slotMeet] <;> omega

theorem staticOK_true : staticOK = true := by
  decide +kernel

/-- **Static seam, exact exceptions** (all `n`, all words, both bits): a TDN cell
of parity `p` and a cell of the Q6SER of parity `!p` coincide only at a read
guard `(2,0,0)` or `(2,2,0)` of a Q6SER column.  With `static_seam_fails`, the
read guards are exactly the cells a word-independent partition can not split:
the TDN station copying bit `b` writes guard `b` of its column, the Q6SER
station reading bit `!b` routes through it.  This holds for each parity pairing
separately, so fixing the intake parity does not remove it. -/
theorem seam_static_guards (p : Bool) (κ : Kind) {c : Cell} (hc : c ∈ kCells p κ) (n k : ℕ)
    (hk : slotOK n k κ) {g : ℕ} (hg : g < 7) {q : Cell} (hq : q ∈ qGeo (!p) g) (j : ℕ)
    (hj : j ≤ n) (heq : cAt (consumerBase n) (slot c k) = cp j q) :
    q = ((2 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ q = ((2 : ℤ), (2 : ℤ), (0 : ℤ)) := by
  obtain ⟨hx0, hy0, hz0⟩ := cAt_consumer_coords n k c
  obtain ⟨hx1, hy1, hz1⟩ := cp_coords j q
  have hx : c.1 - 32 * (k : ℤ) + 32 * (n : ℤ) = 32 * (j : ℤ) + q.1 := by
    rw [← hx0, ← hx1, heq]
  have hy : c.2.1 - 17 = q.2.1 := by rw [← hy0, ← hy1, heq]
  have hz : c.2.2 + 7 = q.2.2 := by rw [← hz0, ← hz1, heq]
  obtain ⟨-, -, -, hcy⟩ := kCells_bounds p κ hc
  have hqy := qGeo_low (!p) hg hq
  have hslot := slotMeet_sound n k j κ hk hj
  have hΔ : (q.1 - c.1) / 32 = (n : ℤ) - k - j := by omega
  have hm : (q.1 - c.1) % 32 = 0 := by omega
  have h := staticOK_true
  simp only [staticOK, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at h
  have h1 := h p (by cases p <;> simp) κ (mem_kinds κ) g (List.mem_range.mpr hg) c
    ⟨hc, by omega⟩ q ⟨hq, by omega⟩
  simp only [hΔ, hslot, hm, decide_true, Bool.and_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, isGuard, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd ⟨by omega, by omega⟩ h1
  · exact h1

end Tile.Construction.Model.ServiceSeam



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell laneCell_blockIndex inCube_rotSide_of_bounds)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

/-- A lane-box cell is placed inside the destination cube. -/
theorem box_inCube {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (s : Side) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi; have := hb.y_lo
  have := hb.y_hi; have := hb.z_lo; have := hb.z_hi
  unfold lanePt
  apply inCube_rotSide_of_bounds <;> (try simp only [gX, gY]) <;> constructor <;> omega

/-- **`recv_home`**: a lane-box cell lies in the destination's block. -/
theorem deep_home {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (e : Edge) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
        slice.embed (destination e) :=
  laneCell_blockIndex n e (box_inCube hb e.2)

/-- **Depth of a deep lane cell**: at least `123` from every face. -/
theorem deep_depth {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : 9 ≤ q 1)
    (s : Side) (f : Fin 4) : 123 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi
  have := hb.y_hi
  rw [hH]
  unfold lanePt
  fin_cases s <;> fin_cases f <;> simp only [depthOf, rotSide, gX, gY] <;> omega

/-- **`static_cross_recv` on the deep part**: a deep lane cell is no crossing cell
of any sender, for any templates. -/
theorem deep_not_cross {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : 9 ≤ q 1)
    (e : Edge) (tpl : Tile.Construction.Chain.RetentionHome.PassTemplates n) (b : Macro) :
    laneCell n e q ∉ crossCells n tpl b := by
  intro h
  obtain ⟨f, hblk, hd⟩ := transit_depth_le h.1
  rw [deep_home hb e] at hblk
  rw [← hblk] at hd
  unfold laneCell at hd
  rw [centred_at] at hd
  have := deep_depth hb hy e.2 f
  omega

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



end

-- source: Tile.Construction.Native.RegionShallow
section

set_option autoImplicit false

namespace Tile.Construction.Native.RegionShallow

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Tile3 SpatialOwner Model)

open Tile.Construction.Model.ServiceInstallLayout (destination)

open Tile.Construction.Passes.Tdn.KSep (Kind kinds kCells slotOK mem_kinds)

open Tile.Construction.Passes.Tdn.KPass (cAt consumerBase slot)

open Tile.Construction.Model.ServiceSeam (recvCell recvCell_injective guardCells cAt_consumer_coords cp_coords qGeo isGuard)

open Tile.Construction.Probe.ScheduleIdx (chainIdx IdxEntry)

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Intake.LaneExtra (keyPos)

section Boxes

open Tile.Construction.Probe.Word (val probeWord rowWord)

open Tile.Construction.Chain.RegionOwned (InLaneBox)

theorem qGeoBoxOK_true : qGeoBoxOK = true := by decide +kernel

end Boxes

end Tile.Construction.Native.RegionShallow



end

-- source: Tile.Construction.Chain.CrossStageDepth
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossStageDepth

open Tile.Construction.Native.RegionShallow (allK)

open Tile.Construction.Probe.ScheduleIdx (chainIdx IdxEntry)

open Tile.Construction.Prefix.Q6serGen (chainTmpl)

open Tile.Construction.Chain.RetentionHome (Site leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice)

open Tile.Construction.Intake.Lane (laneCell)

open Tile.Construction.Intake.LaneExtra (keyPos)

/-- Every side of an intake preserves the chain cell's z-coordinate. -/
theorem laneCell_z (n : ℕ) (e : Tile.ATAM.R5Service.Edge)
    (q : Tile.Geometry.Position 3) :
    laneCell n e q 2 = Tile.Construction.Model.Repr.halfScale n + q 2 := by
  obtain ⟨b, s⟩ := e
  fin_cases s <;>
    simp [laneCell, Tile.Construction.Intake.Lane.lanePt,
        Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Model.ServiceInstallLayout.rotSide, slice,
      Tile.Construction.Encoding.GridLayout.slice,
      Tile.Blocks.SliceEmbedding.plane2In3, Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Chain.CrossStageDepth



end

-- source: Tile.Construction.Chain.CrossSelectedDepth
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSelectedDepth

open Tile.Construction.Intake.Lane (lanePt)

open Tile.Construction.Native.RetentionNotch (depthOf)

open Tile.Construction.Model.ServiceInstallLayout (rotSide gX gY)

/-- The selected face is exactly 114 plus the lane's local y coordinate deep. -/
theorem selected_depth (n : ℕ) (s : Fin 4) (q : Tile.Geometry.Position 3) :
    depthOf (Tile.Construction.Model.Repr.halfScale n) s (lanePt n s q) = 114 + q 1 := by
  have hH := (Tile.Construction.Chain.RegionOwned.scale_facts n).1
  rw [hH]
  fin_cases s <;>
    simp [depthOf, lanePt, rotSide, gX, gY] <;> omega

end Tile.Construction.Chain.CrossSelectedDepth



end

-- source: Tile.Construction.Chain.CrossFinalZ
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalZ

open Tile.Construction.Chain.RetentionHome (Site leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice)

open Tile.Construction.Intake.Lane (laneCell)

open Tile.Construction.Intake.LaneExtra (keyPos)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)

open Tile.Construction.Chain.Templates (tdnCells)

/-- The three actual final TDN legs all have local height seven. -/
theorem final_site_z (n : ℕ) (s : Site) (i : ℤ)
    (u : Tile.Construction.Model.Scale.Pt)
    (hs : (s = .c0tdn ∧ i = 11) ∨
      (s = .c1tdn ∧ i = 8) ∨
      (s = .c3tdn ∧ i = 2)) :
    ((leg n s).place i u).2.2 = 7 + u.2.2 := by
  rw [Tile.Construction.Chain.RetentionHome.leg_place_z]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Tile.Construction.Chain.RetentionHome.leg]

end Tile.Construction.Chain.CrossFinalZ



end

-- source: Tile.Construction.Chain.CrossFinalX
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalX

open Tile.Construction.Chain.RetentionHome (Site leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice destination)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Intake.LaneExtra (keyPos)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)

open Tile.Construction.Chain.Templates (tdnCells)

/-- Exact tangential relation for a final TDN leg, in its own receiver face. -/
theorem final_local_x (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ)
    (u : Tile.Construction.Model.Scale.Pt) (q : Tile.Geometry.Position 3)
    (hs : (s = .c0tdn ∧ i = 11) ∨
      (s = .c1tdn ∧ i = 8) ∨
      (s = .c3tdn ∧ i = 2))
    (hcoord : Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) =
      lanePt n (Tile.Construction.Chain.RetentionCommit.face side s) q) :
    q 0 = u.1 := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases side <;>
    simp [Tile.Construction.Chain.RetentionCommit.face,
        Tile.Construction.Chain.RetentionCommit.faceIdx,
      Tile.Construction.Chain.RetentionCommit.recv, Tile.Construction.Chain.RetentionCommit.dirOf,
      Tile.Construction.Chain.RetentionHome.leg, Tile.Construction.Chain.RetentionHome.Leg.place,
      Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
          Tile.Construction.Intake.Lane.lanePt,
      Tile.Construction.Model.ServiceInstallLayout.rotSide,
          Tile.Construction.Model.ServiceInstallLayout.gX,
      Tile.Construction.Model.ServiceInstallLayout.gY, Tile.Construction.Model.Scale.px]
          at hcoord <;>
    omega

end Tile.Construction.Chain.CrossFinalX



end

-- source: Tile.Construction.Native.WritersFull
section

set_option autoImplicit false

namespace Tile.Construction.Native.WritersFull

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz Site leg PassTemplates)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Native.Writers (handOwn)

open Tile.Construction.Chain.Chain (cp)

open Tile.Construction.Model.ServiceSeam (qGeo isGuard cp_coords)

open Tile.Construction.Chain.RegionOwned (InLaneBox)

open Tile.Construction.Passes.Tdn.KSep (Kind kCells slotOK)

open Tile.Construction.Head.EvenTemplates (IsFinal tdnEven evenTemplates)

export Tile.Construction.Head.EvenTemplates (IsFinal tdnEven evenTemplates)

/-- `Lz n = r5C n + 2`. -/
theorem Lz_eq (n : ℕ) : Lz n = (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

/-- **Every odd Q6SER cell of a column `j < wordLengthR5 n` is in the lane box**
(`Tile.Construction.Native.RegionShallow.qGeoBoxOK`: `x ∈ [-98, 31]`, `y ∈ [-1, 25]`, `z ∈ [-18,
7]`). -/
theorem q6_box (n : ℕ) {j g : ℕ} (hj : j < Tile.Construction.Model.Scale.wordLengthR5 n)
    (hg : g < 7)
    {q : ℤ × ℤ × ℤ} (hq : q ∈ qGeo true g) :
    InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n) 0 (cp (j : ℤ) q) := by
  have hbox := Tile.Construction.Native.RegionShallow.qGeoBoxOK_true
  simp only [Tile.Construction.Native.RegionShallow.qGeoBoxOK, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hbox
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hbox g hg q hq
  obtain ⟨c0, c1, c2⟩ := cp_coords (j : ℤ) q
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two n
  have hh := (Tile.Construction.Chain.RegionOwned.scale_facts n).2.2.2
  refine ⟨Tile.Construction.Model.PayloadScale.r5C_le_Lz n, by simpa using hh, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
  · rw [c0]; omega
  · rw [c0]; omega
  · rw [c1]; omega
  · rw [c1]; omega
  · rw [c2]; omega
  · rw [c2]; omega

/-- Off the lane's own face, every lane-box cell at chain height `≤ 8` is at
receiver depth `≥ 123`. -/
theorem offFace_depth {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : q 1 ≤ 8)
    (s f : Fin 4) (hne : f ≠ s) :
    123 ≤ Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n)
        f (lanePt n s q) := by
  obtain ⟨hH, hgap, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  have := hb.hC; have := hb.x_lo; have := hb.x_hi; have := hb.y_lo
  rw [hH]
  fin_cases s <;> fin_cases f <;>
    simp [Tile.Construction.Native.RetentionNotch.depthOf, Tile.Construction.Intake.Lane.lanePt,
        rotSide, gX, gY] at hne ⊢ <;>
    omega

theorem face_of_vec_eq (f g : Fin 4)
    (h : Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Chain.RetentionCommit.dirOf
        f) =
      Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Chain.RetentionCommit.dirOf g)) :
          f = g := by
  fin_cases f <;> fin_cases g <;>
    simp [Tile.Construction.Chain.RetentionCommit.dirOf, Tile.Construction.Chain.RetentionHome.vec]
        at h ⊢

/-- **A shallow crossing of a lane cell is a final TDN cell in the consumer
frame** (any templates): if the lane cell `q` of edge `e` (lane box, chain
height in `[-1, 8]`) is a crossing cell of `b`, then `b = e.1` and the crossing
is a final-pass template cell `u` with `u = (q.x, q.y + 17, q.z - 7)`. -/
theorem shallow_final {n C K : ℕ} {tpl : PassTemplates n} {q : Position 3}
    (hb : InLaneBox n C K q) (hylo : -1 ≤ q 1) (hyhi : q 1 ≤ 8) (e : Edge) (b : Macro)
    (hc : laneCell n e q ∈ crossCells n tpl b) :
    b = e.1 ∧ ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧ u ∈ tpl.cells s i ∧ IsFinal s i ∧
      u.1 = q 0 ∧ u.2.1 = q 1 + 17 ∧ q 2 = 7 + u.2.2 := by
  have hsrc : b = e.1 := by
    obtain ⟨f, hblk, hd⟩ := Tile.Construction.Model.ServiceModel.transit_depth_le hc.1
    have hhome := Tile.Construction.Chain.RegionOwned.deep_home hb e
    rw [hhome] at hblk
    have hd' := hd
    rw [← hblk] at hd'
    unfold Tile.Construction.Intake.Lane.laneCell at hd'
    rw [Tile.Construction.Model.ServiceModel.centred_at] at hd'
    have hf : f = e.2 := by
      by_contra hne
      have := offFace_depth hb hyhi e.2 f hne
      omega
    rw [hf, embed_destination e] at hblk
    exact (embed_injective (add_right_cancel hblk)).symm
  refine ⟨hsrc, ?_⟩
  subst hsrc
  obtain ⟨side, s, i, hlo, hhi, u, hu, hp⟩ := hc.1.1
  have hne := hc.1.2
  have hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) := by
    intro hin
    apply hne
    rw [hp, Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
  have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n side s i u hlo hhi
      (tpl.box s i u hu) hout
  have hsrcblk : blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
      slice.embed e.1 + Tile.Construction.Chain.RetentionHome.vec
          (Tile.Construction.Chain.RetentionCommit.dirOf
        (Tile.Construction.Chain.RetentionCommit.face side s)) := by
    rw [hp, Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n (slice.embed e.1)
          (Tile.Construction.Chain.RetentionCommit.face side s)]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
          (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)
  rw [Tile.Construction.Chain.RegionOwned.deep_home hb e, embed_destination e] at hsrcblk
  have hf : Tile.Construction.Chain.RetentionCommit.face side s = e.2 :=
    (face_of_vec_eq e.2 _ (add_left_cancel hsrcblk)).symm
  have hcoordE : Tile.Construction.Chain.RetentionCommit.recv
      (Tile.Construction.Model.Scale.scaleR5 n) e.2
      (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) = lanePt n e.2 q := by
    have h := hp
    unfold Tile.Construction.Intake.Lane.laneCell at h
    rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n (slice.embed e.1)
          (Tile.Construction.Chain.RetentionCommit.face side s), hf,
      ← embed_destination e] at h
    have h' := congrArg (Tile.Construction.Model.ServiceModel.centred n
        (slice.embed (destination e))) h
    simpa only [Tile.Construction.Model.ServiceModel.centred_at] using h'.symm
  have hcoordF : Tile.Construction.Chain.RetentionCommit.recv
      (Tile.Construction.Model.Scale.scaleR5 n) (Tile.Construction.Chain.RetentionCommit.face side
      s)
      (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) =
      lanePt n (Tile.Construction.Chain.RetentionCommit.face side s) q := by
    rw [hf]; exact hcoordE
  have hd : 113 ≤ Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale n) (Tile.Construction.Chain.RetentionCommit.face side
      s)
      (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
          (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side)) := by
    rw [hf, hcoordE, Tile.Construction.Chain.CrossSelectedDepth.selected_depth]
    omega
  obtain ⟨hsite, hdepth, -⟩ :=
    Tile.Construction.Native.RetentionNotch.notch_is_tdn12 n side s i u hlo hhi (tpl.box s i u hu)
        hout hd
  rw [hf, hcoordE, Tile.Construction.Chain.CrossSelectedDepth.selected_depth] at hdepth
  have hx := Tile.Construction.Chain.CrossFinalX.final_local_x n side s i u q hsite hcoordF
  have hz := congrFun hp 2
  have hslic : (slice.embed e.1) 2 = 0 := rfl
  rw [Tile.Construction.Chain.CrossStageDepth.laneCell_z,
      Tile.Construction.Chain.RetentionHome.place_z, hslic, mul_zero, zero_add,
    Tile.Construction.Chain.CrossFinalZ.final_site_z n s i u hsite] at hz
  exact ⟨side, s, i, u, hlo, hhi, hu, hsite, hx.symm, by omega, by omega⟩

section Shape

open Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Chain.TdnBox

/-- **An even TDN cell is an even piece cell at an admissible slot**, in the
leg-local frame (the parity-retaining form of
`Tile.Construction.Chain.CrossTdnPhysicalShape.tdnCells_physical_shape`; from
`Tile.Construction.Passes.Tdn.Chain.fullCells_kind`). -/
theorem tdnEven_shape (n : ℕ) {v : Pt} (hv : v ∈ tdnEven n) :
    ∃ (m k : ℕ) (κ : Kind) (c : ℤ × ℤ × ℤ), (m : ℤ) + 1 = Lz n ∧ c ∈ kCells false κ ∧
      slotOK m k κ ∧ v = (c.1 - 32 * (k : ℤ) + 32 * (m : ℤ), c.2.1, c.2.2) := by
  obtain ⟨b, w, u, hw, q, hq, rfl⟩ := hv
  obtain ⟨κ, k, c, hc, ⟨hk, -⟩, rfl⟩ := Tile.Construction.Passes.Tdn.Chain.fullCells_kind hq
  exact ⟨w.length, k, κ, c, hw, hc, hk, legLocal_cAt_slot w u c k⟩

end Shape

/-- **(b) No even crossing cell is a `q6Lane` cell**: a deep one by depth, a
shallow one by `shallow_final`, `tdnEven_shape` and the static seam
(`seam_static_guards`, even TDN against odd Q6SER meets only at guards). -/
theorem q6_not_cross_proof (n : ℕ) {b c : Macro} {p : Cell}
    (hp : p ∈ crossCells n (evenTemplates n) b) (hq : p ∈ q6Lane n c) : False := by
  obtain ⟨e, -, j, hj, g, hg, q, hq6, hguard, rfl, -⟩ := hq
  have hbox := q6_box n hj hg hq6
  obtain ⟨c0, c1, c2⟩ := cp_coords (j : ℤ) q
  have hqy := Tile.Construction.Model.ServiceSeam.qGeo_low true hg hq6
  by_cases hy : 9 ≤ (cp (j : ℤ) q) 1
  · exact Tile.Construction.Chain.RegionOwned.deep_not_cross hbox hy e _ b hp
  · obtain ⟨-, side, s, i, u, hlo, hhi, hu, hfin, hx, hyu, hz⟩ :=
      shallow_final hbox (by rw [c1]; exact hqy) (by omega) e b hp
    obtain ⟨m, k, κ, c', hm, hc', hk, rfl⟩ := tdnEven_shape n (hu.2 hfin)
    obtain ⟨a0, a1, a2⟩ := Tile.Construction.Model.ServiceSeam.cAt_consumer_coords m k c'
    have heq :
        Tile.Construction.Passes.Tdn.KPass.cAt (Tile.Construction.Passes.Tdn.KPass.consumerBase m)
        (Tile.Construction.Passes.Tdn.KPass.slot c' k) = cp (j : ℤ) q := by
      apply Tile.Construction.Passes.Tdn.KPass.pos_ext
      · rw [a0]; simp only at hx; omega
      · rw [a1]; simp only at hyu; omega
      · rw [a2]; simp only at hz; omega
    have hL := Lz_eq n
    have hjm : j ≤ m := by
      have : (j : ℤ) < Lz n := by unfold Lz; exact_mod_cast hj
      omega
    have hg' := Tile.Construction.Model.ServiceSeam.seam_static_guards false κ hc' m k hk hg hq6 j
        hjm heq
    have : isGuard q = true := by rcases hg' with rfl | rfl <;> decide
    rw [hguard] at this
    exact Bool.false_ne_true this

end Tile.Construction.Native.WritersFull



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Native in
open Tile.Construction.Native.WritersFull in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3) in
open Tile.Construction.Probe.CrossBlock in
open Tile.Construction.Model.ServiceInstallLayout in
open Tile.Construction.Model.ServiceModel in
open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_) in
open Tile.Construction.Model.Scale (Pt) in
open Tile.Construction.Chain.RetentionHome (Lz hz Site leg PassTemplates) in
open Tile.Construction.Intake.Lane (laneCell lanePt) in
open Tile.Construction.Native.Writers (handOwn) in
open Tile.Construction.Chain.Chain (cp) in
open Tile.Construction.Model.ServiceSeam (qGeo isGuard) in
open Tile.Construction.Chain.RegionOwned (InLaneBox) in
open Tile.Construction.Passes.Tdn.KSep (Kind kCells slotOK) in
open Tile.Construction.Head.EvenTemplates (IsFinal tdnEven evenTemplates) in
open Tile.Construction.Passes.Tdn.KPass in
open Tile.Construction.Passes.Tdn.KTables in
open Tile.Construction.Chain.TdnBox in
theorem solution :
    ∀ (n : ℕ) {b c : Macro} {p : Cell}
    (hp : p ∈ crossCells n (evenTemplates n) b) (hq : p ∈ q6Lane n c),
    False :=
  @Tile.Construction.Native.WritersFull.q6_not_cross_proof
end
