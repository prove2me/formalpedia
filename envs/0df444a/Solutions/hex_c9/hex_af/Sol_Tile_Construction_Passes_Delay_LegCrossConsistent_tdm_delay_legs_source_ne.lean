-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_delay_legs_source_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:30:34.684894+00:00
-- url     : https://prove2.me/submissions/69dc29f8-6454-420f-b58b-60a8c1362c3a

import Definitions.hex_81.hex_13.Def_Tile_Construction_Passes_Delay_LegCrossConsistent_grp
import Theorems.hex_63.hex_72.Thm_Tile_Construction_Passes_Delay_CrossConsistent_repaired_new_slices
import Theorems.hex_bb.hex_d3.Thm_Tile_Construction_Passes_Delay_LegCrossConsistent_delay_station_native
import Theorems.hex_f1.hex_48.Thm_Tile_Construction_Passes_Delay_Cube_delay_moves_box
import Theorems.hex_69.hex_80.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_std_piece_box
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Definitions.hex_2d.hex_36.Def_Tile_Construction_Transport_PieceBoxStations
import Theorems.hex_79.hex_05.Thm_Tile_Construction_Travel_AdjacentConsistent_travel_RS

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.Transducer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Transducer

theorem length_delayRow (m : ℕ) (w : List Bool) (hm : m ≤ w.length) :
    (delayRow m w).length = w.length := by
  simp [delayRow, List.length_take]; omega

theorem dropLast_take (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    (w.take k).dropLast = w.take (k - 1) := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1; omega

/-- The row that the pass of output `m` reads, with its last bit removed. -/
theorem dropLast_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    (delayRow m w).dropLast = List.replicate m false ++ w.take (w.length - 1 - m) := by
  unfold delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.dropLast_append_of_ne_nil hne, dropLast_take _ _ (by omega)]
  congr 2; omega

/-- One output pass takes the row of output `m` to the row of output `m + 1`. -/
theorem shift_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    shift (delayRow m w) = delayRow (m + 1) w := by
  unfold shift
  rw [dropLast_delayRow m w hm]
  simp [delayRow, List.replicate_succ]
  omega

/-- Output `m` deposits the input bit `w[L−1−m]`: the column is the word reversed. -/
theorem fallen_bit (w : List Bool) (m : ℕ) (hm : m < w.length) :
    fallen (delayRow m w) = w[w.length - 1 - m]? := by
  unfold fallen delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_getElem?, List.length_take,
    List.getElem?_take]
  rw [if_pos (by omega)]
  congr 1; omega

/-- **Fact 2 (final key).**  If the header bit is `1`, the final test on the row of output
`m < L` fires exactly at `m = L − 1`; no earlier output pass can be final.  The only bit that can
stand before an all-zero prefix at the last station is the header. -/
theorem final_iff (w : List Bool) (hw : w.head? = some true) (m : ℕ) (hm : m < w.length) :
    finalTest (delayRow m w) = true ↔ m = w.length - 1 := by
  unfold finalTest
  rw [dropLast_delayRow m w hm]
  simp only [List.all_append, List.all_replicate, Bool.not_false, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨_, h⟩
    by_contra hne
    obtain ⟨b, w', rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hm
      | cons b w' => exact ⟨b, w', rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    have hk : (true :: w').length - 1 - m = (w'.length - m - 1) + 1 := by
      simp only [List.length_cons] at hne hm ⊢; omega
    have := h true (by rw [hk, List.take_succ_cons]; simp)
    simp at this
  · intro h
    refine ⟨by cases m <;> simp, ?_⟩
    have : w.length - 1 - m = 0 := by omega
    simp [this]

end Tile.Construction.Passes.Delay.Transducer



end

-- source: Tile.Construction.Passes.Delay.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Word

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Transducer

theorem run_length : ∀ (s : DState) (w : List Bool),
    (run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp [run, run_length (delta s b).2 w]

theorem delta_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) (b : Bool) : delta s b = (b, s) := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase => rfl
  | output phase first held seen => simp [idlePhase] at h

theorem run_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : ∀ w, run s w = (w, s)
  | [] => rfl
  | b :: w => by
      simp [run, delta_idle_info s ph h b, run_idle_info s ph h w]

theorem idle_key (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : keyOf s = .idle ph := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase =>
      simp only [idlePhase, Option.some.injEq] at h
      subst ph
      rfl
  | output phase first held seen => simp [idlePhase] at h

theorem delta_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen read : Bool) :
    delta (mkOutput phase h first held seen) read =
      (held, mkOutput phase h first read (seen || held)) := by
  simp [mkOutput, delta]

theorem any_cons_dropLast (held b : Bool) (w : List Bool) :
    (held :: b :: w).dropLast.any id =
      (held || (b :: w).dropLast.any id) := by
  simp [List.dropLast_cons_cons]

/-- The source output state writes its held bit and retains the last read bit.
This is the word-level fact consumed by the DELAY stage. -/
theorem run_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) : ∀ w,
    (run (mkOutput phase h first held seen) w).1 = (held :: w).dropLast ∧
    (run (mkOutput phase h first held seen) w).2 =
      mkOutput phase h first (lastOr held w)
        (seen || (held :: w).dropLast.any id)
  | [] => by simp [run, lastOr]
  | b :: w => by
      have ih := run_output phase h first b (seen || held) w
      simp [run, delta_output phase h first held seen b,
        ih.1, ih.2, lastOr, any_cons_dropLast, Bool.or_assoc]

theorem not_all_not (l : List Bool) : (!(l.all fun b => !b)) = l.any id := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

theorem lastOr_fallen (held : Bool) (u : List Bool) (hu : u ≠ []) :
    fallen u = some (lastOr held u) := by
  induction u generalizing held with
  | nil => exact absurd rfl hu
  | cons b u ih =>
      cases u with
      | nil => rfl
      | cons c u =>
          unfold fallen at ih ⊢
          rw [List.getLast?_cons_cons, ih b (by simp)]
          rfl

/-- An output pass started with no held/seen bit is exactly the source
delay-by-one transducer. -/
theorem run_outStart (phase : Fin 32) (h : outputPhase phase = true)
    (first : Bool) (u : List Bool) (hu : u ≠ []) :
    (run (mkOutput phase h first false false) u).1 = shift u ∧
    (run (mkOutput phase h first false false) u).2 =
      mkOutput phase h first (lastOr false u) (!finalTest u) := by
  obtain ⟨hout, hend⟩ := run_output phase h first false false u
  obtain ⟨b, v, rfl⟩ : ∃ b v, u = b :: v := by
    cases u with
    | nil => exact absurd rfl hu
    | cons b v => exact ⟨b, v, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [shift] using hout
  · rw [hend]
    simp [finalTest, not_all_not]

theorem stageRow_length (w : List Bool) : ∀ g,
    (stageRow w g).length = w.length
  | 0 => rfl
  | g + 1 => by simp [stageRow, run_length, stageRow_length w g]

theorem phase_table :
    ∀ r < 32, (phasePass (outsBefore r) = r ↔ isOutPhase r = true) := by decide

/-- Pass `g` is an output pass exactly when its phase is an output phase. -/
theorem outsBefore_add (g : ℕ) : outsBefore (g + 32) = outsBefore g + 17 := by
  unfold outsBefore; omega

theorem phasePass_add (m : ℕ) : phasePass (m + 17) = phasePass m + 32 := by
  unfold phasePass; omega

/-- The phase schedule is periodic: 32 passes carry 17 outputs. -/
theorem phasePass_outsBefore_shift (r q : ℕ) :
    phasePass (outsBefore (r + 32 * q)) = phasePass (outsBefore r) + 32 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show r + 32 * (q + 1) = (r + 32 * q) + 32 by ring, outsBefore_add, phasePass_add, ih]
      ring

theorem output_iff (g : ℕ) : phasePass (outsBefore g) = g ↔ isOutPhase (g % 32) = true := by
  rw [← phase_table (g % 32) (Nat.mod_lt _ (by omega))]
  have key := phasePass_outsBefore_shift (g % 32) (g / 32)
  rw [Nat.mod_add_div] at key
  rw [key]
  have := Nat.mod_add_div g 32
  constructor <;> intro h <;> omega

theorem outsBefore_ge (g : ℕ) : g ≤ phasePass (outsBefore g) := by
  unfold phasePass outsBefore; omega

theorem outsBefore_succ_out (g : ℕ) (h : phasePass (outsBefore g) = g) :
    outsBefore (g + 1) = outsBefore g + 1 := by
  unfold phasePass outsBefore at *; omega

theorem outsBefore_succ_idle (g : ℕ) (h : phasePass (outsBefore g) ≠ g) :
    outsBefore (g + 1) = outsBefore g := by
  have := outsBefore_ge g
  unfold phasePass outsBefore at *; omega

theorem outsBefore_phasePass (m : ℕ) : outsBefore (phasePass m) = m := by
  unfold phasePass outsBefore; omega

theorem startOK_all : ∀ r < 32, 0 < r → startOK r = true := by decide

theorem start_table :
    ∀ r < 32, 0 < r →
      (isOutPhase r = true →
        startOf r false = outState r false false false ∧
        outInfo (outState r false false false) = some (r, false, false, false)) ∧
      (isOutPhase r = false → idlePhase (startOf r false) = some r) := by
  intro r hr hpos
  have h := startOK_all r hr hpos
  unfold startOK at h
  constructor
  · intro ho
    simpa [ho] using h
  · intro ho
    simpa [ho] using h

theorem initial_table :
    initial = outState 0 true false false ∧
    outInfo (outState 0 true false false) = some (0, true, false, false) ∧
    isOutPhase 0 = true := by decide

theorem start_table_zero :
    startOf 0 false = outState 0 false false false ∧
    outInfo (outState 0 false false false) = some (0, false, false, false) := by decide

/-- The start state of an output pass. -/
theorem passStart_out (g : ℕ) (h : isOutPhase (g % 32) = true) :
    passStart g = outState (g % 32) (decide (g = 0)) false false ∧
    outInfo (outState (g % 32) (decide (g = 0)) false false) =
      some (g % 32, decide (g = 0), false, false) := by
  unfold passStart
  by_cases hg : g = 0
  · subst hg
    rw [if_pos rfl]
    exact ⟨initial_table.1, initial_table.2.1⟩
  · have hgb : decide (g = 0) = false := decide_eq_false hg
    rw [if_neg hg, hgb]
    by_cases hr : g % 32 = 0
    · rw [hr]; exact start_table_zero
    · exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).1 h

/-- The start state of an idle pass. -/
theorem passStart_idle (g : ℕ) (h : isOutPhase (g % 32) = false) :
    idlePhase (passStart g) = some (g % 32) := by
  unfold passStart
  have hr : g % 32 ≠ 0 := by
    intro h0; rw [h0] at h; exact absurd h (by decide)
  have hg : g ≠ 0 := by intro h0; subst h0; exact hr rfl
  rw [if_neg hg]
  exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).2 h

theorem outState_eq (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) :
    outState phase.val first held seen = mkOutput phase h first held seen := by
  simp [outState, phase.isLt, h]

theorem delayRow_ne_nil (w : List Bool) (m : ℕ) (hm : m < w.length) :
    delayRow m w ≠ [] := by
  intro he
  have hlen := congrArg List.length he
  rw [length_delayRow m w (by omega), List.length_nil] at hlen
  omega

/-- Before pass `g`, the semantic control has applied precisely the output
passes preceding `g`. -/
theorem stageRow_eq (w : List Bool) :
    ∀ g, outsBefore g ≤ w.length → stageRow w g = delayRow (outsBefore g) w := by
  intro g
  induction g with
  | zero => intro _; simp [stageRow, outsBefore, delayRow]
  | succ g ih =>
      intro hle
      by_cases hout : phasePass (outsBefore g) = g
      · have hs := outsBefore_succ_out g hout
        have hlt : outsBefore g < w.length := by omega
        have hphase := (output_iff g).1 hout
        obtain ⟨hstart, _⟩ := passStart_out g hphase
        let phase : Fin 32 := ⟨g % 32, Nat.mod_lt _ (by omega)⟩
        have ho : outputPhase phase = true := by
          simpa [isOutPhase, phase.isLt, phase] using hphase
        simp only [stageRow]
        rw [ih (by omega), hstart, outState_eq phase ho,
          (run_outStart phase ho (decide (g = 0)) _ (delayRow_ne_nil w _ hlt)).1,
          hs, shift_delayRow _ _ hlt]
      · have hs := outsBefore_succ_idle g hout
        have hphase : isOutPhase (g % 32) = false := by
          cases hh : isOutPhase (g % 32)
          · rfl
          · exact absurd ((output_iff g).2 hh) hout
        simp only [stageRow]
        rw [ih (by omega), run_idle_info _ _ (passStart_idle g hphase), hs]

/-- **The keys of the DELAY stage.**  For a word with header `1` and length
`L ≥ 2`: output `m < L` happens at pass `p_m` and exposes the deposit key of
the bit `w[L-1-m]`, first exactly at `m = 0`, final exactly at `m = L - 1`;
every other pass up to `p_{L-1}` is idle. -/
theorem stage_keys (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ m < w.length, passKey w (phasePass m) =
      .deposit (phasePass m % 32) ((w[w.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = w.length - 1))) ∧
    (∀ g ≤ phasePass (w.length - 1), phasePass (outsBefore g) ≠ g →
      passKey w g = .idle (g % 32)) := by
  constructor
  · intro m hm
    have hob := outsBefore_phasePass m
    have hphase := (output_iff (phasePass m)).1 (by rw [hob])
    obtain ⟨hstart, _⟩ := passStart_out _ hphase
    have hrow := stageRow_eq w (phasePass m) (by rw [hob]; omega)
    rw [hob] at hrow
    have hne := delayRow_ne_nil w m hm
    let phase : Fin 32 := ⟨phasePass m % 32, Nat.mod_lt _ (by omega)⟩
    have ho : outputPhase phase = true := by
      simpa [isOutPhase, phase.isLt, phase] using hphase
    unfold passKey
    rw [hrow, hstart, outState_eq phase ho,
      (run_outStart phase ho (decide (phasePass m = 0)) _ hne).2]
    have hfall := lastOr_fallen false _ hne
    rw [fallen_bit w m hm] at hfall
    have hlast : lastOr false (delayRow m w) = (w[w.length - 1 - m]?).getD false := by
      rw [hfall]; rfl
    have hzero : decide (phasePass m = 0) = decide (m = 0) :=
      decide_eq_decide.mpr (by unfold phasePass; constructor <;> intro h <;> omega)
    rw [hlast, hzero]
    simp only [keyOf]
    by_cases hfin : m = w.length - 1
    · have hft : finalTest (delayRow m w) = true := (final_iff w hw m hm).2 hfin
      have hhead : (w[w.length - 1 - m]?).getD false = true := by
        have : w.length - 1 - m = 0 := by omega
        rw [this, ← List.head?_eq_getElem?, hw]; rfl
      have hm0 : decide (m = 0) = false := decide_eq_false (by omega)
      have hd : decide (m = w.length - 1) = true := decide_eq_true hfin
      simp [mkOutput, phase, hft, hhead, hm0, hd]
    · have hft : finalTest (delayRow m w) = false := by
        cases h : finalTest (delayRow m w)
        · rfl
        · exact absurd ((final_iff w hw m hm).1 h) hfin
      have hd : decide (m = w.length - 1) = false := decide_eq_false hfin
      simp [mkOutput, phase, phasePass, hft, hd]
      intro hm0
      subst m
      decide
  · intro g _ hout
    have hphase : isOutPhase (g % 32) = false := by
      cases h : isOutPhase (g % 32)
      · rfl
      · exact absurd ((output_iff g).2 h) hout
    have hidle := passStart_idle g hphase
    unfold passKey
    rw [run_idle_info _ _ hidle]
    exact idle_key _ _ hidle

end Tile.Construction.Passes.Delay.Word



end

-- source: Tile.Construction.Passes.Tdm.ForkFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ForkFamily

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.North

theorem incomingDir_eq_xm : incomingDir = xm := by decide

end Tile.Construction.Passes.Tdm.ForkFamily



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem toward_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward (shiftX d a) (shiftX d b) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.toward, shiftX, hp, hm]
  rfl

theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

/-- A lower-route tile depends on the semantic path index, never its column. -/
theorem lowerTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) (i : Fin (lowerPoints x 0 first).length) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first x 0 i =
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first 31 0
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (lowerPoints x 0 first) (x,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩)) i = _
  have h := serialTile_shiftX (x - 31) (lowerPoints 31 0 first) (31,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem shiftX_injective (d : Int) : Function.Injective (shiftX d) := by
  intro a b h
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byCoord, bz⟩
  simp only [shiftX, Prod.mk.injEq] at h ⊢
  omega

theorem cleanAfter_shiftX (d : Int) (previous : Pt) (xs : List Pt) :
    cleanAfter (shiftX d previous) (xs.map (shiftX d)) =
      (cleanAfter previous xs).map (shiftX d) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons q rest ih =>
      by_cases h : q = previous
      · subst q
        simp [cleanAfter, ih]
      · have h' : shiftX d q ≠ shiftX d previous :=
          fun eq => h ((shiftX_injective d) eq)
        simp [cleanAfter, h, h', ih]

theorem cleanCorners_shiftX (d : Int) (xs : List Pt) :
    cleanCorners (xs.map (shiftX d)) =
      (cleanCorners xs).map (shiftX d) := by
  cases xs with
  | nil => rfl
  | cons q rest => simp [cleanCorners, cleanAfter_shiftX]

theorem tailPoints_shiftX (x d : Int) (fromZ1 : Bool) :
    tailPoints (x + d) 0 fromZ1 =
      (tailPoints x 0 fromZ1).map (shiftX d) := by
  have hc :
      ([(x+d,2,if fromZ1 then 1 else 0), (x+d,2,5),
        (x+d+1,2,5), (x+d+1,8,5)] : List Pt) =
      ([(x,2,if fromZ1 then 1 else 0), (x,2,5),
        (x+1,2,5), (x+1,8,5)] : List Pt).map (shiftX d) := by
    cases fromZ1 <;> simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  simp only [zero_add]
  rw [hc, polyline_shiftX]

theorem excursionCorners_shiftX (x d v : Int)
    (bit first final : Bool) :
    excursionCorners (x + d) 0 v bit first final =
      (excursionCorners x 0 v bit first final).map (shiftX d) := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, shiftX, add_assoc, add_comm, add_left_comm] <;>
    omega

theorem excursionPoints_shiftX (x d : Int) (phase : Nat)
    (bit first final : Bool) :
    excursionPoints (x + d) 0 phase bit first final =
      (excursionPoints x 0 phase bit first final).map (shiftX d) := by
  unfold excursionPoints
  rw [excursionCorners_shiftX, cleanCorners_shiftX, polyline_shiftX]

theorem prefixPoints_shiftX (x d : Int) (k : DKey) :
    prefixPoints (x + d) 0 k =
      (prefixPoints x 0 k).map (shiftX d) := by
  cases k with
  | idle phase => simpa [prefixPoints] using tailPoints_shiftX x d false
  | deposit phase bit first final =>
      cases final <;>
        simp [prefixPoints, excursionPoints_shiftX, tailPoints_shiftX,
          List.map_append, List.map_drop]
  | dormant => rfl

theorem prefixPoints_length (x : Int) (k : DKey) :
    (prefixPoints x 0 k).length = (prefixPoints 31 0 k).length := by
  have h := congrArg List.length (prefixPoints_shiftX 31 (x - 31) k)
  simpa using h

theorem prefixTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) (i : Fin (prefixPoints x 0 k).length) :
    prefixTile μ p k x 0 i =
      prefixTile μ p k 31 0
        ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩ := by
  have hp := prefixPoints_shiftX 31 (x - 31) k
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (prefixPoints x 0 k) (x,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k) i = _
  have h := serialTile_shiftX (x - 31) (prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k)
    ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.SegmentGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

theorem segmentPiece_positions (μ : Mode) (p : Parity) (k : DKey) (first : Bool) :
    (segmentPiece μ p k first 31 0).map Prod.fst = segmentPositions first := by
  simp [segmentPiece,lowerPiece,westPiece,segmentPositions,lowerPosition,
    List.map_map,Function.comp_def]

end Tile.Construction.Passes.Delay.SegmentGeometry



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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

theorem prefixPiece_positions (μ : Mode) (p : Parity) (k : DKey) :
    (prefixPiece μ p k 31 0).map Prod.fst = serialPrefixPositions k := by
  simp [prefixPiece,serialPrefixPositions,pointPosition,List.map_map,Function.comp_def]

theorem headPiece_positions (μ : Mode) (p : Parity) (k : DKey)
    (next : Tile.Construction.Passes.Delay.Core.Label) :
    (headPiece μ p k next (-1) 0).map Prod.fst = headGeom := by
  simp [headPiece,headGeom,pointPosition,List.map_map,Function.comp_def]

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

theorem tail_geom : tailC.Nodup ∧ (∀ c ∈ tailC, 0 ≤ c.1 ∧ c.1 ≤ 1) ∧
    ((0, 2, 0) : Pt) ∉ tailC ∧ ((0, 8, 6) : Pt) ∉ tailC ∧ ∀ c ∈ segC .first, c ∉ tailC := by
  decide

theorem seg_geom (ph : Phase) : (segC ph).Nodup ∧
    (∀ c ∈ segC ph, -32 ≤ c.1 ∧ c.1 ≤ 1 ∧ (c.1 ≤ -30 → c.2 = (8, 5)) ∧
      (0 ≤ c.1 → c.2 ≠ (8, 5))) ∧
    ((0, 8, 6) : Pt) ∉ segC ph ∧ ((0, 2, 0) : Pt) ∉ segC ph := by
  cases ph <;> decide +kernel

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -2 ≤ c.1 ∧ c.1 ≤ 2 ∧ c.2 ≠ (8, 5)) ∧
    ((0, 8, 4) : Pt) ∉ headC := by
  decide

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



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

theorem readerTile_eqT (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Travel.TrvReader.readerTile p s b r =
      relabel (spellT p s b) (readerTileL b (roleL r)) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Travel.TrvReader.readerTile, readerTileL, relabel, roleL] <;>
    split_ifs <;> rfl

theorem readerPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvReader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellT p s b)) := by
  simp only [Tile.Construction.Travel.TrvReader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eqT]
  cases b <;> rfl

theorem relabel_tile2T (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) =
      Tile.Construction.Travel.TrvStore.tile2 d₁ (g g₁) d₂ (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Travel.TrvStore.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStore.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  cases p <;>
  simp [Tile.Construction.Travel.TrvStore.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Travel.TrvStore.startTile, startTileL,
    Tile.Construction.Travel.TrvStore.startSecondTile, startSecondTileL,
    Tile.Construction.Travel.TrvStore.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Travel.TrvStore.northCornerTile, northCornerTileL,
    Tile.Construction.Travel.TrvStore.northRunTile, northRunTileL,
    Tile.Construction.Travel.TrvStore.evenTerminal, evenTerminalL,
    Tile.Construction.Travel.TrvStore.oddTerminal, oddTerminalL,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX,
    relabel_tile2T, spellT, spellW, baseT, baseT.storeEdgeT, Function.comp_def]

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem northShift_eqT : Tile.Construction.Travel.TrvStation.northShift =
    Tile.Construction.Passes.Lift.Lft1Station.northShift := rfl

theorem sourceStoreY_eqT : Tile.Construction.Travel.TrvStore.sourceStoreY =
    Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY := rfl

theorem storeX_eqT : Tile.Construction.Travel.TrvStore.storeX =
    Tile.Construction.Passes.Lift.Lft1Store.storeX := rfl

theorem changedStoreTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Travel.TrvStation.changedStoreTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Travel.TrvStation.changedStoreTile,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX]
  split_ifs <;> rfl

theorem storeBridge_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.storeBridge p s b =
      relabelMove (spellT p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Travel.TrvStation.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2T, Tile.Construction.Travel.TrvStore.storeX,
    Tile.Construction.Passes.Lift.Lft1Store.storeX]
  rfl

theorem nativeStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeStorePiece, rawStorePiece_eqT, nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [relabelMove, storeX_eqT, sourceStoreY_eqT, northShift_eqT]
  split_ifs with h <;>
    simp_all [relabelMove, changedStoreTile_eqT, storeBridge_eqT]

/-- The TRAVEL return path, re-indexed over the LIFT_1 return geometry.  This
is a definitional restatement: the TRAVEL and LIFT_1 return helpers have the
same bodies over the same `Tile.Construction.Passes.Delay.Return` list. -/
theorem nativeReturnPath_liftForm (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (List.finRange
          (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length).flatMap
        fun i =>
          let q := Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i
          let translated :=
            (Tile.Construction.Travel.TrvStation.northShift
                (Tile.Construction.Travel.TrvStore.sourceStoreY (written s b))
                (pos q.1 q.2.1 q.2.2),
              trvChangedReturnTileL p s b i)
          if Tile.Construction.Passes.Lift.Lft1Station.crossesDown p (written s b) i then
            [translated, Tile.Construction.Travel.TrvStation.returnBridge p s b]
          else [translated] := rfl

theorem nativeReturnPath_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [nativeReturnPath_liftForm, nativeReturnPathL, List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellT p s b) (changedReturnTileL p (written s b) i) =
      trvChangedReturnTileL p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL, trvChangedReturnTileL]
    split_ifs <;> rfl
  simp only [northShift_eqT, sourceStoreY_eqT]
  split_ifs with h
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Travel.TrvStation.returnBridge, relabel_tile2T,
      spellT, spellW, baseT]
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedLoTileL q t) =
      Tile.Construction.Travel.TrvStation.changedLoTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Travel.TrvStation.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eqT (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Travel.TrvReturn.oddLoTail p s b
      else Tile.Construction.Travel.TrvReturn.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellT p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Travel.TrvReturn.oddLoTail, oddLoTailL,
      Tile.Construction.Travel.TrvReturn.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2T, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeReturnPiece, nativeReturnPieceL, List.map_append,
    nativeReturnPath_eqT, loTail_eqT, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eqT]

/-- **The source TRAVEL station is the unsheared LIFT_1 local station**:
`Tile.Construction.Travel.TrvStation.stationPiece p s b` is
`Tile.Construction.Passes.Lift.Lift1J.stationPieceL` of shape `(p, b, written s b)` spelled in the
TRAVEL context `(p, s, b)`. -/
theorem stationPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.stationPiece, stationPieceL,
    Tile.Construction.Travel.TrvStation.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eqT, nativeStorePiece_eqT, nativeReturnPiece_eqT]
  congr 1
  · congr 1
    simp only [Tile.Construction.Travel.TrvGuide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Travel.TrvGuide.guideTile]
    split_ifs <;> simp_all [spellT, spellW, baseT, baseT.guidePortT,
      Tile.Construction.Travel.TrvGuide.incoming, Tile.Construction.Travel.TrvGuide.outgoing,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming,
          Tile.Construction.Passes.Lift.Lft1Guide.outgoing] <;>
      split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Travel.TrvStation.forkTile]
    split_ifs <;> rfl

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem entsT_map (p : Parity) (b w : Bool) :
    (entsT p b w).map (fun en => (P en.c, en.t)) = stationPieceL p b w := annotate_map _ _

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

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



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

-- source: Tile.Construction.Passes.Delay.Generation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Out.OutgoingSource

/-- The outgoing source evaluator on the DELAY control is the DELAY word run. -/
theorem bitRun_delay_eq : ∀ (s : Tile.Construction.Passes.Delay.Control.DState) (w : List Bool),
    bitRun Tile.Construction.Passes.Delay.Control.delta s w =
        Tile.Construction.Passes.Delay.Word.run s w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun, Tile.Construction.Passes.Delay.Word.run, bitRun_delay_eq _ w]

/-- A DELAY run's key is the stage key of its original word and generation. -/
theorem run_key_eq (run : DelayRun) :
    run.key = Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation := by
  unfold DelayRun.key DelayRun.finalState Tile.Construction.Passes.Delay.Word.passKey
  simp only [Engine.finalState, Engine.delta, Engine.initial, DelayRun.word, DelayRun.initial]
  exact congrArg (fun x => Tile.Construction.Passes.Delay.Control.keyOf x.2) (bitRun_delay_eq _ _)

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Passes.Tdm.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationParents

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem tdm_reader (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.reader j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.readerN b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdm.North.reader, Tile.Construction.Passes.Tdn.StructJ.readerN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile3N, tdmSpell, tdmBase,
      Tile.Construction.Passes.Tdm.North.sa] <;> rfl

theorem tdm_store (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.store j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.storeN p b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.store, Tile.Construction.Passes.Tdn.StructJ.storeN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase, Tile.Construction.Passes.Tdm.North.sa,
      Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell, Function.comp_def] <;> rfl

theorem tdm_returning (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.returning j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.returningN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Tdm.North.returning,
      Tile.Construction.Passes.Tdn.StructJ.returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq,
      true_and]
  simp only [Tile.Construction.Passes.Tdm.North.returnTile,
      Tile.Construction.Passes.Tdn.StructJ.returnTileN,
    Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N]
  congr 1
  split_ifs <;> rfl

theorem tdm_loTail (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.loTail j mu p =
      (Tile.Construction.Passes.Tdn.StructJ.loTailN p).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.loTail, Tile.Construction.Passes.Tdn.StructJ.loTailN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase] <;> rfl

theorem tdm_raw (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.rawNative j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.rawNativeN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.rawNative, Tile.Construction.Passes.Tdn.StructJ.rawNativeN,
    tdm_reader j mu p b, tdm_store j mu p b, tdm_returning j mu p b, tdm_loTail j mu p b]
  simp only [List.map_append]

theorem tdm_patch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3 Tile.Construction.Passes.Tdn.StructJ.patchLo3N
  split_ifs
  · rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace,
      Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    rfl
  · rfl

theorem tdm_withFace_bridge (j : Pass) (mu p b : Bool)
    (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) d
      (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b k o)) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (Tile.Construction.Passes.Lift.Lift1J.setFaceL t d (some (.bridge k o))) := by
  rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
  rfl

theorem tdm_nativePatch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    (let y := Tile.Construction.Passes.Tdm.North.sourceStoreY b
     let x0 := Tile.Construction.Passes.Tdm.North.storeX p
     let x1 : Int := if p then 5 else 3
     if q = pos x0 (y-1) 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
     else if q = pos x0 y 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
     else if q = pos x1 y 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
     else if q = pos x1 (y-1) 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
     else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) (nativePatchN p b q t) := by
  dsimp only [nativePatchN]
  split_ifs <;> simp only [tdm_withFace_bridge]

theorem tdm_native (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.nativeStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.nativeStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.nativeStation, tdm_raw,
    Tile.Construction.Passes.Tdn.StructJ.nativeStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  let patched :=
    if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
    else if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 3
            then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
    else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t
  have hp : patched=Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (nativePatchN p b q t) :=
    tdm_nativePatch j mu p b q t
  change
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdm.North.bridge0 j mu p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched),
              Tile.Construction.Passes.Tdm.North.bridge1 j mu p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)])=
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdn.StructJ.bridge0N p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t)),
              Tile.Construction.Passes.Tdn.StructJ.bridge1N p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b))
  simp_rw [hp,tdm_patch j mu p b q (nativePatchN p b q t)]
  by_cases h0 : q=pos (Tile.Construction.Passes.Tdm.North.storeX p)
      (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2
  · simp only [if_pos h0,List.map_cons,List.map_nil,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Tdm.North.bridge0,Tile.Construction.Passes.Tdn.StructJ.bridge0N,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
  · by_cases h1 : q=pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3
    · simp only [if_neg h0,if_pos h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        Tile.Construction.Passes.Tdm.North.bridge1,Tile.Construction.Passes.Tdn.StructJ.bridge1N,
            Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
    · simp only [if_neg h0,if_neg h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove] <;> rfl

theorem tdm_outer (j : Pass) (mu p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mu p b
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m) =
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)
      (Tile.Construction.Passes.Tdn.StructJ.outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  apply Prod.ext
  · rfl
  · change
      (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) yp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) ym none) zp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 7))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) ym
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) yp none) zm
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 7))
      else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym none) zp
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 7))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp none) zm
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 7))
        else t)
    split_ifs <;> try simp only [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    all_goals rfl

theorem tdm_bridgeTile (j : Pass) (mu p b : Bool)
    (cross : Tile.Construction.Passes.Tdm.StationShear.Crossing) (k : Fin 7) :
    Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mu p b cross k =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.bridgeTileN p b (asTdnCrossing cross) k) := by
  cases cross <;>
    simp only [asTdnCrossing, Tile.Construction.Passes.Tdm.StationShear.bridgeTile,
      Tile.Construction.Passes.Tdm.StationShear.crossed,
          Tile.Construction.Passes.Tdn.StructJ.bridgeTileN] <;>
    split_ifs <;>
    simp only [Tile.Construction.Passes.Tdn.StructJ.shearBridgeTileN,
      Tile.Construction.Family.F0Tdm.shearBridgeTile,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl

theorem tdm_northBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge,
      Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .north k)

theorem tdm_returnBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge,
      Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .returning k)

theorem tdm_ordered (j : Pass) (mu p b : Bool) :
    ordered j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.orderedStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [ordered, tdm_native, Tile.Construction.Passes.Tdn.StructJ.orderedStationN,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, tdm_outer]
  have hpos : (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m).1 = m.1 :=
      rfl
  rw [hpos]
  have hn : Tile.Construction.Passes.Tdn.Station.northAfter
      p=Tile.Construction.Passes.Tdm.StationShear.northAfter p := rfl
  have hr : Tile.Construction.Passes.Tdn.Station.returnAfter
      p=Tile.Construction.Passes.Tdm.StationShear.returnAfter p := rfl
  rw [hn,hr]
  split_ifs <;> simp only [tdm_northBridges j mu p b,tdm_returnBridges j mu p b,
    List.map_append,List.map_cons,List.map_nil]

theorem tdm_guide (j : Pass) (mu p b : Bool) :
    guide j mu p =
      Tile.Construction.Passes.Lift.Lift1J.guidePieceL.map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [guide, Tile.Construction.Passes.Lift.Lift1J.guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile,
    Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Passes.Lift.Lift1J.guideTileL]
  split_ifs
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · rfl

theorem tdm_fork (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
          Tile.Construction.Passes.Lift.Lift1J.forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.ForkFamily.forkTile,
    Tile.Construction.Passes.Tdm.ForkFamily.incomingDir_eq_xm,
    Tile.Construction.Passes.Tdm.North.tile3, Tile.Construction.Passes.Lift.Lift1J.relabel,
        Tile.Construction.Passes.Lift.Lift1J.forkTileL]
  split_ifs <;> rfl

/-- Exact full position-and-six-face identity with the ORIGINAL TDM order. -/
theorem actual_tdmStation_eq (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  change ordered j mu p b ++ guide j mu p ++
    [(Tile.Checker.TreeStock.pos 31 1 0,
      Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p)] = _
  rw [Tile.Construction.Passes.Tdn.StructJ.stationN, List.map_append, List.map_append,
    tdm_ordered j mu p b, tdm_guide j mu p b, tdm_fork j mu p b]
  simp [List.map_singleton, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

end Tile.Construction.Passes.Tdm.StationParents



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

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

theorem six_le_recsFrom (c : Content) (mk : Marks) : ∀ (r k : ℕ),
    6 * k ≤ (bits (recsFrom c mk r k)).length
  | _, 0 => by simp [recsFrom]
  | r, k + 1 => by
    have ih := six_le_recsFrom c mk (r + 1) k
    have h6 : (bits [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))]).length = 6 :=
      rfl
    simp only [recsFrom, recSyms, bits_append, bits_cons, List.length_append] at ih ⊢
    have : (Tile.Construction.Select.Select.encF
        (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r)))).length = 6 := rfl
    omega

theorem six_n_le_render (c : Content) (mk : Marks) : 6 * c.n ≤ (bits (render c mk)).length := by
  have h := six_le_recsFrom c mk 1 c.n
  simp only [render, bits_append, bits_cons, List.length_append]
  omega

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingParity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

theorem oddB_add (a b : ℕ) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem oddB_succ (m : ℕ) : oddB (m + 1) = !oddB m := by
  rw [oddB_add]; cases oddB m <;> rfl

end Tile.Construction.Passes.Out.OutgoingParity



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **Next pass of a leg**: shifting a pass frame by `(0, 17k, dz·k)` gives pass `i + k`. -/
theorem legFrame_advance (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i k : ℤ) :
    (legFrame n b s ℓ i).shift (Tile.Checker.TreeStock.pos 0 (17 * k) (ℓ.dz * k)) =
      legFrame n b s ℓ (i + k) := by
  refine eq_legFrame (fun p => ?_) rfl
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply]
  congr 2 <;> simp [Tile.Checker.TreeStock.pos] <;> ring

/-- **A leg seam with the same rotation**: the frame after pass `i` of `ℓ`, shifted by
`v`, is pass `0` of `ℓ'`. -/
theorem legFrame_seam (n : ℕ) (b : Position 3) (s : ℕ) {ℓ ℓ' : Leg} (i : ℤ) (v : Position 3)
    (hj : ℓ'.j = ℓ.j) (hT : ℓ'.T = ℓ.T) (hx : ℓ.ox + v 0 = ℓ'.ox)
    (hy : ℓ.y + 17 * i + v 1 = ℓ'.y) (hz : ℓ.z + ℓ.dz * i + v 2 = ℓ'.z) :
    (legFrame n b s ℓ i).shift v = legFrame n b s ℓ' 0 := by
  refine eq_legFrame (fun p => ?_) (by rw [hj]; rfl)
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply, hj, hT, ← hx, ← hy, ← hz]
  congr 2 <;> simp <;> ring

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

/-- A DELAY run entered at pass 0 of a `dz = 0` leg is at pass `generation` of it. -/
theorem delay_frame (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0) (hdz : ℓ.dz = 0) :
    run.frame = legFrame n b s ℓ run.generation := by
  have h := legFrame_advance n b s ℓ 0 run.generation
  rw [hdz, zero_mul, zero_add] at h
  rw [← h, ← hF]
  rfl

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

theorem natAbs_cast (d : ℤ) : ((d.natAbs : ℕ) : ℤ) = if 0 ≤ d then d else -d := by
  split <;> omega

/-- Axis interpolation stays in every box containing both endpoints. -/
theorem axisSegment_box {xlo xhi ylo yhi zlo zhi : ℤ} (a b q : Pt)
    (ha : InBox xlo xhi ylo yhi zlo zhi a) (hb : InBox xlo xhi ylo yhi zlo zhi b)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    InBox xlo xhi ylo yhi zlo zhi q := by
  obtain ⟨ax, ay, az⟩ := a
  obtain ⟨bx, by', bz⟩ := b
  unfold Tile.Construction.Passes.Fan.StructuralGuide.axisSegment at hq
  unfold InBox at ha hb ⊢
  simp only at ha hb hq ⊢
  split_ifs at hq with h1 h2 <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq <;>
    simp only [List.mem_range] at hi <;> simp only <;>
    · have hc := natAbs_cast (bx - ax)
      have hc' := natAbs_cast (by' - ay)
      have hc'' := natAbs_cast (bz - az)
      have hi' : ((i : ℕ) : ℤ) < _ := Int.ofNat_lt.mpr hi
      simp only [bne_iff_ne, ne_eq] at *
      split_ifs at hc hc' hc'' ⊢ <;> push_cast at hi' ⊢ <;> omega

/-- A source polyline stays in every box containing its corners. -/
theorem polyline_box {xlo xhi ylo yhi zlo zhi : ℤ} :
    ∀ xs : List Pt, (∀ q ∈ xs, InBox xlo xhi ylo yhi zlo zhi q) →
      ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs,
          InBox xlo xhi ylo yhi zlo zhi q
  | [], _, q, hq => by simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline] at hq
  | [a], h, q, hq => by
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline, List.mem_singleton] at hq
      subst q; exact h a (by simp)
  | a :: b :: rest, h, q, hq => by
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline, List.mem_cons,
          List.mem_append,
        or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · exact axisSegment_box a b q (h a (by simp)) (h b (by simp)) hs
      · exact polyline_box (b :: rest) (fun r hr => h r (List.mem_cons_of_mem a hr)) q
          (List.mem_of_mem_drop ht)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

theorem lower_box (x : ℤ) (first : Bool) :
    ∀ q ∈ lowerPoints x 0 first, InBox (x - 1) (x + 1) 8 19 (-1) 9 q := by
  apply polyline_box
  cases first <;> simp only [lowerCorners, List.cons_append, List.nil_append, List.forall_mem_cons,
                      List.not_mem_nil, false_implies, implies_true, and_true, InBox, ite_true,
                      ite_false, Bool.false_eq_true] <;> omega

theorem head_box (x : ℤ) : ∀ q ∈ headPoints x 0, InBox (x - 2) (x + 2) 8 25 (-1) 11 q := by
  apply polyline_box
  simp only [headCorners, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, InBox] <;> omega

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

theorem ptOf_pos (a b c : ℤ) : ptOf (Tile.Checker.TreeStock.pos a b c) = (a, b, c) := rfl

theorem ptOf_translate (v p : Position 3) :
    ptOf (Position.translate v p) = (v 0 + p 0, v 1 + p 1, v 2 + p 2) := rfl

/-- A point-list piece places exactly its listed points. -/
theorem mem_points {α : Type} (xs : List Tile.Construction.Model.Scale.Pt) (T : Fin xs.length → α)
    {m : Position 3 × α}
    (hm : m ∈ (List.finRange xs.length).map (fun i =>
      (Tile.Checker.TreeStock.pos (xs[i.val]'i.isLt).1 (xs[i.val]'i.isLt).2.1
        (xs[i.val]'i.isLt).2.2, T i))) :
    ptOf m.1 ∈ xs := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  rw [ptOf_pos]
  exact List.getElem_mem _

/-- The continuing route after its prefix: fork, segments and head. -/
theorem rest_box (μ : Mode) (p : Parity) (k : DKey) (L : ℕ) (hL : 1 ≤ L)
    {m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label}
    (hm : m ∈ [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1) 0) :
    InBox (-3) (32 * L) 8 25 (-1) 11 (ptOf m.1) := by
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_reverse,
    List.mem_range] at hm
  rcases hm with (rfl | ⟨i, hi, hseg⟩) | hhead
  · rw [ptOf_pos]; simp only [InBox]; omega
  · simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece,
      List.mem_append,
      List.mem_singleton] at hseg
    rcases hseg with (hlow | hwest) | rfl
    · unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerPiece at hlow
      have := lower_box _ _ _ (mem_points _ _ hlow)
      simp only [InBox] at this ⊢; push_cast at this; omega
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hwest
      have := i'.isLt
      rw [ptOf_pos]; simp only [InBox]; push_cast
      simp only [and_true]
      omega
    · rw [ptOf_pos]; simp only [InBox]; push_cast
      simp only [and_true]
      omega
  · unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece at hhead
    have := head_box _ _ (mem_points _ _ hhead)
    simp only [InBox] at this ⊢; omega

/-- A continuing route splits into its prefix and the rest. -/
theorem mem_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ)
    {m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label}
    (hm : m ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0
        L) :
    m ∈ Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece μ p k
        (0 - 1 + 32 * (L : ℤ)) 0 ∨
      m ∈ [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece at hm
  simp only [List.mem_append] at hm ⊢
  tauto

/-- The continuing route without its prefix (`delayTail`'s moves). -/
theorem drop_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0 L).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32 * (L : ℤ) - 1) 0
            k).length =
      [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  have hx : (32 * (L : ℤ) - 1) = 0 - 1 + 32 * (L : ℤ) := by ring
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
  rw [hx, List.append_assoc, List.append_assoc, List.append_assoc]
  apply List.drop_left'
  simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece]

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame legFrame_seam turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

theorem dly_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    (legAt n bay idx).hi = dlyLast n ∧ (legAt n bay idx).dz = 0 ∧
      legAt n bay idx ∈ Tile.Construction.Passes.Delay.Cube.delayLegs n := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [Tile.Construction.Passes.Delay.Cube.delayLegs]

theorem tdm_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .tdm j) :
    (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

/-- **Seam**: a non-DELAY leg's pass `hi + 1` (the source handoff shift `(0, 17, dz)` of its
last pass) is the next leg's pass `0`. -/
theorem seam (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) (b : Position 3) (s : ℕ) :
    (legFrame n b s (legAt n bay idx) (legAt n bay idx).hi).shift
        (Tile.Checker.TreeStock.pos 0 17 (legAt n bay idx).dz) =
      legFrame n b s (legAt n bay (idx + 1)) 0 := by
  have h' : idx ≤ len bay - 2 := by omega
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h' <;>
          interval_cases idx)))
  all_goals first
    | exact absurd rfl (hd _)
    | (apply legFrame_seam <;>
        simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, Tile.Checker.TreeStock.pos,
          yF, Rz, hz] <;> ring)

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Transport.PieceBoxRoutes
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Transport.PieceBoxRoutes

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Cube (InBox ptOf_translate)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece)

theorem ptOf_P (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt) :
    ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P c) = c := rfl

/-- A block cell with `x ∈ [lo, hi]` and the R1 `y, z` range, shifted along `x`. -/
theorem shift_box {c s : Tile.Construction.Passes.Out.BtermLiftJ.Pt} {lo hi X : ℤ}
    (hc : lo ≤ c.1 ∧ c.1 ≤ hi)
    (hyz : -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18) (hs : s.2 = (0, 0))
    (h1 : -3 ≤ lo + s.1) (h2 : hi + s.1 ≤ 32 * X) :
    StdBox X (c + s) := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨s1, s2, s3⟩ := s
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  simp only [StdBox, InBox, Prod.mk_add_mk] at *
  omega

/-- `shift_box` for a placed block cell `P (c + s)`. -/
theorem shift_boxP {c s : Tile.Construction.Passes.Out.BtermLiftJ.Pt} {lo hi X : ℤ}
    (hc : lo ≤ c.1 ∧ c.1 ≤ hi)
    (hyz : -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18) (hs : s.2 = (0, 0))
    (h1 : -3 ≤ lo + s.1) (h2 : hi + s.1 ≤ 32 * X) :
    StdBox X (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P (c + s))) := by
  rw [ptOf_P]; exact shift_box hc hyz hs h1 h2

section Bterm

open Tile.Construction.Passes.Out.BtermLiftJ

/-- The `y, z` extents of the four fixed blocks of the keyed return. -/
theorem bt_yz : ∀ c ∈ tailC ++ segC .first ++ segC .middle ++ headC,
    -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 := by
  decide +kernel

theorem mem_segsM {k : ℕ} {m} (hm : m ∈ segsM k) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ x ∈ segPiece .middle, m = toMove (sh j) x := by
  induction k with
  | zero => simp [segsM] at hm
  | succ k ih =>
    rw [segsM, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact ⟨k + 1, by omega, le_rfl, x, hx, rfl⟩
    · obtain ⟨j, h1, h2, x, hx, rfl⟩ := ih hm
      exact ⟨j, h1, by omega, x, hx, rfl⟩

theorem sh_snd (k : ℕ) : (sh k).2 = (0, 0) := rfl

theorem sh_fst (k : ℕ) : (sh k).1 = 32 * (k : ℤ) - 1 := rfl

/-- **The keyed OUT return over `k + 1` stations lies in the pass box of length `k + 1`.** -/
theorem bodyM_box (k : ℕ) {m} (hm : m ∈ bodyM k) :
    StdBox ((k : ℤ) + 1) (ptOf m.1) := by
  have hT : ∀ c ∈ tailC, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hF : ∀ c ∈ segC .first, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hM : ∀ c ∈ segC .middle, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hH : ∀ c ∈ headC, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  simp only [bodyM, List.mem_append] at hm
  rcases hm with hm | hm | hm | hm
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ tailC := List.mem_map_of_mem hx
    exact shift_boxP (tail_geom.2.1 _ hc) (hT _ hc) (sh_snd _) (by rw [sh_fst]; push_cast; omega)
      (by rw [sh_fst]; push_cast; omega)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ segC .first := List.mem_map_of_mem hx
    have hg := (seg_geom .first).2.1 _ hc
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hF _ hc) (sh_snd _) (by rw [sh_fst]; push_cast; omega)
      (by rw [sh_fst]; push_cast; omega)
  · obtain ⟨j, hj1, hjk, x, hx, rfl⟩ := mem_segsM hm
    have hc : x.1 ∈ segC .middle := List.mem_map_of_mem hx
    have hg := (seg_geom .middle).2.1 _ hc
    have hj1' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    have hjk' : (j : ℤ) ≤ k := by exact_mod_cast hjk
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hM _ hc) (sh_snd _) (by rw [sh_fst]; omega)
      (by rw [sh_fst]; omega)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ headC := by
      simp only [headC, List.map_append, List.mem_append]
      exact Or.inl (List.mem_map_of_mem hx)
    have hg := head_geom.2.1 _ hc
    have hk : (0 : ℤ) ≤ k := by positivity
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hH _ hc) (sh_snd _) (by rw [sh_fst]; omega)
      (by rw [sh_fst]; omega)

end Bterm

theorem travelRoute_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) word.bits) =
          some (.live key))
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelRoute word p mode key live).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  simp only [Tile.Construction.Travel.J.trvRoute, Tile.Construction.Travel.J.outRouteRL,
      List.map_cons, List.mem_cons,
    List.map_map] at hm'
  rcases hm' with rfl | hm'
  · show StdBox _ (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Out.BtermLiftJ.headCell _)))
    rw [ptOf_P]
    simp only [StdBox, InBox, Tile.Construction.Passes.Out.BtermLiftJ.headCell,
        Tile.Construction.Passes.Out.BtermLiftJ.sh, Prod.mk_add_mk]
    omega
  · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
    have h := bodyM_box _ hm0
    show StdBox _ (ptOf m0.1)
    simp only [StdBox, InBox] at h ⊢
    omega

section Tdn

open Tile.Construction.Passes.Tdn.RouteJ

end Tdn

end Tile.Construction.Transport.PieceBoxRoutes



end

end

-- source: Tile.Construction.Transport.PieceBoxStations
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Transport.PieceBoxStations

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Cube (InBox ptOf_translate ptOf_pos)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Transport.PieceBoxRoutes (StdBox)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece)

section Shear

open Tile.Construction.Passes.Lift.Lft1Shear

end Shear

/-- The cells of the eight local stations (`Tile.Construction.Passes.Lift.Lift1J.stationPieceL`). -/
theorem stationL_box (p : Parity) (b w : Bool) :
    ∀ q ∈ (Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b w).map Prod.fst,
      -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 25 ∧ -1 ≤ q 2 ∧ q 2 ≤ 11 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem travel_station_cell (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) {m : SMove} (hm : m ∈ Tile.Construction.Travel.TrvStation.stationPiece p s b) :
    -1 ≤ m.1 0 ∧ m.1 0 ≤ 31 ∧ -1 ≤ m.1 1 ∧ m.1 1 ≤ 25 ∧ -1 ≤ m.1 2 ∧ m.1 2 ≤ 11 := by
  rw [Tile.Construction.Travel.J.stationPiece_eqT] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact stationL_box p b _ x.1 (List.mem_map_of_mem hx)

section Route

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

end Route

section Lift1

open Tile.Construction.Passes.Lift.Lft1Shear

end Lift1

section Copy

open Tile.Construction.Passes.Lift.CopyFamily

end Copy

theorem travelStation_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelStation word p mode c).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,
      List.map_map] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have h := travel_station_cell p _ _ hx
  have hc := c.isLt
  show StdBox _ (ptOf (Position.translate _ x.1))
  rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
  simp only [StdBox, InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

end Tile.Construction.Transport.PieceBoxStations



end

end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

theorem phiBase_succ (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    phiBase n bay (idx + 1) = phiBase n bay idx + segFlips n bay (segAt bay idx) := by
  unfold phiBase segAt
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp [List.getElem?_eq_getElem h]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The last pass of a non-DELAY leg hands to pass `0` of the next leg. -/
theorem seam' (n : ℕ) (ρ : Root) (bay : Fin 3) (s : ℕ) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) {i : ℕ} (hi : (legAt n bay idx).hi = (i : ℤ)) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s (idx + 1) 0 := by
  have := Tile.Construction.Passes.Out.OutgoingLegs.seam n bay h hd
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
  rw [hi, hdz] at this
  unfold fr; rw [this]; rfl

theorem bit_flip {r x : Bool} {m : ℕ} (h : r = xor x (oddB m)) : (!r) = xor x (oddB (m + 1)) := by
  rw [Tile.Construction.Passes.Out.OutgoingParity.oddB_succ, h]; cases x <;> cases oddB m <;> rfl

theorem toBool_flip' (p : Tile.Construction.Passes.Delay.Control.Parity) : p.flip.toBool =
    !p.toBool := by
  cases p <;> rfl

theorem stoppable_of_render (c : Content) (mk : Marks) :
    Tile.Construction.Passes.Delay.Generation.Stoppable (true :: bits (render c mk)) := by
  refine ⟨rfl, ?_⟩
  have := Tile.Construction.Dispatch.Cube.six_n_le_render c mk
  simp only [List.length_cons]
  have h6 : 6 ≤ (bits (render c mk)).length := by
    simp only [render, Tile.Construction.Select.SiteIndex.bits_append,
        Tile.Construction.Select.SiteIndex.bits_cons,
      List.length_append]
    have : ∀ a b : Bool, (Tile.Construction.Select.Select.encF
        (Tile.Construction.Passes.Out.CarriedWord.Sym.B a b)).length = 6 := by
      intro a b; cases a <;> cases b <;> rfl
    have := this (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))
    omega
  omega

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

theorem not_dly_tdm {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .tdm j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

end Handoff

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Travel.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame Engine)

noncomputable section

/-- Every source TRAVEL station retains exactly the annotated native cells. -/
theorem native_station_positions (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) :
    (Tile.Construction.Travel.TrvStation.stationPiece p s b).map Prod.fst =
    (Tile.Construction.Travel.J.entsT p b (Tile.Construction.Travel.TrvControl.written s b)).map
        (fun en => P en.c) := by
  rw [Tile.Construction.Travel.J.stationPiece_eqT,←Tile.Construction.Travel.J.entsT_map]
  simp only [List.map_map,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- The actual source station uses the positive column index, its actual prefix
control state and its actual read bit. -/
theorem station_positions (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (turn : Fin 4) :
    ((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst =
    (Tile.Construction.Travel.J.entsT p (w.bits[c.val])
      (Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
        (w.bits[c.val]))).map (fun en => P (sx (32*(c.val : Int)) en.c)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,List.map_map,
      Function.comp_def]
  change (Tile.Construction.Travel.TrvStation.stationPiece p
      (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val])).map
      (fun m => Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val) m.1) = _
  have h := congrArg (List.map (Position.translate
    (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val)))
    (native_station_positions p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]))
  simp only [List.map_map,Function.comp_def] at h
  rw [h]
  apply List.map_congr_left
  intro en hen
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt]
  funext q
  fin_cases q <;> simp [P,sx,Position.translate,add_comm]

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headC cellsM mem_segsC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

/-- Exact positions of the actually emitted return, retaining its reset
head and its original body and excluding the reference successor LU. -/
theorem route_positions (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (turn : Fin 4) :
    ((SourcePiece.travelRoute w p mode key live).moves turn).map Prod.fst =
      P (Tile.Construction.Passes.Out.BtermLiftJ.headCell (w.bits.length-1)) ::
        (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (w.bits.length-1)).map Prod.fst := by
  simp only [SourcePiece.moves,Tile.Construction.Travel.J.trvRoute,
      Tile.Construction.Travel.J.outRouteRL,
    List.map_map,List.map_cons,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove]

end

end Tile.Construction.Travel.Consistent



end

-- source: Tile.Construction.Passes.Delay.ReturnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece)

open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap)

noncomputable section

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

theorem prefixPiece_shift (μ : Mode) (p : Parity) (k : DKey) (x : Int) :
    prefixPiece μ p k x 0 =
      (prefixPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp only [prefixPiece, List.length_map, List.length_finRange]
    exact prefixPoints_length x k
  · intro i hi hj
    have hbase : i < (prefixPoints 31 0 k).length := by
      simpa only [prefixPiece, List.length_map,
        List.length_finRange, prefixPoints_length x k] using hi
    have hpts := prefixPoints_shiftX 31 (x-31) k
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [prefixPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact prefixTile_eq μ p k x
        ⟨i, by simpa only [prefixPoints_length x k] using hbase⟩

theorem lowerPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    lowerPiece μ p k first x 0 =
      (lowerPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece, lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints 31 0 first).length := by
      simpa [lowerPiece, lowerPoints_length] using hi
    have hpts := lowerPoints_shiftX first 31 (x-31)
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [lowerPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact lowerTile_eq μ p k first x
        ⟨i, by simpa only [lowerPoints_length first x] using hbase⟩

theorem westPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) :
    westPiece μ p k x 0 =
      (westPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westPiece]
  · intro i hi hj
    simp only [westPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;> simp [translateMove, pos,
        Position.translate_apply] <;> ring
    · rfl

theorem segmentPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    segmentPiece μ p k first x 0 =
      (segmentPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  simp only [segmentPiece, List.map_append, List.map_singleton]
  rw [lowerPiece_shift, westPiece_shift]
  congr 1
  apply congrArg List.singleton
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove, pos, Position.translate] <;> ring
  · rfl

end

end Tile.Construction.Passes.Delay.ReturnParents



end

-- source: Tile.Construction.Passes.Tdm.TdnConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent LL)

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- The same full local station geometry is used in both families.
    Only position is projected; there is NO identification of tiles. -/
theorem relabelled_shape_positions (p b : Bool) (g : LL → String) :
    (((Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove g)).map Prod.fst) =
      (Tile.Construction.Passes.Tdn.StructJ.entsN p b).map (fun en => P en.c) := by
  rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map, Function.comp_def, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- The exact column shift, arbitrary source spelling and unchanged
    renderer yield the common shape positions. -/
theorem shifted_shape_positions (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) (g : LL → String) (turn : Fin 4) :
    (((Tile.Construction.Passes.Out.OutgoingSource.shiftMoves
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val)
      ((Tile.Construction.Passes.Tdn.StructJ.stationN p (w.bits[c.val]'c.isLt)).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove g))).map
      (fun m => (m.1,Tile.Construction.Passes.Out.OutgoingSource.plainTile turn m.2))).map
          Prod.fst) =
    (Tile.Construction.Passes.Tdn.StructJ.entsN p (w.bits[c.val]'c.isLt)).map
      (fun en => P (sx (32 * (c.val : Int)) en.c)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,List.map_map,Function.comp_def]
  have hp := congrArg (List.map
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length
          c.val)))
    (relabelled_shape_positions p (w.bits[c.val]'c.isLt) g)
  simp only [List.map_map,Function.comp_def] at hp
  rw [hp]
  apply List.map_congr_left
  intro en hen
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt]
  funext q
  fin_cases q <;> simp [P,sx,Position.translate,add_comm]

/-- TDM's different real source tile at *exactly* the same shape sites. -/
theorem tdmStation_positions (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p : Bool) (c : Fin w.bits.length) (turn : Fin 4) :
    (((SourcePiece.tdmStation w j mu p c).moves turn).map Prod.fst) =
      stationSites w p c := by
  simpa only [SourcePiece.moves,
    Tile.Construction.Passes.Tdm.StationParents.actual_tdmStation_eq,stationSites] using
    shifted_shape_positions w p c
      (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mu p (w.bits[c.val]'c.isLt)) turn

end

end Tile.Construction.Passes.Tdm.TdnConsistent



end

-- source: Tile.Construction.Passes.Delay.AdjacentConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.AdjacentConsistent

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Fan.StructuralGuide (Pt)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource

/-- The original At clause supplies the exact run frame, generation, original
word length and stopping bound; none is an independent caller premise. -/
theorem at_delay_source_data
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
    {s idx i : Nat} (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨run.word,.delay run⟩ f) :
    f = run.frame ∧ run.generation = i ∧
      run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n ∧
      Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits ∧
      run.generation ≤
        Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits := by
  have hcl := hA.2.2.2.2
  cases hs : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx with
  | dly j =>
      rw [hs] at hcl
      obtain ⟨r,hctx,hframe,_,hg,_,hw,hG⟩ := hcl
      have hr : r = run := by
        have hk := congrArg RunContext.kind hctx
        simpa only [RunContext.kind,
          Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq] using hk.symm
      subst r
      have hlen := hA.2.2.1
      change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
          run.generation).length = _ at hlen
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length] at hlen
      refine ⟨hframe,hg,hlen,?_,hG⟩
      rw [hw]
      exact Tile.Construction.Passes.Out.OutgoingEnvelope.stoppable_of_render _ _
  | out =>
      rw [hs] at hcl
      cases hcl.2.2.1
  | lift =>
      rw [hs] at hcl
      rcases hcl.2 with ⟨_,⟨p,hk⟩,_⟩ |
        ⟨_,⟨p,hk⟩,_⟩ | ⟨_,⟨p,hk⟩,_⟩ <;>
        cases hk
  | trv j =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,⟨p,hk⟩,_⟩
      cases hk
  | tdm j =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,p,hk,_⟩
      cases hk
  | tdn =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,p,hk,_⟩
      cases hk

namespace LegacyAtlas

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Arm.Passes

end LegacyAtlas

end Tile.Construction.Passes.Delay.AdjacentConsistent



end

-- source: Tile.Construction.Passes.Out.LiftConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Chain.LiftOutBox

end Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headC cellsM mem_segsC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermStations

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.Construction.Passes.Out.BtermLiftJ

theorem P3_P (c : Pt) : Tile.Construction.Passes.Lift.Lift1J.P3 (P c) = c := rfl

theorem bodyM_positions (m : Nat) :
    (bodyM m).map (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = bodyCells m := by
  have h : ((bodyM m).map Prod.fst).map Tile.Construction.Passes.Lift.Lift1J.P3 = bodyCells m := by
    simp only [bodyM,bodyCells,List.map_append,map_fst_toMove,segsM_fst,
      List.map_map,Function.comp_def,P3_P,tailC,segC]
    simp only [toMove,P3_P]
    have hid : (segsC m).map (fun x => x) = segsC m := by
      change (segsC m).map id = segsC m
      exact List.map_id _
    rw [hid]
  simpa only [List.map_map,Function.comp_def] using h

end Tile.Construction.Passes.Out.LiftConsistent.BtermStations

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent



end

-- source: Tile.Construction.Travel.AdjacentConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.AdjacentConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine SourcePiece RunContext NativeFrame bitRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At cK mk0 wTrv)

open Tile.Construction.Travel.Word (stageVal stageWord)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent Pt)

theorem station_bounds_checked (p : Parity) (b w : Bool) :
    station_bounds_check p b w = true := by
  cases p <;> cases b <;> cases w <;> decide

theorem station_pair_checked (p : Parity) (b w v : Bool) :
    station_pair_check p b w v = true := by
  cases p <;> cases b <;> cases w <;> cases v <;> decide

/-- The checked source bounds apply to every actual native station entry. -/
theorem station_bounds (p : Parity) (b w : Bool) (a : Ent)
    (ha : a ∈ Tile.Construction.Travel.J.entsT p b w) :
    -1 ≤ a.c.2.1 ∧ a.c.2.1 ≤ 20 ∧ (16 ≤ a.c.2.1 → a.c.1 ≤ 5) ∧
      a.c ≠ (-1,18,0) ∧ (a.c.1 = 31 → a.c.2.1 ≤ 3 → a.c = (31,1,0)) := by
  have h := List.all_eq_true.mp (station_bounds_checked p b w) a ha
  simpa only [decide_eq_true_eq] using h

/-- At the same column the actual written/read bit coupling excludes the
only possible upper-store versus lower-reader overlap. -/
theorem station_pair_same_column_ne (p : Parity) (b w v : Bool) (a z : Ent)
    (ha : a ∈ Tile.Construction.Travel.J.entsT p b w) (hz : z ∈
        Tile.Construction.Travel.J.entsT p.flip w v)
    (haY : 16 ≤ a.c.2.1) (hzY : z.c.2.1 ≤ 3) :
    a.c ≠ (z.c.1,17+z.c.2.1,z.c.2.2) := by
  have ha' : a ∈ (Tile.Construction.Travel.J.entsT p b w).filter
      (fun a => decide (16 ≤ a.c.2.1)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro ha haY
  have hz' : z ∈ (Tile.Construction.Travel.J.entsT p.flip w v).filter
      (fun z => decide (z.c.2.1 ≤ 3)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro hz hzY
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (station_pair_checked p b w v) a ha') z hz'
  simpa only [decide_eq_true_eq] using h

/-- Original adjacent station columns are disjoint once equal column
indices imply the actual read/write bit relation. Different-column
boundary exclusion requires no relation between their read bits. -/
theorem station_pair_positions_ne (p : Parity) (b w b' v : Bool)
    (a z : Ent) (ha : a ∈ Tile.Construction.Travel.J.entsT p b w)
    (hz : z ∈ Tile.Construction.Travel.J.entsT p.flip b' v) (c d : Nat)
    (hcouple : c = d → b' = w) :
    Tile.Construction.Chain.LiftOutBox.sx (32*(c:Int)) a.c ≠
      up17 (Tile.Construction.Chain.LiftOutBox.sx (32*(d:Int)) z.c) := by
  obtain ⟨hay0,hay1,hax,hanot,-⟩ := station_bounds p b w a ha
  obtain ⟨hzy0,hzy1,-,-,hzright⟩ := station_bounds p.flip b' v z hz
  obtain ⟨haxrange,-,-⟩ := (Tile.Construction.Travel.J.allShapesT p b w).slab a ha
  obtain ⟨hzxrange,-,-⟩ := (Tile.Construction.Travel.J.allShapesT p.flip b' v).slab z hz
  intro he
  have hx := congrArg (fun q : Pt => q.1) he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [Tile.Construction.Chain.LiftOutBox.sx,up17] at hx hy hh
  have haY : 16 ≤ a.c.2.1 := by omega
  have hzY : z.c.2.1 ≤ 3 := by omega
  have hax5 := hax haY
  by_cases hcd : c = d
  · have hread := hcouple hcd
    subst d
    subst b'
    apply station_pair_same_column_ne p b w v a z ha hz haY hzY
    apply Prod.ext
    · omega
    · apply Prod.ext <;> omega
  · have hnear : c = d+1 := by omega
    have hzX : z.c.1 = 31 := by omega
    have haX : a.c.1 = -1 := by omega
    have hfork := hzright hzX hzY
    have hzY1 : z.c.2.1 = 1 := congrArg (fun q : Pt => q.2.1) hfork
    have hzZ0 : z.c.2.2 = 0 := congrArg (fun q : Pt => q.2.2) hfork
    apply hanot
    exact Prod.ext haX (Prod.ext (by change a.c.2.1 = 18; omega)
      (by change a.c.2.2 = 0; omega))

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC mem_segsC)

open Tile.Construction.Family.SelectKeyedRoute (Phase)

open Tile.Construction.Chain.LiftOutBox (sx)

/-- Source-body decomposition, using the checked arbitrary-length mem_segsC. -/
theorem route_cases (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ trvCells (L - 1)) :
    q = headCell (L - 1) ∨
    (∃ t ∈ tailC, q = t + sh L) ∨
    (∃ a ∈ segC .first, q = a + sh L) ∨
    (∃ j : Nat, 1 ≤ j ∧ j < L ∧
      ∃ a ∈ segC .middle, q = a + sh j) ∨
    (∃ a ∈ headPiece.map Prod.fst, q = a + sh 0) := by
  have hsub : (L - 1) + 1 = L := by omega
  simp only [trvCells, Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,
    hsub, List.mem_cons, List.mem_append] at hq
  rcases hq with hhead | ht | hf | hm | hh
  · exact Or.inl hhead
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp ht
    exact Or.inr (Or.inl ⟨a, ha, he.symm⟩)
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hf
    exact Or.inr (Or.inr (Or.inl ⟨a, ha, he.symm⟩))
  · obtain ⟨j, hj1, hjm, a, ha, rfl⟩ := mem_segsC hm
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨j, hj1, by omega, a, ha, rfl⟩)))
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hh
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, he.symm⟩)))

theorem tail_y :
    ∀ a ∈ tailC, a.2.1 ≤ 8 := by decide

theorem seg_y (ph : Phase) :
    ∀ a ∈ segC ph,
      8 ≤ a.2.1 ∧ a.2.1 ≤ (if ph = .first then (18 : ℤ) else 19) := by
  cases ph <;> decide

theorem head_box :
    ∀ a ∈ headPiece.map Prod.fst,
      -2 ≤ a.1 ∧ a.1 ≤ 2 ∧ 8 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by
  decide

theorem rr_head_middle_check :
    ((headPiece.map Prod.fst).all fun a =>
      (segC .middle).all fun b =>
        decide (a + sh 0 ≠ up17 (b + sh 1))) = true := by
  decide

theorem rr_head_head_check :
    ((headPiece.map Prod.fst).all fun a =>
      (headPiece.map Prod.fst).all fun b =>
        decide (a + sh 0 ≠ up17 (b + sh 0))) = true := by
  decide

theorem rr_head_middle_ne (a b : Pt)
    (ha : a ∈ headPiece.map Prod.fst)
    (hb : b ∈ segC .middle) :
    a + sh 0 ≠ up17 (b + sh 1) :=
  of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      rr_head_middle_check) a ha)) b hb)

theorem rr_head_head_ne (a b : Pt)
    (ha : a ∈ headPiece.map Prod.fst)
    (hb : b ∈ headPiece.map Prod.fst) :
    a + sh 0 ≠ up17 (b + sh 0) :=
  of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      rr_head_head_check) a ha)) b hb)

theorem rr_high_before_tail (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1))
    (hy : 19 ≤ q.2.1) :
    q.1 < 32 * (L : ℤ) - 1 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
  · obtain ⟨a, ha, rfl⟩ := ht
    have hya := tail_y a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := hf
    have hya : a.2.1 ≤ 18 := by simpa using (seg_y .first a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hxa := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .middle).2.1 a ha
    have hj : (j : ℤ) < L := by exact_mod_cast hjL
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at *
    omega
  · obtain ⟨a, ha, rfl⟩ := hh
    have hxa := head_box a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add]
    omega

theorem rr_top_is_head (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1))
    (hy : 25 ≤ q.2.1) :
    ∃ a ∈ headPiece.map Prod.fst, q = a + sh 0 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
  · obtain ⟨a, ha, rfl⟩ := ht
    have hya := tail_y a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := hf
    have hya : a.2.1 ≤ 18 := by simpa using (seg_y .first a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hya := (seg_y .middle a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · exact hh

/-- OLD emitted route / NEXT emitted route, with exactly the same width.
    The native +17 shift acts on the entire next return, including its
    head, and neither route contains its prospective LU. -/
theorem travel_RR (L : Nat) (hL : 2 ≤ L)
    (q r : Pt) (hq : q ∈ trvCells (L - 1))
    (hr : r ∈ trvCells (L - 1)) :
    q ≠ up17 r := by
  intro heq
  rcases route_cases L hL r hr with rh | rt | rf | rm | rhd
  · subst r
    have hy : 19 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      simp [up17, headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    have hx := rr_high_before_tail L hL q hq hy
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    omega
  · obtain ⟨b, hb, rfl⟩ := rt
    have hy : 19 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby : 2 ≤ b.2.1 := by
        -- Original tail starts after (0,2,0), ending at the fork y=8.
        exact (show ∀ x ∈ tailC, 2 ≤ x.2.1 from by decide) b hb
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    have hx := rr_high_before_tail L hL q hq hy
    have hb0 : 0 ≤ b.1 := (Tile.Construction.Passes.Out.BtermLiftJ.tail_geom).2.1 b hb |>.1
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    omega
  · obtain ⟨b, hb, rfl⟩ := rf
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (seg_y .first b hb).1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    have hxa := (head_box a ha).2.1
    have hxb := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .first).2.1 b hb |>.1
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    have hcast : (2 : ℤ) ≤ L := by exact_mod_cast hL
    omega
  · obtain ⟨j, hj1, hjL, b, hb, rfl⟩ := rm
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (seg_y .middle b hb).1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    by_cases hj : j = 1
    · subst j
      exact rr_head_middle_ne a b ha hb heq
    · have hj2 : (2 : ℤ) ≤ j := by omega
      have hxa := (head_box a ha).2.1
      have hxb := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .middle).2.1 b hb |>.1
      have h := congrArg (fun x : Pt => x.1) heq
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
  · obtain ⟨b, hb, rfl⟩ := rhd
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (head_box b hb).2.2.1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    exact rr_head_head_ne a b ha hb heq

/-- OLD native station / NEXT emitted return. Only the next tail has
small enough y to meet the old station, and lies strictly beyond its
last possible high store column. -/
theorem travel_SR (L : Nat) (hL : 2 ≤ L) (p : Parity) (b v : Bool)
    (c : Nat) (hc : c < L) (a : Ent) (ha : a ∈ Tile.Construction.Travel.J.entsT p b v)
    (q : Pt) (hq : q ∈ trvCells (L-1)) :
    sx (32*(c:Int)) a.c ≠ up17 q := by
  obtain ⟨hay0,hay1,hax,-,-⟩ := station_bounds p b v a ha
  intro he
  have hx := congrArg (fun z : Pt => z.1) he
  have hy := congrArg (fun z : Pt => z.2.1) he
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [sx,up17,headCell,sh] at hx hy
    have hhigh : 16 ≤ a.c.2.1 := by omega
    have hax5 := hax hhigh
    omega
  · obtain ⟨t,ht,rfl⟩ := ht
    have hty : 2 ≤ t.2.1 := (show ∀ x ∈ tailC, 2 ≤ x.2.1 from by decide) t ht
    have htx := (Tile.Construction.Passes.Out.BtermLiftJ.tail_geom).2.1 t ht
    simp [sx,up17,sh] at hx hy
    have hhigh : 16 ≤ a.c.2.1 := by omega
    have hax5 := hax hhigh
    omega
  · obtain ⟨t,ht,rfl⟩ := hf
    have hty := (seg_y .first t ht).1
    simp [sx,up17,sh] at hy
    omega
  · obtain ⟨j,hj0,hjL,t,ht,rfl⟩ := hm
    have hty := (seg_y .middle t ht).1
    simp [sx,up17,sh] at hy
    omega
  · obtain ⟨t,ht,rfl⟩ := hh
    have hty := (head_box t ht).2.2.1
    simp [sx,up17,sh] at hy
    omega

/-- Exact source projection, retaining the reset-tail head and excluding
its prospective next LU. No parity, spelling or key is changed. -/
theorem travel_route_cells (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w.bits) =
        some (.live key))
    (turn : Fin 4) :
    ((SourcePiece.travelRoute w p mode key live).moves turn).map
      (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = trvCells (w.bits.length-1) := by
  have h := congrArg (List.map Tile.Construction.Passes.Lift.Lift1J.P3)
    (Tile.Construction.Travel.Consistent.route_positions w p mode key live turn)
  simp only [List.map_cons,List.map_map,Function.comp_def] at h
  change ((SourcePiece.travelRoute w p mode key live).moves turn).map
    (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = headCell (w.bits.length-1) ::
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (w.bits.length-1)).map
          (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) at h
  rw [Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyM_positions] at h
  exact h

end Tile.Construction.Travel.AdjacentConsistent



end

-- source: Tile.Construction.Arm.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

/-- The actual invariant fixes the native frame, including DELAY's
original entry frame and generation, without any occurrence metadata. -/
theorem at_frame_eq {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame} (hA : At n root bay s idx i ctx f) :
    f = fr n root bay s idx i := by
  obtain ⟨hidx,-,-,-,hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out => rw [hseg] at hcl; exact hcl.2.1
  | lift => rw [hseg] at hcl; exact hcl.1
  | trv j => rw [hseg] at hcl; exact hcl.1
  | tdm j => rw [hseg] at hcl; exact hcl.1
  | tdn => rw [hseg] at hcl; exact hcl.1
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,hf,hF,hg,-,-,-⟩ := hcl
    obtain ⟨-,hdz,-⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_leg n bay hidx hseg
    have hF0 : run.entryFrame = legFrame n
        (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s (legAt n bay idx)
            0 := by
      rw [hF]
      unfold fr
      simp
    rw [hf,Tile.Construction.Passes.Out.OutgoingFrames.delay_frame n run hF0 hdz,hg]
    rfl

/-- Extract the installed source box directly from the same branch proof
as o_envelope. No box or liveness assumption is exposed to its caller. -/
theorem at_source_local_box {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hA : At n root bay s idx i P.context f) (ha : a ∈ P.moves f.turn) :
    f = fr n root bay s idx i ∧ LocalBox n (segAt bay idx) (ptOf a.1) := by
  refine ⟨at_frame_eq hA,?_⟩
  obtain ⟨hidx,-,hlen,-,hcl⟩ := hA
  have hL : 1 ≤ P.context.word.bits.length := by
    rw [hlen]
    have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
    omega
  have hstd : (∀ run, P.context.kind ≠ .delay run) →
      Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1) := by
    intro hk
    have hb := Tile.Construction.Passes.Out.OutgoingEnvelope.std_piece_box P hk hL f.turn ha
    rw [hlen] at hb
    exact hb
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    rw [hcl.2.2.1] at hk
    cases hk
  | lift =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    rcases hcl.2 with ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ <;>
      rw [hp] at hk <;> cases hk
  | trv j =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,-,⟨p,hp⟩,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | tdm j =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,hi,p,hp,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | tdn =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,hi,p,hp,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,-,-,-,-,-,-⟩ := hcl
    have hk : P.context.kind = .delay run := by rw [hctx]
    have hrl : run.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
        rw [←hlen,hctx]
    have hb := Tile.Construction.Passes.Delay.Cube.delay_moves_box P run hk
      (by rw [hrl]; have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n; omega) f.turn
          ha
    rw [hrl] at hb
    change Tile.Construction.Passes.Delay.Cube.dlyBoxR n (ptOf a.1)
    exact hb

end Tile.Construction.Arm.Consistent



end

-- source: Tile.Construction.Passes.Delay.LegCrossConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LegCrossConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control (Mode Parity DState DKey delta)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh segC headPiece)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun StringMove)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

/-- Original first/middle segment coordinates, before any symbolic
repetition or translation. Their source payloads are not evaluated. -/
theorem segment_native_checked (first : Bool) :
    (Tile.Construction.Passes.Delay.SegmentGeometry.segmentPositions first).all
      (fun q => decide (Tile.Construction.Passes.Lift.Lift1J.P3 q + (-31,0,0) ∈
        segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- The emitted source head contains its actual gate, not a future LU. -/
theorem head_native_checked :
    Tile.Construction.Passes.Delay.StageGeometry.headGeom.all
      (fun q => decide (Tile.Construction.Passes.Lift.Lift1J.P3 q + (1,0,0) ∈
          headPiece.map Prod.fst)) = true := by decide

open Tile.Construction.Passes.Delay.StructuralRouteContinuation (continuingPiece segmentPiece nextLaunch)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

theorem middle_member (q : Tile.Construction.Passes.Lift.Lift1J.Pt) (hq : q ∈ segC .middle)
    (k m : Nat) (hk : 1 ≤ k) (hkm : k ≤ m) :
    q+sh k ∈ Tile.Construction.Passes.Out.BtermLiftJ.segsC m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,List.mem_append]
    by_cases he : k=m+1
    · exact Or.inl (List.mem_map.mpr ⟨q,hq,by rw [he]⟩)
    · exact Or.inr (ih (by omega))

/-- Exact retained source suffix: fork, reversed first/middle segments,
then the emitted gate head. Semantic labels and keys remain unrestricted;
only a source-derived width is required by this position-only helper. -/
theorem retained_tail_native (mu : Mode) (p : Parity) (k : DKey)
    (L : Nat) (hL : 2 ≤ L) (a : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ (continuingPiece mu p k 0 0 L).drop
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32*(L:Int)-1) 0
          k).length) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at ha
  simp only [zero_sub,zero_add,List.mem_append] at ha
  change Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
      Tile.Construction.Passes.Out.BtermLiftJ.headCell (L-1) ::
    Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases ha with (hf | hs) | hh
  · obtain rfl := List.mem_singleton.mp hf
    refine Or.inr (Or.inl ⟨(0,8,5),by decide,?_⟩)
    apply Prod.ext
    · simp [sh,Tile.Construction.Passes.Lift.Lift1J.P3,pos]; ring
    · apply Prod.ext <;> simp [sh,Tile.Construction.Passes.Lift.Lift1J.P3,pos]
  · obtain ⟨i,hi,hai⟩ := List.mem_flatMap.mp hs
    have hiL : i < L := List.mem_range.mp (List.mem_reverse.mp hi)
    rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift] at hai
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hai
    have hp : v.1 ∈ Tile.Construction.Passes.Delay.SegmentGeometry.segmentPositions
        (decide (i+1=L)) := by
      rw [←Tile.Construction.Passes.Delay.SegmentGeometry.segmentPiece_positions mu p k]
      exact List.mem_map_of_mem hv
    have hm := of_decide_eq_true
      (List.all_eq_true.mp (segment_native_checked (decide (i+1=L))) v.1 hp)
    have heq : Tile.Construction.Passes.Lift.Lift1J.P3
        (Tile.Checker.FiniteSingletonTrace.translateMove
        (pos ((-1+32*((i+1:Nat):Int))-31) 0 0) v).1 =
        (Tile.Construction.Passes.Lift.Lift1J.P3 v.1+(-31,0,0))+sh (i+1) := by
      apply Prod.ext
      · change ((-1+32*((i+1:Nat):Int))-31)+v.1 0 =
          (v.1 0+(-31))+(32*((i+1:Nat):Int)-1)
        ring
      · apply Prod.ext
        · change 0+v.1 1=(v.1 1+0)+0
          omega
        · change 0+v.1 2=(v.1 2+0)+0
          omega
    by_cases he : i+1=L
    · simp only [he,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by simpa only [he] using heq.symm⟩))
    · simp only [decide_eq_false_iff_not.mpr he,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (heq ▸ middle_member _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have hp : a.1 ∈ Tile.Construction.Passes.Delay.StageGeometry.headGeom := by
      rw [←Tile.Construction.Passes.Delay.StageGeometry.headPiece_positions mu p k
          (nextLaunch mu p k)]
      exact List.mem_map_of_mem hh
    have hm := of_decide_eq_true (List.all_eq_true.mp head_native_checked a.1 hp)
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    apply Prod.ext
    · simp [sh]
    · apply Prod.ext <;> simp [sh]

/-- Original rendered delayTail membership retains its exact full tile
until this projection. No future occurrence or altered return is supplied. -/
theorem delay_tail_native (run : DelayRun) (d : ∃ phase bit first final,
    run.key = .deposit phase bit first final)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true) (turn : Fin 4)
    (hL : 2 ≤ run.word.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.delayTail run d hc).moves turn) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ trvCells (run.word.bits.length-1) := by
  simp only [SourcePiece.moves,List.mem_map] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  exact retained_tail_native run.mode run.parity run.key _ hL v hv

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine NativeFrame RunContext RunKind)

open Tile.Construction.Passes.Lift.Lift1J (Ent Pt)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (up17)

theorem source_travel_geometry (P : SourcePiece) (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (hc : P.context=⟨w,.travel p mode⟩)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove) (ha : a ∈ P.moves turn) :
    TravelGeometry w p mode a.1 ∧
      Tile.Construction.Transport.PieceBoxRoutes.StdBox w.bits.length
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf a.1) := by
  cases P
  case travelStation w0 p0 mode0 c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.travel.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    have hp := List.mem_map_of_mem (f := Prod.fst) ha
    rw [Tile.Construction.Travel.Consistent.station_positions] at hp
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hp
    exact ⟨Or.inl ⟨c,e,he,by rw [←heq]; rfl⟩,
      Tile.Construction.Transport.PieceBoxStations.travelStation_box w0 p0 mode0 c turn ha⟩
  case travelRoute w0 p0 mode0 key live =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.travel.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    refine ⟨Or.inr ?_,Tile.Construction.Transport.PieceBoxRoutes.travelRoute_box w0 p0 mode0 key
        live (by omega) turn ha⟩
    rw [←Tile.Construction.Travel.AdjacentConsistent.travel_route_cells w0 p0 mode0 key live turn]
    exact List.mem_map_of_mem ha
  all_goals simp [SourcePiece.context] at hc

theorem tail_y_upper : ∀ q ∈ Tile.Construction.Passes.Out.BtermLiftJ.tailC, q.2.1 ≤ 8 := by
    decide

theorem first_y_upper : ∀ q ∈ segC .first, q.2.1 ≤ 18 := by decide

/-- The complete original TRAVEL route, not just its final station,
is low in its actual rightmost source strip. -/
theorem trv_right_strip (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ trvCells (L-1)) (hx : 32*(L:Int)-1 ≤ q.1) : q.2.1 ≤ 18 := by
  have hlen : L-1+1=L := by omega
  simp only [trvCells,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_cons,List.mem_append] at hq
  rcases hq with he | ht | hf | hm | hh
  · rw [he]
    simp [Tile.Construction.Passes.Out.BtermLiftJ.headCell,sh]
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have hy := tail_y_upper r hr
    simpa [sh] using (show r.2.1 ≤ 18 by omega)
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
    simpa [sh] using first_y_upper r hr
  · obtain ⟨j,hj1,hjL,r,hr,rfl⟩ := Tile.Construction.Passes.Out.BtermLiftJ.mem_segsC hm
    have hb := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .middle).2.1 r hr
    simp only [sh,Prod.fst_add,Prod.fst] at hx
    have hj : (j:Int) ≤ (L:Int)-1 := by omega
    omega
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
    have hrC : r ∈ Tile.Construction.Passes.Out.BtermLiftJ.headC := by
      unfold Tile.Construction.Passes.Out.BtermLiftJ.headC
      rw [List.map_append]
      exact List.mem_append_left _ hr
    have hb := Tile.Construction.Passes.Out.BtermLiftJ.head_geom.2.1 r hrC
    simp only [sh,Prod.fst_add,Prod.fst,Nat.cast_zero,mul_zero] at hx
    omega

/-- Source-derived old right-strip bound, preserving the original piece,
row state and emitted route. No geometric premise other than the strip is
exported beyond this private native helper. -/
theorem travel_right_strip (P : SourcePiece) (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (hc : P.context=⟨w,.travel p mode⟩)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove) (ha : a ∈ P.moves turn)
    (hx : 32*(w.bits.length:Int)-1 ≤ a.1 0) : a.1 1 ≤ 18 := by
  rcases (source_travel_geometry P w p mode hc turn hL a ha).1 with ⟨c,e,he,heq⟩ | hr
  · have hb := Tile.Construction.Travel.AdjacentConsistent.station_bounds p _ _ e he
    have hs := (Tile.Construction.Travel.J.allShapesT p _ _).slab e he
    have hX := congrArg Prod.fst heq
    have hY := congrArg (fun q : Pt => q.2.1) heq
    change a.1 0=e.c.1+32*(c.val:Int) at hX
    change a.1 1=e.c.2.1 at hY
    have hcL := c.isLt
    have hnot : ¬16 ≤ e.c.2.1 := by
      intro hhigh
      have he5 := hb.2.2.1 hhigh
      omega
    omega
  · exact trv_right_strip _ hL _ hr hx

theorem delay_station_geometry (run : DelayRun) (c : Fin run.word.bits.length)
    (turn : Fin 4) (a : StringMove) (ha : a ∈ (SourcePiece.delayStation run c).moves turn) :
    let st := Engine.stateAt (.delay run.initial) run.word.bits c.val
    ∃ e : Ent, e ∈ Tile.Construction.Travel.J.entsT run.parity run.word.bits[c.val]
      (delta st run.word.bits[c.val]).1 ∧
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1=sx (32*(c.val:Int)) e.c := by
  simp only [SourcePiece.moves,List.mem_map] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  have hp := delay_station_native run.mode run.parity _ _ v.1 (List.mem_map_of_mem hv)
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hp
  refine ⟨e,he,?_⟩
  rw [heq,Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt]
  apply Prod.ext
  · simp [Tile.Construction.Passes.Lift.Lift1J.P3,sx,Position.translate,pos,Matrix.vecHead,
      Matrix.vecTail,add_comm]
  · apply Prod.ext <;>
      simp [Tile.Construction.Passes.Lift.Lift1J.P3,sx,Position.translate,pos,Matrix.vecHead,
          Matrix.vecTail]

theorem delay_station_lower (run : DelayRun) (c : Fin run.word.bits.length)
    (turn : Fin 4) (a : StringMove) (ha : a ∈ (SourcePiece.delayStation run c).moves turn) :
    -1 ≤ a.1 1 := by
  obtain ⟨e,he,heq⟩ := delay_station_geometry run c turn a ha
  have hy := (Tile.Construction.Travel.AdjacentConsistent.station_bounds run.parity _ _ e he).1
  have hh := congrArg (fun q : Pt => q.2.1) heq
  change a.1 1=e.c.2.1 at hh
  omega

theorem delay_tail_lower (run : DelayRun)
    (d : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true) (turn : Fin 4)
    (hL : 2 ≤ run.word.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.delayTail run d hc).moves turn) : -1 ≤ a.1 1 := by
  simp only [SourcePiece.moves,List.mem_map] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at hv
  have hb := Tile.Construction.Passes.Delay.Cube.rest_box run.mode run.parity run.key _ (by omega)
      hv
  have hy := hb.2.2.1
  change 8 ≤ v.1 1 at hy
  change -1 ≤ v.1 1
  omega

theorem idle_prefix_lower (ph : Nat) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Delay.StageGeometry.serialPrefixPositions (.idle ph)) : 2 ≤
        q 1 := by
  have h : ∀ q ∈ Tile.Construction.Passes.Delay.StageGeometry.serialPrefixPositions (.idle 0), 2 ≤
      q 1 := by decide
  exact h q hq

theorem delay_idle_lower (run : DelayRun) (ph : Nat) (hk : run.key=.idle ph)
    (turn : Fin 4) (hL : 2 ≤ run.word.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.delayIdle run ph hk).moves turn) : -1 ≤ a.1 1 := by
  simp only [SourcePiece.moves,List.mem_map] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  rcases Tile.Construction.Passes.Delay.Cube.mem_continuing run.mode run.parity (.idle ph) _ hv with
      hp | hr
  · rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift] at hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    have hpos := List.mem_map_of_mem (f := Prod.fst) hu
    rw [Tile.Construction.Passes.Delay.StageGeometry.prefixPiece_positions] at hpos
    have hy := idle_prefix_lower ph u.1 hpos
    change -1 ≤ 0+u.1 1
    omega
  · have hb := Tile.Construction.Passes.Delay.Cube.rest_box run.mode run.parity (.idle ph) _
      (by omega) hr
    have hy := hb.2.2.1
    change 8 ≤ v.1 1 at hy
    change -1 ≤ v.1 1
    omega

/-- Actual repaired points cannot meet any old TRAVEL source at any
positive native +17 multiple. Its first cap is excluded by the actual x
strip before using y; it is not replaced by an old prefix cell. -/
theorem travel_new_shift_ne (P : SourcePiece) (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (hc : P.context=⟨w,.travel p mode⟩)
    (run : DelayRun) (d : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (hlen : run.word.bits.length=w.bits.length)
    (a b : StringMove) (ha : a ∈ P.moves turn)
    (hb : b ∈ (SourcePiece.delayNew run d).moves turn) (deltaY : Nat) (hd : 1 ≤ deltaY) :
    a.1 ≠ pos 0 (17*(deltaY:Int)) 0+b.1 := by
  have hbox := (source_travel_geometry P w p mode hc turn hL a ha).2
  have hxmax := hbox.2.1
  change a.1 0 ≤ 32*(w.bits.length:Int) at hxmax
  have hs := Tile.Construction.Passes.Delay.CrossConsistent.repaired_new_slices run d turn
      (by omega) b hb
  rw [hlen] at hs
  intro he
  have hx := congrFun he (0:Fin 3)
  have hy := congrFun he (1:Fin 3)
  change a.1 0=0+b.1 0 at hx
  change a.1 1=17*(deltaY:Int)+b.1 1 at hy
  have hstrip : b.1 0=32*(w.bits.length:Int)-1 ∨ b.1 0=32*(w.bits.length:Int) := by omega
  have hnew : 2 ≤ b.1 1 := by rcases hstrip with hh | hh; exact (hs.2.1 hh).1; exact (hs.2.2 hh).1
  have hold := travel_right_strip P w p mode hc turn hL a ha (by omega)
  omega

theorem zero_not_idle (run : DelayRun) (hg : run.generation=0)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits) (ph : Nat) :
        run.key ≠ .idle ph := by
  have hs := (Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hw.1 hw.2).1 0
      (by have := hw.2; omega)
  have hzero : Tile.Construction.Passes.Delay.Transducer.phasePass 0=0 := rfl
  rw [hzero] at hs
  intro hk
  rw [Tile.Construction.Passes.Delay.Generation.run_key_eq,hg] at hk
  have hh := hs.symm.trans hk
  cases hh

theorem delay_lower_or_new (Q : SourcePiece) (run : DelayRun)
    (hc : Q.context=⟨run.word,.delay run⟩) (turn : Fin 4)
    (hL : 2 ≤ run.word.bits.length) (b : StringMove) (hb : b ∈ Q.moves turn) :
    -1 ≤ b.1 1 ∨ ∃ d : (∃ ph bit first final, run.key=.deposit ph bit first final),
      Q=SourcePiece.delayNew run d := by
  cases Q
  case delayStation r c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hc
    have hr : r=run := hc.2
    subst r
    exact Or.inl (delay_station_lower run c turn b hb)
  case delayIdle r ph hk =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hc
    have hr : r=run := hc.2
    subst r
    exact Or.inl (delay_idle_lower run ph hk turn hL b hb)
  case delayNew r d =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hc
    have hr : r=run := hc.2
    subst r
    exact Or.inr ⟨d,rfl⟩
  case delayTail r d hcont =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hc
    have hr : r=run := hc.2
    subst r
    exact Or.inl (delay_tail_lower run d hcont turn hL b hb)
  all_goals simp [SourcePiece.context] at hc

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr cK mk0 wTrv)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Travel.RouteOK (modeAt)

theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b he
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel he

theorem shift_shift (f : NativeFrame) (a b : Position 3) :
    (f.shift a).shift b=f.shift (a+b) :=
  congrArg (fun origin => (⟨origin,f.turn⟩ : NativeFrame))
    (Tile.Construction.Tower.PredSeams.frame_shift_place f a b)

theorem fr_shift_zero (n : Nat) (root : Root) (bay : Fin 3)
    (s idx i j : Nat) (hz : (legAt n bay idx).dz=0) :
    (fr n root bay s idx i).shift (pos 0 (17*((j:Int)-i)) 0)=fr n root bay s idx j := by
  have hh := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n
    (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s (legAt n bay idx) (i:Int)
        ((j:Int)-i)
  have hi : (i:Int)+((j:Int)-i)=j := by ring
  simpa only [fr,hz,zero_mul,hi] using hh

theorem parity_inj : Function.Injective (fun p : Parity => p.toBool) := by
  intro p q he
  cases p <;> cases q <;> cases he <;> rfl

theorem tdm_station_high_checked (p b : Bool) :
    ((Tile.Construction.Passes.Tdn.StructJ.entsN p b).filter (fun e => decide (16 ≤ e.c.2.1))).all
      (fun e => decide (plus7 e.c ∈ (Tile.Construction.Travel.J.entsT
          (Tile.Construction.Passes.Tdn.StructJ.par p) b b).map Ent.c)) = true := by
  cases p <;> cases b <;> decide

/-- The actual outer negative shear is inverted only above both crossing
bands. Original north17 bridges and actual read/write bits remain present. -/
theorem tdm_station_high_unsheared (p b : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b) (hy : 16 ≤ e.c.2.1) :
    plus7 e.c ∈ (Tile.Construction.Travel.J.entsT (Tile.Construction.Passes.Tdn.StructJ.par p) b
        b).map Ent.c := by
  exact of_decide_eq_true (List.all_eq_true.mp (tdm_station_high_checked p b) e
    (List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩))

theorem negative_tail_high_checked :
    Tile.Construction.Passes.Tdn.RouteJ.cT.all (fun q => decide (q.2.1 < 16)) = true := by decide

theorem negative_segment_high_checked (first : Bool) :
    ((Tile.Construction.Passes.Tdn.RouteJ.cS first).filter (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (plus7 q + (-31,0,0) ∈ segC (if first then .first else .middle))) =
          true := by
  cases first <;> decide

/-- Only eH is emitted: the reference LU at y18 is deliberately absent. -/
theorem negative_head_high_checked :
    ((Tile.Construction.Passes.Tdn.RouteJ.eH.map Tile.Construction.Passes.Tdn.RouteJ.EntR.c).filter
      (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (plus7 q + (1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide

theorem high_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (16 ≤ q.2.1))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : 16 ≤ q.2.1) : F q :=
  of_decide_eq_true (List.all_eq_true.mp h q
    (List.mem_filter.mpr ⟨hq,by simpa only [decide_eq_true_eq] using hy⟩))

theorem plus7_offset (q : Pt) (k : Nat) :
    plus7 (q+Tile.Construction.Passes.Tdn.RouteJ.sh32 k)=(plus7 q+(-31,0,0))+sh (k+1) := by
  apply Prod.ext
  · simp [plus7,Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]; ring
  · apply Prod.ext <;> simp [plus7,Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]

/-- Symbolic inverse shear on the original emitted routeBody. Arbitrary
source spelling and full tiles are retained until position projection;
no prospective LU is added on either side. -/
theorem tdm_route_high_unsheared (L : Nat) (hL : 2 ≤ L)
    {Label : Type} [DecidableEq Label]
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 Label)
    (a : PhysicalMove 3 Label) (ha : a ∈ Tile.Construction.Passes.Tdn.RouteJ.routeBody M L)
    (hy : 16 ≤ a.1 1) : plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,Tile.Construction.Passes.Tdn.RouteJ.segG,
      List.mem_append,
    List.mem_map,List.mem_flatMap,List.mem_reverse,List.mem_range] at ha
  change plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ∈
    Tile.Construction.Passes.Out.BtermLiftJ.headCell (L-1) ::
        Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases ha with ⟨e,he,rfl⟩ | ⟨i,hi,⟨e,he,rfl⟩⟩ | ⟨e,he,rfl⟩
  · have hb := of_decide_eq_true (List.all_eq_true.mp negative_tail_high_checked e.c
      (List.mem_map.mpr ⟨e,he,rfl⟩))
    change e.c.2.1 < 16 at hb
    change 16 ≤ e.c.2.1+0 at hy
    omega
  · have hq : e.c ∈ Tile.Construction.Passes.Tdn.RouteJ.cS (decide (i+1=L)) :=
      List.mem_map.mpr ⟨e,List.mem_append.mpr he,rfl⟩
    have hhigh : 16 ≤ e.c.2.1 := by
      change 16 ≤ e.c.2.1+0 at hy
      omega
    have hm := high_member (negative_segment_high_checked (decide (i+1=L))) hq hhigh
    have hoff := plus7_offset e.c i
    have hpos : Tile.Construction.Passes.Lift.Lift1J.P3
        (Tile.Construction.Passes.Tdn.RouteJ.mvS M (Tile.Construction.Passes.Tdn.RouteJ.sh32 i)
        e).1 =
        e.c+Tile.Construction.Passes.Tdn.RouteJ.sh32 i := by rfl
    rw [hpos,hoff]
    by_cases heq : i+1=L
    · simp only [heq,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by rw [heq]⟩))
    · simp only [decide_eq_false_iff_not.mpr heq,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (middle_member _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have hq : e.c ∈ Tile.Construction.Passes.Tdn.RouteJ.eH.map
      Tile.Construction.Passes.Tdn.RouteJ.EntR.c := List.mem_map.mpr ⟨e,he,rfl⟩
    have hhigh : 16 ≤ e.c.2.1 := by
      change 16 ≤ e.c.2.1+0 at hy
      omega
    have hm := high_member negative_head_high_checked hq hhigh
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    symm
    change plus7 (e.c+Tile.Construction.Passes.Tdn.RouteJ.sh32 0)=(plus7 e.c+(1,0,0))+sh 0
    apply Prod.ext
    · simp [plus7,Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]
    · apply Prod.ext <;> simp [plus7,Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]

theorem tdm_high_geometry (P : SourcePiece) (w : WordVersion)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (hc : P.context=⟨w,.tdm j mu p⟩)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ P.moves turn) (hy : 16 ≤ a.1 1) :
    TdmNativeGeometry w p (plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)) := by
  cases P
  case tdmStation w0 j0 mu0 p0 c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.tdm.injEq] at hc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hc
    have hp := List.mem_map_of_mem (f := Prod.fst) ha
    rw [Tile.Construction.Passes.Tdm.TdnConsistent.tdmStation_positions] at hp
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hp
    have hpos : Tile.Construction.Passes.Lift.Lift1J.P3 a.1=sx (32*(c.val:Int)) e.c := by
        rw [←heq]; rfl
    have hyE : 16 ≤ e.c.2.1 := by
      have hh := congrArg (fun q : Pt => q.2.1) hpos
      change a.1 1=e.c.2.1 at hh
      omega
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp (tdm_station_high_unsheared p0 _ e he hyE)
    refine Or.inl ⟨c,z,hz,?_⟩
    rw [hpos]
    change sx (32*(c.val:Int)) (plus7 e.c)=sx (32*(c.val:Int)) z.c
    rw [hze]
  case tdmRoute w0 j0 mu0 p0 =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.tdm.injEq] at hc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hc
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨v,hv,rfl⟩ := ha
    exact Or.inr (tdm_route_high_unsheared _ hL _ v hv hy)
  all_goals simp [SourcePiece.context] at hc

theorem tdm_high_right_strip (w : WordVersion) (p : Bool) (q : Pt)
    (hL : 2 ≤ w.bits.length) (hq : TdmNativeGeometry w p q)
    (hx : 32*(w.bits.length:Int)-1 ≤ q.1) : q.2.1 ≤ 18 := by
  rcases hq with ⟨c,e,he,rfl⟩ | hr
  · have hb := Tile.Construction.Travel.AdjacentConsistent.station_bounds
      (Tile.Construction.Passes.Tdn.StructJ.par p) _ _ e he
    have hs := (Tile.Construction.Travel.J.allShapesT (Tile.Construction.Passes.Tdn.StructJ.par p) _
        _).slab e he
    have hc := c.isLt
    change 32*(w.bits.length:Int)-1 ≤ e.c.1+32*(c.val:Int) at hx
    change e.c.2.1 ≤ 18
    by_contra hn
    have he5 := hb.2.2.1 (by omega)
    omega
  · exact trv_right_strip _ hL q hr hx

theorem plus7_collision (a b : StringMove)
    (he : a.1=pos 0 17 (-7)+b.1) :
    plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=up17
        (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
  rw [he]
  apply Prod.ext
  · simp [plus7,Tile.Construction.Passes.Lift.Lift1J.P3,up17,pos,Pi.add_apply]
  · apply Prod.ext
    · simp [plus7,Tile.Construction.Passes.Lift.Lift1J.P3,up17,pos,Pi.add_apply,add_comm]
    · simp [plus7,Tile.Construction.Passes.Lift.Lift1J.P3,up17,pos,Pi.add_apply]

theorem tdm_new_shift_ne (P : SourcePiece) (w : WordVersion)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (hc : P.context=⟨w,.tdm j mu p⟩)
    (run : DelayRun) (d : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (hlen : run.word.bits.length=w.bits.length)
    (a b : StringMove) (ha : a ∈ P.moves turn)
    (hb : b ∈ (SourcePiece.delayNew run d).moves turn)
    (hxmax : a.1 0 ≤ 32*(w.bits.length:Int)) (gap : Nat) (hgap : 1 ≤ gap) (z : Int) :
    a.1 ≠ pos 0 (17*(gap:Int)) z+b.1 := by
  have hs := Tile.Construction.Passes.Delay.CrossConsistent.repaired_new_slices run d turn
      (by omega) b hb
  rw [hlen] at hs
  intro he
  have hx := congrFun he (0:Fin 3)
  have hy := congrFun he (1:Fin 3)
  change a.1 0=0+b.1 0 at hx
  change a.1 1=17*(gap:Int)+b.1 1 at hy
  have hstrip : b.1 0=32*(w.bits.length:Int)-1 ∨ b.1 0=32*(w.bits.length:Int) := by omega
  have hnew : 2 ≤ b.1 1 := by
    rcases hstrip with hh | hh
    · exact (hs.2.1 hh).1
    · exact (hs.2.2 hh).1
  have hhigh : 16 ≤ a.1 1 := by omega
  have hg := tdm_high_geometry P w j mu p hc turn hL a ha hhigh
  have hold := tdm_high_right_strip w p _ hL hg (by change _ ≤ a.1 0; omega)
  change a.1 1 ≤ 18 at hold
  omega

theorem tdm_delay_zero_local_ne (P Q : SourcePiece) (w : WordVersion)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (hc : P.context=⟨w,.tdm j mu p⟩)
    (run : DelayRun) (hQ : Q.context=⟨run.word,.delay run⟩)
    (hg : run.generation=0) (hw : Tile.Construction.Passes.Delay.Generation.Stoppable
        run.original.bits)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (hbits : run.word.bits=w.bits) (hpar : run.parity=(Tile.Construction.Passes.Tdn.StructJ.par
        p).flip)
    (a b : StringMove) (ha : a ∈ P.moves turn) (hb : b ∈ Q.moves turn)
    (hxmax : a.1 0 ≤ 32*(w.bits.length:Int)) : a.1 ≠ pos 0 17 (-7)+b.1 := by
  have hlen : run.word.bits.length=w.bits.length := congrArg List.length hbits
  cases Q
  case delayStation r c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    intro he
    have hlo := delay_station_lower run c turn b hb
    have hy := congrFun he (1:Fin 3)
    change a.1 1=17+b.1 1 at hy
    have hga := tdm_high_geometry P w j mu p hc turn hL a ha (by omega)
    obtain ⟨z,hz,hbz⟩ := delay_station_geometry run c turn b hb
    rw [hpar] at hz
    have hpt := plus7_collision a b he
    rw [hbz] at hpt
    rcases hga with ⟨d,x,hx,hax⟩ | haR
    · have hread : d.val=c.val → run.word.bits[c.val]=w.bits[d.val] := by
        intro hdc
        simp only [hbits,hdc]
      rw [hax] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne
          (Tile.Construction.Passes.Tdn.StructJ.par p)
        _ _ _ _ x z hx hz _ _ hread hpt
    · exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL
        (Tile.Construction.Passes.Tdn.StructJ.par p).flip
        _ _ c.val (by rw [←hlen]; exact c.isLt) z hz _ haR hpt
  case delayIdle r ph hk =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    exact False.elim (zero_not_idle run hg hw ph hk)
  case delayNew r d =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    simpa only [Nat.cast_one,mul_one] using
      tdm_new_shift_ne P w j mu p hc run d turn hL hlen a b ha hb hxmax 1 le_rfl (-7)
  case delayTail r d hcont =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    intro he
    have hlo := delay_tail_lower run d hcont turn (by rw [hlen]; exact hL) b hb
    have hy := congrFun he (1:Fin 3)
    change a.1 1=17+b.1 1 at hy
    have hga := tdm_high_geometry P w j mu p hc turn hL a ha (by omega)
    have hbR := delay_tail_native run d hcont turn (by rw [hlen]; exact hL) b hb
    rw [hlen] at hbR
    have hpt := plus7_collision a b he
    rcases hga with ⟨c,x,hx,hax⟩ | haR
    · rw [hax] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL
          (Tile.Construction.Passes.Tdn.StructJ.par p)
        _ _ c.val c.isLt x hx _ hbR hpt
    · exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt
  all_goals simp [SourcePiece.context] at hQ

theorem tdm_incoming_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    (ht : segAt bay idx=.tdm stage) (hd : segAt bay (idx+1)=.dly stage)
    (hA : At n root bay s idx i ctx f) (hB : At n root bay s (idx+1) j ctx' g) :
    g=f.shift (pos 0 (17*(3+(j:Int)-i)) (-7*(3-(i:Int)))) := by
  obtain ⟨hhi,hz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hA.1 ht
  obtain ⟨_,hz',_⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_leg n bay hB.1 hd
  have h0 := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n
    (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s (legAt n bay idx) (i:Int)
        (2-(i:Int))
  have h1 := Tile.Construction.Passes.Out.OutgoingEnvelope.seam' n root bay s hB.1
    (Tile.Construction.Passes.Out.OutgoingEnvelope.not_dly_tdm ht) (by rw [hhi]; rfl) hz
  have h2 := fr_shift_zero n root bay s (idx+1) 0 j hz'
  have hi : (i:Int)+(2-(i:Int))=2 := by ring
  simp only [hz,hi] at h0
  have h0' : (fr n root bay s idx i).shift (pos 0 (17*(2-(i:Int))) (-7*(2-(i:Int))))=
      fr n root bay s idx 2 := by simpa only [fr,Nat.cast_ofNat] using h0
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
      Tile.Construction.Arm.Consistent.at_frame_eq hB]
  calc
    fr n root bay s (idx+1) j=(fr n root bay s (idx+1) 0).shift (pos 0 (17*(j:Int)) 0) := by
      simpa only [Nat.cast_zero,sub_zero] using h2.symm
    _=((fr n root bay s idx 2).shift (pos 0 17 (-7))).shift (pos 0 (17*(j:Int)) 0) := by rw [h1]
    _=(((fr n root bay s idx i).shift (pos 0 (17*(2-(i:Int))) (-7*(2-(i:Int))))).shift
        (pos 0 17 (-7))).shift (pos 0 (17*(j:Int)) 0) := by rw [h0']
    _=(fr n root bay s idx i).shift _ := by
      rw [shift_shift,shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

/-- The original TDM2-to-DELAY leg interface. Both words, parity, final
and initial pass indices and the real negative-z frame shift are derived
from the same rooted At clauses, without a new handoff or bit premise. -/
theorem tdm_delay_legs_source_ne_proof
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (ht : segAt bay idx=.tdm stage) (hd : segAt bay (idx+1)=.dly stage)
    (hA : At n root bay s idx i P.context f) (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by
  have hclA := hA.2.2.2.2
  rw [ht] at hclA
  obtain ⟨_,hi3,p,hkind,hbitsA⟩ := hclA
  have hcP : P.context=⟨P.context.word,.tdm ⟨i,hi3⟩ false p⟩ :=
    congrArg (fun k => RunContext.mk P.context.word k) hkind
  have hclB := hB.2.2.2.2
  rw [hd] at hclB
  obtain ⟨run,hctxB,_,_,hgen,_,hbitsOriginal,_⟩ := hclB
  have hBrun : At n root bay s (idx+1) j ⟨run.word,.delay run⟩ g := by
    simpa only [←hctxB] using hB
  obtain ⟨_,_,_,hstop,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data
      run g hBrun
  have hL : 2 ≤ P.context.word.bits.length := by
    rw [hA.2.2.1]
    exact Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
  have hlen : run.word.bits.length=P.context.word.bits.length := by
    have hh := hB.2.2.1
    rw [hctxB] at hh
    exact hh.trans hA.2.2.1.symm
  have hf := tdm_incoming_frames ht hd hA hB
  have hturn : g.turn=f.turn := by rw [hf]; rfl
  have hb' : b ∈ Q.moves f.turn := by simpa only [hturn] using hb
  let gap : Nat := 3+j-i
  have hgap : 1 ≤ gap := by dsimp [gap]; omega
  have hcast : (gap:Int)=3+(j:Int)-i := by dsimp [gap]; omega
  have hstd := (Tile.Construction.Arm.Consistent.at_source_local_box hA ha).2
  rw [ht] at hstd
  have hxmax := hstd.2.1
  change a.1 0 ≤ 32*(Tile.Construction.Model.Scale.wordLengthR5 n:Int) at hxmax
  rw [←hA.2.2.1] at hxmax
  intro he
  rw [hf,Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := place_inj f he
  rw [←hcast] at hp
  have hlow : -1 ≤ b.1 1 := by
    rcases delay_lower_or_new Q run hctxB f.turn (by rw [hlen]; exact hL) b hb' with hlo | ⟨d,rfl⟩
    · exact hlo
    · exact False.elim (tdm_new_shift_ne P P.context.word ⟨i,hi3⟩ false p hcP
        run d f.turn hL hlen a b ha hb' hxmax gap hgap _ hp)
  have hold := hstd.2.2.2.1
  change a.1 1 ≤ 25 at hold
  have hy := congrFun hp (1:Fin 3)
  change a.1 1=17*(gap:Int)+b.1 1 at hy
  have hgap1 : gap=1 := by omega
  have hfinal : i=2 ∧ j=0 := by dsimp [gap] at hgap1; constructor <;> omega
  obtain ⟨rfl,rfl⟩ := hfinal
  have hg : run.generation=0 := hgen
  have hbits : run.word.bits=P.context.word.bits := by
    change Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation=_
    rw [hg]
    change run.original.bits=_
    exact hbitsOriginal.trans hbitsA.symm
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hkind] at hparA
  rw [hctxB] at hparB
  change p=_ at hparA
  change run.entryParity.toBool=_ at hparB
  have hstep : Tile.Construction.Passes.Out.OutgoingEnvelope.phi n bay (idx+1) 0=
      Tile.Construction.Passes.Out.OutgoingEnvelope.phi n bay idx 2+1 := by
    simp only [Tile.Construction.Passes.Out.OutgoingEnvelope.phi,
        Tile.Construction.Passes.Out.OutgoingEnvelope.phiBase_succ n bay hA.1,
      ht,hd,Tile.Construction.Passes.Out.OutgoingEnvelope.segFlips,
          Tile.Construction.Passes.Out.OutgoingEnvelope.passFlips,Nat.add_zero]
  rw [hstep] at hparB
  have hpar0 : run.parity=run.entryParity := by simp [DelayRun.parity,hg]
  have hpar : run.parity=(Tile.Construction.Passes.Tdn.StructJ.par p).flip := by
    apply parity_inj
    change run.parity.toBool=(Tile.Construction.Passes.Tdn.StructJ.par p).flip.toBool
    rw [hpar0,Tile.Construction.Passes.Out.OutgoingEnvelope.toBool_flip']
    have hpb : (Tile.Construction.Passes.Tdn.StructJ.par p).toBool=p := by cases p <;> rfl
    rw [hpb]
    exact hparB.trans (Tile.Construction.Passes.Out.OutgoingEnvelope.bit_flip hparA).symm
  apply tdm_delay_zero_local_ne P Q P.context.word ⟨2,hi3⟩ false p hcP run hctxB hg
    hstop f.turn hL hbits hpar a b ha hb' hxmax
  norm_num only [hgap1,Nat.cast_one,mul_one,Nat.cast_ofNat,sub_self,sub_zero] at hp
  exact hp

end Tile.Construction.Passes.Delay.LegCrossConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.LegCrossConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control (Mode Parity DState DKey delta) in
open Tile.Construction.Passes.Out.BtermLiftJ (P sh segC headPiece) in
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun StringMove) in
open Tile.Construction.Travel.AdjacentConsistent (trvCells) in
open Tile.Construction.Passes.Delay.StructuralRouteContinuation (continuingPiece segmentPiece nextLaunch) in
open Tile.Construction.Travel.AdjacentConsistent (trvCells) in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine NativeFrame RunContext RunKind) in
open Tile.Construction.Passes.Lift.Lift1J (Ent Pt) in
open Tile.Construction.Chain.LiftOutBox (sx) in
open Tile.Construction.Travel.AdjacentConsistent (up17) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr cK mk0 wTrv) in
open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt) in
open Tile.Construction.Travel.Word (stageVal chainVals slot) in
open Tile.Construction.Passes.Fan.StructuralWord (chainId) in
open Tile.Construction.Travel.RouteOK (modeAt) in
theorem solution :
    ∀ {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (ht : segAt bay idx=.tdm stage) (hd : segAt bay (idx+1)=.dly stage)
    (hA : At n root bay s idx i P.context f) (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn),
    f.place a.1 ≠ g.place b.1 :=
  @Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_delay_legs_source_ne_proof
end
