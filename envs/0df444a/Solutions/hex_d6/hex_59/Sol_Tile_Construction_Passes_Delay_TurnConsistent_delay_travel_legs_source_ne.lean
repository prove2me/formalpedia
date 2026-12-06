-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.TurnConsistent.delay_travel_legs_source_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:17:27.382008+00:00
-- url     : https://prove2.me/submissions/f0148e22-4579-46b0-9e26-f063618ecb7c

import Theorems.hex_f1.hex_48.Thm_Tile_Construction_Passes_Delay_Cube_delay_moves_box
import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
import Theorems.hex_69.hex_80.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_std_piece_box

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

theorem outsBefore_le_last (w : List Bool) (g : ℕ) (hg : g ≤ phasePass (w.length - 1)) :
    outsBefore g ≤ w.length - 1 := by
  unfold phasePass outsBefore at *; omega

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

-- source: Tile.Construction.Passes.Delay.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.Core

/-- The eight semantic reader roles satisfy the actual station extent. -/
theorem reader_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ readerPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

/-- The fixed source guide has 63 interior positions. This finite terminal
geometry check concerns those positions only, not a stock or route census. -/
theorem guide_point_geometry :
    ∀ i : Fin 63,
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i;
      -1 ≤ a.1 ∧ a.1 ≤ 31 ∧
      (a.1 = -1 → a.2.2 ≤ 2 ∧ pos a.1 a.2.1 a.2.2 ≠ pos (-1) 1 0) ∧
      (a.1 = 31 → pos a.1 a.2.1 a.2.2 = pos 31 1 0 ∨ 6 ≤ a.2.2) := by
  decide

theorem guide_geometry (μ : Mode) (p : Parity) (next : DState)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ guidePiece μ p next) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact guide_point_geometry i

/-- The bounded source return polylines have this x-range, independently of
state labels and stock. -/
theorem returnPoint_x_bounds :
    ∀ (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length),
      3 ≤ (returnPoint p w i).1 ∧ (returnPoint p w i).1 ≤ 6 := by
  decide

/-- The source store's horizontal footprint is confined to x = -1, 0, 1, 2. -/
theorem rawStore_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ rawStorePiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | even =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos]
      | odd =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;> simp [pos]
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos]
  · cases p with
    | even =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos]
    | odd =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos]

theorem rawStore_low_face (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ rawStorePiece μ p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | even =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos] at hlo
      | odd =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;>
            cases b <;> simp [sourceStartY, pos] at hlo ⊢
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos] at hlo ⊢
  · cases p with
    | even =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos] at hlo
    | odd =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos] at hlo ⊢

theorem northShift_low_face (y : Int) (hy : 2 ≤ y)
    (r : Position 3) (hx : r 0 = -1) (hz : r 2 ≤ 2)
    (hne : r ≠ pos (-1) 1 0) :
    (northShift y r) 2 ≤ 2 ∧ northShift y r ≠ pos (-1) 1 0 := by
  constructor
  · simpa [northShift, pos] using hz
  · intro heq
    have hy' := congrArg (fun q : Position 3 => q 1) heq
    have hz' := congrArg (fun q : Position 3 => q 2) heq
    simp [northShift, pos] at hy' hz'
    by_cases hc : y ≤ r 1
    · simp [hc] at hy'
      omega
    · simp [hc] at hy'
      apply hne
      funext axis
      fin_cases axis <;> simp [pos, hx, hy', hz']

theorem nativeStore_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStorePiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hx := rawStore_x_bounds μ p s b a ha
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · rw [hc] at hx
    simp only [hc, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, storeX, pos]
    · subst q
      simpa [northShift, pos] using hx
  · simp only [hc, ↓reduceIte, List.mem_singleton] at hqa
    subst q
    simpa [northShift, pos] using hx

theorem nativeStore_low_face (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStorePiece μ p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hy : 2 ≤ sourceStoreY (delta s b).1 := by
    cases (delta s b).1 <;> simp [sourceStoreY]
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp [hc] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, sourceStoreY, pos] at hlo ⊢
    · subst q
      have hrawx : a.1 0 = -1 := by
        rw [hc]
        simpa [northShift, pos] using hlo
      obtain ⟨hz, hne⟩ := rawStore_low_face μ p s b a ha hrawx
      simpa [hc] using northShift_low_face _ hy a.1 hrawx hz hne
  · simp [hc] at hqa
    subst q
    have hrawx : a.1 0 = -1 := by simpa [northShift, pos] using hlo
    obtain ⟨hz, hne⟩ := rawStore_low_face μ p s b a ha hrawx
    exact northShift_low_face _ hy a.1 hrawx hz hne

theorem nativeReturnPath_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeReturnPath μ p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 6 := by
  unfold nativeReturnPath at hq
  obtain ⟨i, _, hqi⟩ := List.mem_flatMap.mp hq
  have hx := returnPoint_x_bounds p (delta s b).1 i
  by_cases hc : crossesDown p (delta s b).1 i
  · simp [hc] at hqi
    rcases hqi with h | h
    · subst q
      simpa [northShift, pos] using hx
    · subst q
      cases p <;> simp [returnBridge, pos]
  · simp [hc] at hqi
    subst q
    simpa [northShift, pos] using hx

theorem nativeReturn_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeReturnPiece μ p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeReturnPiece at hq
  rcases List.mem_append.mp hq with hpath | htail
  · have hx := nativeReturnPath_x_bounds μ p s b q hpath
    omega
  · obtain ⟨a, ha, heq⟩ := List.mem_map.mp htail
    subst q
    cases p <;> simp [evenLoTail, oddLoTail, pos] at ha ⊢
    · rcases ha with h | h | h <;> subst a <;> simp [pos]
    · subst a; simp [pos]

theorem nativeStation_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStationPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hreader | hstore
    · exact reader_geometry μ p s b q hreader
    · have hx := nativeStore_x_bounds μ p s b q hstore
      refine ⟨hx.1, by omega, ?_, ?_⟩
      · intro hlow
        exact nativeStore_low_face μ p s b q hstore hlow
      · intro hhigh
        omega
  · have hx := nativeReturn_x_bounds μ p s b q hreturn
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hlow
      omega
    · intro hhigh
      omega

theorem localMoves_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ localMoves μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  change q ∈ stationPiece μ p s b at hq
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hnative | hguide
    · exact nativeStation_geometry μ p s b q hnative
    · exact guide_geometry μ p (delta s b).2 q hguide
  · simp at hfork
    subst q
    simp [pos]

end Tile.Construction.Passes.Delay.Driver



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

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

/-- The actual controller supplies both the coordinate offset bounds and
the exceptional first/final conditions needed by stage geometry. -/
theorem keyOf_deposit_conditions (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
    (first = true → depositOffset ph = 17) ∧
    (final = true → bit = true ∧ first = false) := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hh : n.val = ph ∧ held = bit ∧ f = first ∧ (!seen) = final := by
        simpa only [DKey.deposit.injEq] using heq
      rcases hh with ⟨hph,hbit,hfirst,hfinal⟩
      subst ph; subst bit; subst first; subst final
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      have hb := depositOffset_bounds n hv.1
      refine ⟨hb.1,hb.2,?_,?_⟩
      · intro hf
        have hn : n.val = 0 := by simpa [hf] using hv.2
        simp [depositOffset,hn]
      · intro hfinal
        cases f <;> cases held <;> cases seen <;> simp_all

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (cleanAfter cleanCorners)

theorem natAbs_nonpos (z : Int) (hz : z ≤ 0) :
    (z.natAbs : Int) = -z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]

/-- A signed unit-step index lies in its source-open integer interval. -/
theorem step_mem (a b : Int) (i : Nat) (hi : i < (b-a).natAbs) :
    InSegment a b (a + (if 0 < b-a then 1 else -1) * ((i+1 : Nat) : Int)) := by
  have hiZ : (i : Int) < ((b-a).natAbs : Int) := by omega
  by_cases hp : 0 < b-a
  · rw [Int.natAbs_of_nonneg (show 0 ≤ b-a by omega)] at hiZ
    simp only [if_pos hp, one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inl ⟨by omega, by omega⟩
  · rw [natAbs_nonpos (b-a) (by omega)] at hiZ
    simp only [if_neg hp, neg_one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inr ⟨by omega, by omega⟩

/-- Membership is bounded on the varying coordinate, with the other two
coordinates fixed. The source endpoint is excluded even on descending runs. -/
theorem axisSegment_mem (a b q : Pt) (hq : q ∈ axisSegment a b) :
    if a.1 ≠ b.1 then q.2 = a.2 ∧ InSegment a.1 b.1 q.1
    else if a.2.1 ≠ b.2.1 then
      q.1 = a.1 ∧ q.2.2 = a.2.2 ∧ InSegment a.2.1 b.2.1 q.2.1
    else q.1 = a.1 ∧ q.2.1 = a.2.1 ∧ InSegment a.2.2 b.2.2 q.2.2 := by
  by_cases hx : a.1 = b.1
  · by_cases hy : a.2.1 = b.2.1
    · simp only [axisSegment, ← hx, ← hy, sub_self, ne_eq, not_true_eq_false,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.2 b.2.2 i (List.mem_range.mp hi)
    · have hy' : b.2.1 - a.2.1 ≠ 0 := by omega
      simp only [axisSegment, ← hx, sub_self, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hq
      rw [if_pos hy'] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.1 b.2.1 i (List.mem_range.mp hi)
  · have hx' : b.1 - a.1 ≠ 0 := by omega
    simp only [axisSegment, bne_iff_ne] at hq
    rw [if_pos hx'] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    simpa [hx] using step_mem a.1 b.1 i (List.mem_range.mp hi)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (prefixPoints tailPoints excursionPoints depositOffset)

end Tile.Construction.Passes.Delay.PrefixGeometry



end

-- source: Tile.Construction.Passes.Delay.DepositRepairGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners cleanCorners)

open Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Delay.PrefixAdjacency

theorem corners_aligned (v : Int) (bit first final : Bool)
    (hf : final = true → bit = true ∧ first = false) :
    List.IsChain Aligned (corners v bit first final) := by
  cases final with
  | false => cases first <;>
      simp [corners, repairedExcursionCorners, excursionCorners, translate,
        List.isChain_cons_cons, Aligned] <;> omega
  | true => obtain ⟨rfl,rfl⟩ := hf rfl
            simp [corners, repairedExcursionCorners, excursionCorners, translate,
              List.isChain_cons_cons, Aligned]
            omega

end Tile.Construction.Passes.Delay.DepositRepairGeometry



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

/-- **A DELAY turn**: the turned frame `⟨F₀.place K, 1 + F₀.turn⟩` of a pass-0 leg frame
is pass 0 of the next leg, turned once more, when the seam point matches. -/
theorem legFrame_turn (n : ℕ) (b : Position 3) (s : ℕ) {ℓ ℓ' : Leg} (K : Position 3)
    (hj : ℓ'.j = ℓ.j + 1) (ho : ℓ.place 0 (ptOf K) = ℓ'.place 0 (0, 0, 0)) :
    (⟨(legFrame n b s ℓ 0).place K, 1 + (legFrame n b s ℓ 0).turn⟩ : NativeFrame) =
      legFrame n b s ℓ' 0 := by
  apply frame_ext
  · show (legFrame n b s ℓ 0).place K = place n b s (ℓ'.place 0 (0, 0, 0))
    rw [legFrame_place, ho]
  · apply Fin.ext
    simp only [legFrame, Fin.val_add, hj]
    show (1 % 4 + (ℓ.j + s) % 4) % 4 = (ℓ.j + 1 + s) % 4
    omega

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

/-- **TurnSeam**: a DELAY run entered at pass 0 of `ℓ` turns into pass 0 of `ℓ'`. -/
theorem delay_turn (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ ℓ' : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0)
    (hL : (run.original.bits.length : ℤ) = Tile.Construction.Chain.RetentionHome.Lz n)
        (hj : ℓ'.j = ℓ.j + 1)
    (ho : ℓ.place 0 (ptOf (turnPoint n)) = ℓ'.place 0 (0, 0, 0)) :
    run.turnedFrame = legFrame n b s ℓ' 0 := by
  rw [← legFrame_turn n b s (turnPoint n) hj ho, ← hF]
  unfold Tile.Construction.Passes.Out.OutgoingSource.DelayRun.turnedFrame turnPoint
  rw [hL]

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

theorem tail_box (x : ℤ) (z1 : Bool) : ∀ q ∈ tailPoints x 0 z1, InBox x (x + 1) 2 8 0 5 q := by
  apply polyline_box
  cases z1 <;> simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
                  false_implies, implies_true, and_true, InBox, ite_true, ite_false,
                  Bool.false_eq_true] <;> omega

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

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame turnPoint ptOf)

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

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

/-- TRAVEL legs: pass range `[0, V_j]` (`V_j = stageVal n k j`), no `z` step. -/
theorem trv_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    j < (chainVals n (chainK bay)).length ∧
      (legAt n bay idx).hi = (stageVal n (chainK bay) j : ℤ) ∧ (legAt n bay idx).dz = 0 := by
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs
       subst hs
       refine ⟨?_, ?_, rfl⟩
       · simp [chainVals, Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId]
       · rw [Tile.Construction.Travel.Word.stageVal_eq_chain n _ _
           (by simp [chainVals, Tile.Construction.Model.Scale.counters,
               Tile.Construction.Passes.Fan.StructuralWord.chainId])]
         simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, chainVals,
             Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId, Rz, hz,
               Tile.Construction.Model.Scale.heightR5]
         all_goals omega)

/-- **DELAY turn**: a DELAY leg turns into the next leg
(`Tile.Construction.Passes.Out.OutgoingFrames.delay_turn`'s two premises). -/
theorem dly_turn (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    idx + 1 < len bay ∧ (legAt n bay (idx + 1)).j = (legAt n bay idx).j + 1 ∧
      (legAt n bay idx).place 0 (ptOf (turnPoint n)) = (legAt n bay (idx + 1)).place 0
          (0, 0, 0) := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (refine ⟨by simp [len, segs], by simp only [legAt, chainLegAt, chainOf, chain1, chain3,
          List.getD_cons_succ, List.getD_cons_zero], ?_⟩
       simp only [legAt, chainLegAt, chainOf, chain1, chain3, List.getD_cons_succ,
          List.getD_cons_zero]
       refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
         simp [Leg.place, ptOf, turnPoint, Tile.Checker.TreeStock.pos,
             Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
           Tile.Construction.Model.Scale.px, T1, T31, T32, T33] <;> ring)

end Tile.Construction.Passes.Out.OutgoingLegs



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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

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

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC mem_segsC)

open Tile.Construction.Family.SelectKeyedRoute (Phase)

open Tile.Construction.Chain.LiftOutBox (sx)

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

-- source: Tile.Construction.Passes.Delay.TurnConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TurnConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece StringMove NativeFrame RunKind)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt)

theorem pos_x (x y z : Int) : (pos x y z) (0:Fin 3)=x := rfl

theorem pos_y (x y z : Int) : (pos x y z) (1:Fin 3)=y := rfl

theorem pos_z (x y z : Int) : (pos x y z) (2:Fin 3)=z := rfl

/-- A collision with any actual repaired DELAY generation excludes every
positive pass of the next TRAVEL leg. The older generation stays arbitrary.
The native equality is the intermediate result of the original turn-frame
transport; no box or bit agreement is supplied by the caller. -/
theorem native_candidate_newpass_zero
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    (run : DelayRun) (f g : NativeFrame) (P Q : SourcePiece)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hB : At n root bay s (idx+1) j Q.context g)
    (ht : segAt bay (idx+1)=.trv stage)
    (hkind : P.context.kind=.delay run) (a b : StringMove)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : pos 0 (17*(run.generation:Int)) 0+a.1 =
      turnedTravelPoint run.original.bits.length j b.1) : j=0 := by
  obtain ⟨_,_,_,hw,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run
      f hA
  have hlen : run.word.bits.length=run.original.bits.length :=
    Tile.Construction.Passes.Delay.Word.stageRow_length _ _
  have hL : 1 ≤ run.word.bits.length := by rw [hlen]; have := hw.2; omega
  have hbox := Tile.Construction.Passes.Delay.Cube.delay_moves_box P run hkind hL f.turn ha
  have hx := hbox.2.1
  change a.1 0 ≤ 32*(run.word.bits.length:Int)+20 at hx
  rw [hlen] at hx
  have hstd := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
  rw [ht] at hstd
  have hy := hstd.2.2.1
  change -1 ≤ b.1 1 at hy
  have heX := congrFun he (0:Fin 3)
  change 0+a.1 0=32*(run.original.bits.length:Int)+12+17*(j:Int)+b.1 1 at heX
  omega

theorem turned_place (run : DelayRun) (q : Position 3) :
    run.turnedFrame.place q=run.entryFrame.place (turnedTravelPoint run.original.bits.length 0
        q) := by
  rcases run with ⟨original,⟨origin,turn⟩,mode,parity,generation⟩
  fin_cases turn <;> funext d <;> fin_cases d <;>
    simp [DelayRun.turnedFrame,NativeFrame.place,turnedTravelPoint,
      QuarterTurn.rotatePosition,Tile.Construction.Native.QT.rhoPow,
          Tile.Construction.Native.QT.comp,Tile.Construction.Native.QT.rho,
      Position.translate,pos,Matrix.vecHead,Matrix.vecTail,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> omega

theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b he
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel he

/-- Original adjacent leg clauses and checked turn seams yield the native
collision equation. This retains every earlier DELAY generation and the
new pass index until the actual source boxes eliminate positive j. -/
theorem actual_turn_native_equation
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    (run : DelayRun) (f g : NativeFrame) (Q : SourcePiece)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hB : At n root bay s (idx+1) j Q.context g)
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage)
    (a b : StringMove) (he : f.place a.1=g.place b.1) :
    pos 0 (17*(run.generation:Int)) 0+a.1 =
      turnedTravelPoint run.original.bits.length j b.1 := by
  have hcl := hA.2.2.2.2
  rw [hd] at hcl
  obtain ⟨r,hctx,hfr,hentry,hgen,hmode,hbits,hstop⟩ := hcl
  have hr : r=run := by
    have hh := congrArg Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind hctx
    simpa only [Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind,RunKind.delay.injEq]
        using hh.symm
  subst r
  obtain ⟨_,_,holen,_,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data
      run f hA
  obtain ⟨_,hturn,hplace⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_turn n bay hA.1 hd
  have hturned := Tile.Construction.Passes.Out.OutgoingFrames.delay_turn n run hentry
      (by rw [holen]; rfl) hturn hplace
  obtain ⟨_,_,hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hB.1 ht
  have hstep := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n
    (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s
        (Tile.Construction.Passes.Out.OutgoingLegs.legAt n bay (idx+1))
    0 (j:Int)
  rw [hdz,zero_mul,zero_add] at hstep
  have hgf : g=run.turnedFrame.shift (pos 0 (17*(j:Int)) 0) := by
    rw [Tile.Construction.Arm.Consistent.at_frame_eq hB,hturned]
    exact hstep.symm
  rw [hfr,hgf,Tile.Construction.Tower.PredSeams.frame_shift_place,turned_place] at he
  change (run.entryFrame.shift (pos 0 (17*(run.generation:Int)) 0)).place a.1 = _ at he
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hh := place_inj run.entryFrame he
  simpa [turnedTravelPoint,pos,Pi.add_apply,add_assoc] using hh

/-- An actual deposit can occur at any one of the original word's output
indices. The index, bit and first/final flags all come from stage_keys. -/
theorem actual_deposit_index
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (ph : Nat) (bit first final : Bool) (hk : run.key=.deposit ph bit first final) :
    ∃ m : Fin run.original.bits.length,
      run.generation=Tile.Construction.Passes.Delay.Transducer.phasePass m.val ∧
      ph=Tile.Construction.Passes.Delay.Transducer.phasePass m.val % 32 ∧
      bit=(run.original.bits[run.original.bits.length-1-m.val]?).getD false ∧
      first=decide (m.val=0) ∧ final=decide (m.val=run.original.bits.length-1) := by
  obtain ⟨_,_,_,hw,hg⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run
      f hA
  have hkey := hk
  rw [Tile.Construction.Passes.Delay.Generation.run_key_eq] at hkey
  have hG : run.generation ≤ Tile.Construction.Passes.Delay.Transducer.phasePass
      (run.original.bits.length-1) := hg
  have hOut : Tile.Construction.Passes.Delay.Transducer.phasePass
      (Tile.Construction.Passes.Delay.Word.outsBefore run.generation)=
      run.generation := by
    by_contra hne
    have hi := (Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hw.1 hw.2).2
      run.generation hG hne
    rw [hi] at hkey
    cases hkey
  have hm : Tile.Construction.Passes.Delay.Word.outsBefore run.generation <
      run.original.bits.length := by
    have hh := Tile.Construction.Passes.Delay.Word.outsBefore_le_last run.original.bits
        run.generation hG
    have := hw.2
    omega
  refine ⟨⟨_,hm⟩,hOut.symm,?_⟩
  have hs := (Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hw.1 hw.2).1 _ hm
  rw [hOut] at hs
  have he := hs.symm.trans hkey
  exact ⟨by simpa only [hOut] using (Tile.Construction.Passes.Delay.Control.DKey.deposit.inj
      he).1.symm,
    (Tile.Construction.Passes.Delay.Control.DKey.deposit.inj he).2.1.symm,
    (Tile.Construction.Passes.Delay.Control.DKey.deposit.inj he).2.2.1.symm,
    (Tile.Construction.Passes.Delay.Control.DKey.deposit.inj he).2.2.2.symm⟩

/-- Every original output, not just the last, has this exact scheduled
height. The arithmetic remains symbolic in the output index m. -/
theorem deposit_height (g m ph : Nat)
    (hg : g=Tile.Construction.Passes.Delay.Transducer.phasePass m) (hph : ph=g%32) :
    17*(g:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
        ph=32*(m:Int)+17 := by
  have hq : (17*g+15)/32=m := by
    change Tile.Construction.Passes.Delay.Word.outsBefore g=m
    rw [hg]
    exact Tile.Construction.Passes.Delay.Word.outsBefore_phasePass m
  have hOut : Tile.Construction.Passes.Delay.Word.isOutPhase (g%32)=true := by
    apply (Tile.Construction.Passes.Delay.Word.output_iff g).mp
    rw [hg,Tile.Construction.Passes.Delay.Word.outsBefore_phasePass]
  have hp : Tile.Construction.Passes.Delay.Control.outputPhase
      (⟨g%32,Nat.mod_lt g (by omega)⟩ : Fin 32)=true := by
    have hh : g%32<32 := Nat.mod_lt g (by decide)
    dsimp only [Tile.Construction.Passes.Delay.Word.isOutPhase] at hOut
    rw [dif_pos hh] at hOut
    exact hOut
  have ho := Tile.Construction.Passes.Delay.StageGeometry.depositOffset_bounds
    (⟨g%32,Nat.mod_lt g (by omega)⟩ : Fin 32) hp
  have hr : (17*g)%32 ≤ 16 := by
    have hm : (17*(g%32))%32=(17*g)%32 := by simp [Nat.mul_mod]
    simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset] at ho
    rw [hm] at ho
    omega
  have hd := Nat.mod_add_div (17*g) 32
  have hd15 := Nat.mod_add_div (17*g+15) 32
  have he : 17*g=32*m+(17*g)%32 := by omega
  have hc := congrArg (fun k : Nat => (k:Int)) he
  have hmod : (17*ph)%32=(17*g)%32 := by rw [hph]; simp [Nat.mul_mod]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset,hmod]
  push_cast at hc
  omega

/-- The actual next stage starts by reading the SAME original entry
bits, including bits deposited by every earlier generation. -/
theorem actual_next_read_bits
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    (run : DelayRun) (f g : NativeFrame) (Q : SourcePiece)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hB : At n root bay s (idx+1) 0 Q.context g)
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage) :
    Q.context.word.bits=run.original.bits := by
  have hclA := hA.2.2.2.2
  rw [hd] at hclA
  obtain ⟨r,hctx,_,_,_,_,hbits,_⟩ := hclA
  have hr : r=run := by
    have hh := congrArg Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind hctx
    simpa only [Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind,RunKind.delay.injEq]
        using hh.symm
  subst r
  have hclB := hB.2.2.2.2
  rw [ht] at hclB
  exact hclB.2.2.2.trans hbits.symm

theorem polyline_source_interval (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs) :
    q ∈ xs ∨ ∃ a b, (a,b) ∈ xs.zip xs.tail ∧ q ∈
        Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b := by
  induction xs with
  | nil => simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline] at hq
  | cons a xs ih =>
    cases xs with
    | nil =>
      exact Or.inl (by simpa only [Tile.Construction.Passes.Fan.StructuralGuide.polyline] using hq)
    | cons b rest =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_cons,
          List.mem_append,or_assoc] at hq
      rcases hq with hq | hq | hq
      · exact Or.inl (List.mem_cons.mpr (Or.inl hq))
      · exact Or.inr ⟨a,b,by simp,hq⟩
      · rcases ih (List.mem_of_mem_drop hq) with hc | ⟨u,v,huv,hseg⟩
        · exact Or.inl (List.mem_cons_of_mem a hc)
        · exact Or.inr ⟨u,v,by simpa only [List.tail_cons,List.zip_cons_cons,List.mem_cons] using
                                Or.inr huv,hseg⟩

/-- Eight original station constructors only. These slices retain the
read bit that the original deposit and next rooted station share. -/
theorem station_turn_slices_checked (p : Tile.Construction.Passes.Delay.Control.Parity)
    (read written : Bool) :
    (Tile.Construction.Travel.J.entsT p read written).all
      (fun e => StationTurnSlices read e.c)=true := by
  cases p <;> cases read <;> cases written <;> decide

theorem station_turn_slices (p : Tile.Construction.Passes.Delay.Control.Parity)
    (read written : Bool) (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : StationTurnSlices read e.c=true :=
  List.all_eq_true.mp (station_turn_slices_checked p read written) e he

/-- Original corner vertices and original axis interiors are handled
separately, keeping each structural constructor proof at default limits. -/
theorem repaired_corner_station_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (hcorner : q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  have hs := station_turn_slices p read written e he
  intro heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.1) heq
  have hz := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.2) heq
  dsimp only [depositInStation] at hx hy hz
  clear he heq
  simp only [StationTurnSlices,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hs
  obtain ⟨hxl,hxh,hyl,hzl,hreader,hstore,hwall,hlu,hcross,hguide,hfork⟩ := hs
  have hreadB : d=0 → (if read then (2:Int) else 0)=(if bit then (2:Int) else 0) := by
    intro hd
    rw [hread hd]
  cases first <;> cases final <;> cases bit
  all_goals
    simp [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] at hcorner
  all_goals repeat' (first | rcases hcorner with rfl | hcorner)
  all_goals simp only [Prod.fst,Prod.snd] at hx hy hz
  all_goals
    simp only [Bool.false_eq_true,ite_true,ite_false,true_implies] at hfirst hfinal hreadB
  all_goals omega

theorem repaired_x_station_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (a b : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hab : (a,b) ∈ (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first
        final).zip
      (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final).tail)
    (haxis : q.2 = a.2 ∧ Tile.Construction.Passes.Delay.PrefixGeometry.InSegment a.1 b.1 q.1)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  have hs := station_turn_slices p read written e he
  intro heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.1) heq
  have hz := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.2) heq
  dsimp only [depositInStation] at hx hy hz
  clear he heq
  simp only [StationTurnSlices,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hs
  obtain ⟨hxl,hxh,hyl,hzl,hreader,hstore,hwall,hlu,hcross,hguide,hfork⟩ := hs
  have hreadB : d=0 → (if read then (2:Int) else 0)=(if bit then (2:Int) else 0) := by
    intro hd
    rw [hread hd]
  have hqy := congrArg Prod.fst haxis.1
  have hqz := congrArg Prod.snd haxis.1
  cases first <;> cases final <;> cases bit
  all_goals simp at hfirst hfinal
  all_goals try simp only [Bool.false_eq_true,ite_true,ite_false] at hreadB
  all_goals
    simp [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,List.zip_cons_cons] at hab
  all_goals
    repeat' (
      rcases (hab : _ ∨ _) with hab | hab)
  all_goals
    try simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl,rfl⟩ := hab
  all_goals
    simp only [Prod.fst,Prod.snd,Tile.Construction.Passes.Delay.PrefixGeometry.InSegment]
        at haxis hqy hqz hx hy hz
    first
    | (clear hreader hstore hwall hlu hcross hguide hfork hreadB; omega)
    | omega

theorem repaired_y_station_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (a b : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hab : (a,b) ∈ (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first
        final).zip
      (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final).tail)
    (haxis : q.1 = a.1 ∧ q.2.2 = a.2.2 ∧ Tile.Construction.Passes.Delay.PrefixGeometry.InSegment
        a.2.1 b.2.1 q.2.1)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  have hs := station_turn_slices p read written e he
  intro heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.1) heq
  have hz := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.2) heq
  dsimp only [depositInStation] at hx hy hz
  clear he heq
  simp only [StationTurnSlices,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hs
  obtain ⟨hxl,hxh,hyl,hzl,hreader,hstore,hwall,hlu,hcross,hguide,hfork⟩ := hs
  have hreadB : d=0 → (if read then (2:Int) else 0)=(if bit then (2:Int) else 0) := by
    intro hd
    rw [hread hd]
  cases first <;> cases final <;> cases bit
  all_goals simp at hfirst hfinal
  all_goals try simp only [Bool.false_eq_true,ite_true,ite_false] at hreadB
  all_goals
    simp [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,List.zip_cons_cons] at hab
  all_goals
    repeat' (
      rcases (hab : _ ∨ _) with hab | hab)
  all_goals
    try simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl,rfl⟩ := hab
  all_goals
    simp only [Prod.fst,Prod.snd,Tile.Construction.Passes.Delay.PrefixGeometry.InSegment]
        at haxis hx hy hz
    first
    | (clear hreader hstore hwall hlu hcross hguide hfork hreadB; omega)
    | omega

theorem repaired_z_station_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (a b : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hab : (a,b) ∈ (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first
        final).zip
      (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final).tail)
    (haxis : q.1 = a.1 ∧ q.2.1 = a.2.1 ∧ Tile.Construction.Passes.Delay.PrefixGeometry.InSegment
        a.2.2 b.2.2 q.2.2)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  have hs := station_turn_slices p read written e he
  intro heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.1) heq
  have hz := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.2) heq
  dsimp only [depositInStation] at hx hy hz
  clear he heq
  simp only [StationTurnSlices,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hs
  obtain ⟨hxl,hxh,hyl,hzl,hreader,hstore,hwall,hlu,hcross,hguide,hfork⟩ := hs
  have hreadB : d=0 → (if read then (2:Int) else 0)=(if bit then (2:Int) else 0) := by
    intro hd
    rw [hread hd]
  cases first <;> cases final <;> cases bit
  all_goals simp at hfirst hfinal
  all_goals try simp only [Bool.false_eq_true,ite_true,ite_false] at hreadB
  all_goals
    simp [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,List.zip_cons_cons] at hab
  all_goals
    repeat' (
      rcases (hab : _ ∨ _) with hab | hab)
  all_goals
    try simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl,rfl⟩ := hab
  all_goals
    simp only [Prod.fst,Prod.snd,Tile.Construction.Passes.Delay.PrefixGeometry.InSegment]
        at haxis hx hy hz
    first
    | (clear hreader hstore hwall hlu hcross hguide hfork hreadB; omega)
    | omega

theorem repaired_axis_station_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (a b : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hab : (a,b) ∈ (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first
        final).zip
      (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final).tail)
    (hseg : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  have hm := Tile.Construction.Passes.Delay.PrefixGeometry.axisSegment_mem a b q hseg
  by_cases hx : a.1=b.1
  · by_cases hy : a.2.1=b.2.1
    · rw [if_neg (not_not.mpr hx),if_neg (not_not.mpr hy)] at hm
      exact repaired_z_station_ne v d bit first final read written p q e hv hfirst hfinal hread a b
                                                  hab hm he
    · rw [if_neg (not_not.mpr hx),if_pos hy] at hm
      exact repaired_y_station_ne v d bit first final read written p q e hv hfirst hfinal hread a b
                                                  hab hm he
  · rw [if_pos hx] at hm
    exact repaired_x_station_ne v d bit first final read written p q e hv hfirst hfinal hread a b
                                                hab hm he

theorem repaired_station_intervals_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline
        (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final))
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  rcases polyline_source_interval _ q hq with hc | ⟨a,b,hab,hseg⟩
  · exact repaired_corner_station_ne v d bit first final read written p q e hv hfirst hfinal hread
                                                      hc he
  · exact repaired_axis_station_ne v d bit first final read written p q e hv hfirst hfinal hread a b
                                                  hab hseg he

theorem axis_repair_turn_bounds (v : Int) (final : Bool)
    (a b q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hal : Tile.Construction.Passes.Delay.PrefixAdjacency.Aligned a b)
    (ha : RepairTurnBounds v final a) (hb : RepairTurnBounds v final b)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
        RepairTurnBounds v final q := by
  have hm := Tile.Construction.Passes.Delay.PrefixGeometry.axisSegment_mem a b q hq
  by_cases hx : a.1=b.1
  · by_cases hy : a.2.1=b.2.1
    · rw [if_neg (not_not.mpr hx),if_neg (not_not.mpr hy)] at hm
      rcases hm with ⟨hqx,hqy,hseg⟩
      cases final <;>
        simp_all [RepairTurnBounds,Tile.Construction.Passes.Delay.PrefixAdjacency.Aligned,
            Tile.Construction.Passes.Delay.PrefixGeometry.InSegment] <;> omega
    · rw [if_neg (not_not.mpr hx),if_pos hy] at hm
      rcases hm with ⟨hqx,hqz,hseg⟩
      rcases hal with hal | hal | hal <;>
        cases final <;>
        simp_all [RepairTurnBounds,Tile.Construction.Passes.Delay.PrefixAdjacency.Aligned,
            Tile.Construction.Passes.Delay.PrefixGeometry.InSegment] <;> omega
  · rw [if_pos hx] at hm
    have hqy := congrArg Prod.fst hm.1
    have hqz := congrArg Prod.snd hm.1
    rcases hal with hal | hal | hal <;>
      cases final <;>
      simp_all [RepairTurnBounds,Tile.Construction.Passes.Delay.PrefixAdjacency.Aligned,
          Tile.Construction.Passes.Delay.PrefixGeometry.InSegment] <;> omega

theorem polyline_repair_turn_bounds (v : Int) (final : Bool) :
    ∀ (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt),
      List.IsChain Tile.Construction.Passes.Delay.PrefixAdjacency.Aligned xs →
      (∀ q ∈ xs, RepairTurnBounds v final q) →
      ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs, RepairTurnBounds v final q
  | [],_,_,q,hq => by simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline] at hq
  | [a],_,hc,q,hq => by
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_singleton] at hq
      subst q
      exact hc a (by simp)
  | a::b::rest,hal,hc,q,hq => by
      obtain ⟨hab,htail⟩ := List.isChain_cons_cons.mp hal
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_cons,
          List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact hc q (by simp)
      · exact axis_repair_turn_bounds v final a b q hab (hc a (by simp)) (hc b (by simp)) hs
      · exact polyline_repair_turn_bounds v final (b::rest) htail
          (fun r hr => hc r (List.mem_cons_of_mem a hr)) q (List.mem_of_mem_drop ht)

theorem repaired_corner_turn_bounds (v : Int) (bit first final : Bool)
    (hv : 1 ≤ v ∧ v ≤ 17) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final,
      RepairTurnBounds v final q := by
  intro q hq
  cases bit <;> cases first <;> cases final
  all_goals
    simp [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
          Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] at hq
  all_goals repeat' (first | rcases hq with rfl | hq)
  all_goals norm_num [RepairTurnBounds] <;> omega

/-- Original repaired path bounds for the entire next emitted route.
The x52 slice is kept exactly; a phantom prospective LU is never used. -/
theorem repaired_points_turn_bounds (ph : Nat) (bit first final : Bool)
    (hv : 1 ≤ Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph ∧
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph ≤ 17)
    (hf : final=true → bit=true ∧ first=false) (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hq : q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final) :
    RepairTurnBounds (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) final
        q := by
  rw [Tile.Construction.Passes.Delay.DepositRepairGeometry.points,
      Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners] at hq
  exact polyline_repair_turn_bounds _ final _
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners_aligned _ bit first final hf)
    (repaired_corner_turn_bounds _ bit first final hv) q hq

/-- Exact original repaired-source membership, including its last-column
translation. Its tile remains the installed newTile at the actual ordinal. -/
theorem actual_new_position (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first final : Bool) (hk : run.key=.deposit ph bit first final)
    (turn : Fin 4) (hL : 0 < run.word.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.delayNew run dep).moves turn) :
    ∃ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final,
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1=Tile.Construction.Chain.LiftOutBox.sx
          (32*((run.word.bits.length-1:Nat):Int)) q := by
  simp only [SourcePiece.moves,List.mem_map] at ha
  obtain ⟨i,hi,rfl⟩ := ha
  let q := Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
    (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep)) i
  have hq : q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep) :=
    List.getElem_mem i.isLt
  have hkey : Tile.Construction.Passes.Delay.DepositRepairStock.key
      (Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep)=
      .deposit ph bit first final := hk
  have hpoints : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep)=
      Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final := by
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
    rw [hkey]
  refine ⟨q,hpoints ▸ hq,?_⟩
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
  apply Prod.ext
  · simp [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Chain.LiftOutBox.sx,
      Position.translate,pos,q,add_comm]
  · apply Prod.ext <;> simp [Tile.Construction.Passes.Lift.Lift1J.P3,
      Tile.Construction.Chain.LiftOutBox.sx,Position.translate,pos,q]

theorem native_new_station_equation (L g c : Nat) (v : Int)
    (m : Fin L) (hL : 1 ≤ L) (q e : Tile.Construction.Passes.Lift.Lift1J.Pt) (a b : StringMove)
    (ha : Tile.Construction.Passes.Lift.Lift1J.P3 a.1=Tile.Construction.Chain.LiftOutBox.sx
        (32*((L-1:Nat):Int)) q)
    (hb : Tile.Construction.Passes.Lift.Lift1J.P3 b.1=Tile.Construction.Chain.LiftOutBox.sx
        (32*(c:Int)) e)
    (hheight : 17*(g:Int)+v=32*(m.val:Int)+17)
    (he : pos 0 (17*(g:Int)) 0+a.1=turnedTravelPoint L 0 b.1) :
    depositInStation v ((L:Int)-1-m.val-c) q=e := by
  have hax := congrArg Prod.fst ha
  have hay := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.1) ha
  have haz := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.2) ha
  have hbx := congrArg Prod.fst hb
  have hby := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.1) hb
  have hbz := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.2) hb
  have hx := congrFun he (0:Fin 3)
  have hy := congrFun he (1:Fin 3)
  have hz := congrFun he (2:Fin 3)
  have hcast : ((L-1:Nat):Int)=(L:Int)-1 := by omega
  simp only [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Chain.LiftOutBox.sx]
      at hax hay haz hbx hby hbz
  simp only [turnedTravelPoint,Pi.add_apply,pos_x,pos_y,pos_z,Nat.cast_zero,
    mul_zero,add_zero,zero_add] at hx hy hz
  apply Prod.ext
  · dsimp only [depositInStation]
    rw [hcast] at hax
    omega
  · apply Prod.ext <;> dsimp only [depositInStation] <;> omega

theorem actual_station_interval_inputs
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (ph : Nat) (bit first final : Bool) (hk : run.key=.deposit ph bit first final)
    (c : Fin run.original.bits.length) :
    ∃ m : Fin run.original.bits.length,
      run.generation=Tile.Construction.Passes.Delay.Transducer.phasePass m.val ∧
      ph=run.generation%32 ∧
      (1 ≤ Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph ∧
        Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph ≤ 17) ∧
      (first=true → Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph=17 ∧
        0 ≤ (run.original.bits.length:Int)-1-m.val-c.val) ∧
      (final=true → bit=true ∧ first=false ∧
        (run.original.bits.length:Int)-1-m.val-c.val ≤ 0) ∧
      ((run.original.bits.length:Int)-1-m.val-c.val=0 → run.original.bits[c.val]=bit) := by
  obtain ⟨m,hgen,hph,hbit,hfirst,hfinal⟩ := actual_deposit_index run f hA ph bit first final hk
  have hc := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions run.finalState ph
      bit first final hk
  refine ⟨m,hgen,by simpa only [hgen] using hph,⟨hc.1,hc.2.1⟩,?_,?_,?_⟩
  · intro hf
    have hm : m.val=0 := of_decide_eq_true (hfirst.symm.trans hf)
    exact ⟨hc.2.2.1 hf,by have := c.isLt; omega⟩
  · intro hf
    have hm : m.val=run.original.bits.length-1 :=
      of_decide_eq_true (hfinal.symm.trans hf)
    exact ⟨(hc.2.2.2 hf).1,(hc.2.2.2 hf).2,by omega⟩
  · intro hd
    have hm : run.original.bits.length-1-m.val=c.val := by
      have := c.isLt
      have := m.isLt
      omega
    rw [hm,List.getElem?_eq_getElem c.isLt,Option.getD_some] at hbit
    exact hbit.symm

/-- Every actual repaired deposit, including earlier generations, is
separated from every actual station of the next turned TRAVEL pass zero.
The read bit and all interval side conditions come from the same root. -/
theorem actual_new_vs_station
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    (run : DelayRun) (f g : NativeFrame)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
        (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hB : At n root bay s (idx+1) 0 (SourcePiece.travelStation w p mode c).context g)
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage)
    (a b : StringMove) (ha : a ∈ (SourcePiece.delayNew run dep).moves f.turn)
    (hb : b ∈ (SourcePiece.travelStation w p mode c).moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hbits := actual_next_read_bits run f g (SourcePiece.travelStation w p mode c) hA hB hd ht
  change w.bits=run.original.bits at hbits
  let co : Fin run.original.bits.length := ⟨c.val,by rw [←hbits]; exact c.isLt⟩
  have hdep := dep
  obtain ⟨ph,bit,first,final,hkey⟩ := hdep
  obtain ⟨m,hgen,hph,hv,hfirst,hfinal,hread⟩ :=
    actual_station_interval_inputs run f hA ph bit first final hkey co
  have hheight := deposit_height run.generation m.val ph hgen hph
  have hlen : run.word.bits.length=run.original.bits.length :=
      Tile.Construction.Passes.Delay.Word.stageRow_length _ _
  obtain ⟨_,_,_,hw,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run
      f hA
  have hL : 0 < run.word.bits.length := by rw [hlen]; have := hw.2; omega
  obtain ⟨q,hq,hqa⟩ := actual_new_position run dep ph bit first final hkey f.turn hL a ha
  rw [hlen] at hqa
  have hp := List.mem_map_of_mem (f := Prod.fst) hb
  rw [Tile.Construction.Travel.Consistent.station_positions] at hp
  obtain ⟨e,he,hbe⟩ := List.mem_map.mp hp
  have hqb : Tile.Construction.Passes.Lift.Lift1J.P3 b.1=Tile.Construction.Chain.LiftOutBox.sx
      (32*(c.val:Int)) e.c := by rw [←hbe]; rfl
  intro hworld
  have hn := actual_turn_native_equation run f g (SourcePiece.travelStation w p mode c) hA hB hd ht
      a b hworld
  have heq := native_new_station_equation run.original.bits.length run.generation c.val
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) m
        (by have := hw.2; omega) q e.c a b hqa hqb hheight hn
  have hread' : (run.original.bits.length:Int)-1-m.val-c.val=0 → w.bits[c.val]=bit := by
    intro hzero
    have hh := hread hzero
    simpa only [co,hbits] using hh
  exact repaired_station_intervals_ne
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph)
    ((run.original.bits.length:Int)-1-m.val-c.val) bit first final w.bits[c.val]
    (Tile.Construction.Travel.TrvControl.written
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.stateAt (.travel mode) w.bits c.val)
          w.bits[c.val])
    p q e hv hfirst hfinal hread' (by
      rw [Tile.Construction.Passes.Delay.DepositRepairGeometry.points,
          Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners] at hq
      exact hq) he heq

theorem native_tail_turn_checked :
    Tile.Construction.Passes.Out.BtermLiftJ.tailC.all (fun q => decide
      ((q.1=0 ∨ q.1=1) ∧ 2 ≤ q.2.1))=true := by decide

theorem native_segment_turn_checked (ph : Tile.Construction.Family.SelectKeyedRoute.Phase) :
    (Tile.Construction.Passes.Out.BtermLiftJ.segC ph).all (fun q => decide
      (8 ≤ q.2.1 ∧ (q.2.1=8 → q.1 ≤ -30 → 5 ≤ q.2.2)))=true := by
  cases ph <;> decide

theorem native_head_turn_checked :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map Prod.fst).all (fun q => decide
      (8 ≤ q.2.1 ∧ (q.2.1=8 → 6 ≤ q.2.2)))=true := by decide

theorem emitted_route_turn_geometry (L : Nat) (hL : 2 ≤ L)
    (r : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (hr : r ∈ Tile.Construction.Travel.AdjacentConsistent.trvCells (L-1)) :
        TurnRouteGeometry L r := by
  have hlen : L-1+1=L := by omega
  simp only [Tile.Construction.Travel.AdjacentConsistent.trvCells,
    Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,List.mem_cons,
        List.mem_append] at hr
  rcases hr with he | ht | hf | hm | hh
  · rw [he]
    exact Or.inl ⟨Or.inl (by simp [Tile.Construction.Passes.Out.BtermLiftJ.headCell,
        Tile.Construction.Passes.Out.BtermLiftJ.sh,hlen]),
      by simp [Tile.Construction.Passes.Out.BtermLiftJ.headCell,
          Tile.Construction.Passes.Out.BtermLiftJ.sh]⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have hb := of_decide_eq_true (List.all_eq_true.mp native_tail_turn_checked q hq)
    exact Or.inl ⟨by simp only [Tile.Construction.Passes.Out.BtermLiftJ.sh,Prod.fst_add,
                        Prod.fst]; omega,
      by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.2⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
    have hb := of_decide_eq_true (List.all_eq_true.mp (native_segment_turn_checked .first) q hq)
    refine Or.inr ⟨by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.1,?_⟩
    intro hy hlo hhi
    have hqx : q.1 ≤ -30 := by
      simp only [Tile.Construction.Passes.Out.BtermLiftJ.sh,Prod.fst_add,Prod.fst] at hhi
      omega
    simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.2
        (by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hy) hqx
  · obtain ⟨k,hk,hkm,q,hq,rfl⟩ := Tile.Construction.Passes.Out.BtermLiftJ.mem_segsC hm
    have hb := of_decide_eq_true (List.all_eq_true.mp (native_segment_turn_checked .middle) q hq)
    refine Or.inr ⟨by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.1,?_⟩
    intro hy hlo hhi
    have hqx : q.1 ≤ -30 := by
      simp only [Tile.Construction.Passes.Out.BtermLiftJ.sh,Prod.fst_add,Prod.fst] at hhi
      omega
    simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.2
        (by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hy) hqx
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
    have hb := of_decide_eq_true (List.all_eq_true.mp native_head_turn_checked q hq)
    refine Or.inr ⟨by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.1,?_⟩
    intro hy hlo hhi
    have hh := hb.2 (by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hy)
    change 5 ≤ q.2.2+0
    omega

/-- Every original repaired deposit is disjoint from the entire emitted
route of the next turned TRAVEL pass zero. Only original source corner
bounds and the actual final-output index are used. -/
theorem actual_new_vs_route
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    (run : DelayRun) (f g : NativeFrame)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
        (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) w.bits)=some
          (.live key))
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hB : At n root bay s (idx+1) 0 (SourcePiece.travelRoute w p mode key live).context g)
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage)
    (a b : StringMove) (ha : a ∈ (SourcePiece.delayNew run dep).moves f.turn)
    (hb : b ∈ (SourcePiece.travelRoute w p mode key live).moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hbits := actual_next_read_bits run f g (SourcePiece.travelRoute w p mode key live) hA hB hd
      ht
  change w.bits=run.original.bits at hbits
  have hdep := dep
  obtain ⟨ph,bit,first,final,hkey⟩ := hdep
  obtain ⟨m,hgen,hph,hbit,hfirst,hfinal⟩ := actual_deposit_index run f hA ph bit first final hkey
  have hc := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions run.finalState ph
      bit first final hkey
  obtain ⟨_,_,_,hw,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run
      f hA
  have hlen : run.word.bits.length=run.original.bits.length :=
      Tile.Construction.Passes.Delay.Word.stageRow_length _ _
  have hL : 0 < run.word.bits.length := by rw [hlen]; have := hw.2; omega
  obtain ⟨q,hq,hqa⟩ := actual_new_position run dep ph bit first final hkey f.turn hL a ha
  rw [hlen] at hqa
  have hbR : Tile.Construction.Passes.Lift.Lift1J.P3 b.1 ∈
      Tile.Construction.Travel.AdjacentConsistent.trvCells (run.original.bits.length-1) := by
    rw [←hbits,←Tile.Construction.Travel.AdjacentConsistent.travel_route_cells w p mode key live
        g.turn]
    exact List.mem_map_of_mem hb
  have hr := emitted_route_turn_geometry _ hw.2 _ hbR
  have hbound := repaired_points_turn_bounds ph bit first final ⟨hc.1,hc.2.1⟩ hc.2.2.2 q hq
  intro hworld
  have hn := actual_turn_native_equation run f g (SourcePiece.travelRoute w p mode key live) hA hB
      hd ht a b hworld
  have hax := congrArg Prod.fst hqa
  have hay := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.1) hqa
  have haz := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.2) hqa
  have hx := congrFun hn (0:Fin 3)
  have hy := congrFun hn (1:Fin 3)
  have hz := congrFun hn (2:Fin 3)
  have hcast : ((run.original.bits.length-1:Nat):Int)=(run.original.bits.length:Int)-1 := by
    have := hw.2
    omega
  simp only [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Chain.LiftOutBox.sx,hcast]
      at hax hay haz
  simp only [turnedTravelPoint,Pi.add_apply,pos_x,pos_y,pos_z,Nat.cast_zero,
    mul_zero,add_zero,zero_add] at hx hy hz
  rcases hr with ⟨hrx,hry⟩ | ⟨hry,hrz⟩
  · change b.1 0=32*(run.original.bits.length:Int)-1 ∨
      b.1 0=32*(run.original.bits.length:Int) at hrx
    change 2 ≤ b.1 1 at hry
    have hnegative : q.2.1 < 0 := by omega
    have hlow := hbound.2.1 hnegative
    omega
  · change 8 ≤ b.1 1 at hry
    have hfinalTrue : final=true := by
      cases final
      · have hx46 := hbound.1
        change q.1 ≤ 46 at hx46
        omega
      · rfl
    have hx52 : q.1=52 := by
      have hh := hbound.1
      rw [hfinalTrue] at hh
      change q.1 ≤ 52 at hh
      omega
    have hs := hbound.2.2 hx52
    have hm : m.val=run.original.bits.length-1 := of_decide_eq_true (hfinal.symm.trans hfinalTrue)
    have hheight := deposit_height run.generation m.val ph hgen (by simpa only [hgen] using hph)
    have hy8 : b.1 1=8 := by omega
    have hworldY : -4 ≤ b.1 0 ∧ b.1 0 ≤ -1 := by
      rw [hm,hcast] at hheight
      omega
    have hz5 := hrz hy8 hworldY.1 hworldY.2
    change 5 ≤ b.1 2 at hz5
    omega

theorem retained_or_new (P : SourcePiece) (run : DelayRun)
    (hk : P.context.kind=.delay run) (hL : 1 ≤ run.word.bits.length) (turn : Fin 4)
    (a : StringMove) (ha : a ∈ P.moves turn) :
    a.1 0 ≤ 32*(run.word.bits.length:Int) ∨
      ∃ dep : (∃ ph bit first final,run.key=.deposit ph bit first final), P=.delayNew run dep := by
  cases P
  case delayStation r c =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨a0,ha0,rfl⟩ := ha
    change a0 ∈ Tile.Construction.Passes.Delay.Driver.localMoves run.mode run.parity
      (Tile.Construction.Passes.Out.OutgoingSource.controlAt
          Tile.Construction.Passes.Delay.Control.delta run.initial run.word.bits c.val)
      run.word.bits[c.val] at ha0
    have hb := Tile.Construction.Passes.Delay.Driver.localMoves_geometry run.mode run.parity _ _ a0
        ha0
    have hc := c.isLt
    rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
    left
    simp only [Position.translate,pos,Pi.add_apply,Matrix.cons_val_zero,Matrix.vecHead]
    have hx := hb.2.1
    change a0.1 0 ≤ 31 at hx
    omega
  case delayIdle r ph hkey =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨a0,ha0,rfl⟩ := ha
    left
    rcases Tile.Construction.Passes.Delay.Cube.mem_continuing _ _ _ _ ha0 with hpre | hrest
    · unfold Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece at hpre
      have hb := Tile.Construction.Passes.Delay.Cube.tail_box _ _ _
          (Tile.Construction.Passes.Delay.Cube.mem_points _ _ hpre)
      have hx := hb.2.1
      change a0.1 0 ≤ (32*(run.word.bits.length:Int)-1)+1 at hx
      change a0.1 0 ≤ 32*(run.word.bits.length:Int)
      omega
    · exact (Tile.Construction.Passes.Delay.Cube.rest_box _ _ _ _ hL hrest).2.1
  case delayNew r dep =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    exact Or.inr ⟨dep,rfl⟩
  case delayTail r dep hc =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨a0,ha0,rfl⟩ := ha
    left
    rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at ha0
    exact (Tile.Construction.Passes.Delay.Cube.rest_box _ _ _ _ hL ha0).2.1
  all_goals simp [SourcePiece.context] at hk

/-- All four original DELAY-to-turned-TRAVEL interfaces, with every
older deposit generation retained. Original rooted At and actual source
membership produce the turn, next-pass-zero and shared read-bit facts. -/
theorem delay_travel_legs_source_ne_proof
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage)
    (hA : At n root bay s idx i P.context f) (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by
  have hclA := hA.2.2.2.2
  rw [hd] at hclA
  obtain ⟨run,hctx,_,_,_,_,_,_⟩ := hclA
  have hArun : At n root bay s idx i ⟨run.word,.delay run⟩ f := by
    simpa only [←hctx] using hA
  have hkindP : P.context.kind=.delay run := congrArg
      Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind hctx
  have hwordP : P.context.word=run.word :=
      congrArg Tile.Construction.Passes.Out.OutgoingSource.RunContext.word hctx
  intro hworld
  have hn := actual_turn_native_equation run f g Q hArun hB hd ht a b hworld
  have hj := native_candidate_newpass_zero run f g P Q hArun hB ht hkindP a b ha hb hn
  subst j
  obtain ⟨_,_,_,hw,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run
      f hArun
  have hlen : run.word.bits.length=run.original.bits.length :=
      Tile.Construction.Passes.Delay.Word.stageRow_length _ _
  have hL : 1 ≤ run.word.bits.length := by rw [hlen]; have := hw.2; omega
  rcases retained_or_new P run hkindP hL f.turn a ha with hx | ⟨dep,rfl⟩
  · have hstd := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
    rw [ht] at hstd
    have hy := hstd.2.2.1
    change -1 ≤ b.1 1 at hy
    have heX := congrFun hn (0:Fin 3)
    change 0+a.1 0=32*(run.original.bits.length:Int)+12+17*(0:Int)+b.1 1 at heX
    rw [hlen] at hx
    omega
  · have hclB := hB.2.2.2.2
    rw [ht] at hclB
    obtain ⟨_,_,⟨p,hkindQ⟩,_⟩ := hclB
    cases Q
    case travelStation =>
      exact actual_new_vs_station run f g dep _ _ _ _ hArun hB hd ht a b ha hb hworld
    case travelRoute =>
      exact actual_new_vs_route run f g dep _ _ _ _ _ hArun hB hd ht a b ha hb hworld
    all_goals simp [SourcePiece.context] at hkindQ

end Tile.Construction.Passes.Delay.TurnConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.TurnConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece StringMove NativeFrame RunKind) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingEnvelope (At) in
open Tile.Construction.Passes.Out.OutgoingLegs (segAt) in
theorem solution :
    ∀ {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage)
    (hA : At n root bay s idx i P.context f) (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn),
    f.place a.1 ≠ g.place b.1 :=
  @Tile.Construction.Passes.Delay.TurnConsistent.delay_travel_legs_source_ne_proof
end
