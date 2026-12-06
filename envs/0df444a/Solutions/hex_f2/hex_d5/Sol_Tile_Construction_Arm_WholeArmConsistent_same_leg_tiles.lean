-- Prove2me | solution 1 for Tile.Construction.Arm.WholeArmConsistent.same_leg_tiles
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:45:36.65677+00:00
-- url     : https://prove2.me/submissions/aa564246-2e5a-4f56-91a3-9670d1a6558d

import Theorems.hex_ce.hex_ae.Thm_Tile_Construction_Passes_Tdm_ShearedSameLegConsistent_tdm_adjacent_at_positions_ne
import Theorems.hex_fa.hex_42.Thm_Tile_Construction_Passes_Tdm_ShearedSameLegConsistent_lift_adjacent_at_positions_ne
import Theorems.hex_68.hex_52.Thm_Tile_Construction_Passes_Tdm_ShearedSameLegConsistent_tdn_adjacent_at_positions_ne
import Theorems.hex_e7.hex_59.Thm_Tile_Construction_Travel_AdjacentConsistent_adjacent_sameleg_travel_positions_disjoint
import Theorems.hex_da.hex_76.Thm_Tile_Construction_Arm_Consistent_pass_at_positions_nodup
import Theorems.hex_31.hex_0e.Thm_Tile_Construction_Travel_TrvCodebook_codebook
import Theorems.hex_f1.hex_48.Thm_Tile_Construction_Passes_Delay_Cube_delay_moves_box
import Theorems.hex_69.hex_80.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_std_piece_box
import Theorems.hex_63.hex_72.Thm_Tile_Construction_Passes_Delay_CrossConsistent_repaired_new_slices
import Theorems.hex_71.hex_d8.Thm_Tile_Construction_Passes_Delay_AdjacentConsistent_LegacyAtlas_adjacent_old_positions_ne
import Theorems.hex_fd.hex_36.Thm_Tile_Construction_Passes_Out_Word_bterm_output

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

/-- **The stage stops exactly at pass `p_{L-1}`.**  Every earlier pass exposes
a continuing key (idle, or a non-final deposit); pass `p_{L-1}` exposes the
final deposit of the header bit `1`.  The stage has `delayPasses L` passes. -/
theorem stage_stop (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ g < phasePass (w.length - 1), ∃ ph,
      passKey w g = .idle ph ∨ ∃ b f, passKey w g = .deposit ph b f false) ∧
    passKey w (phasePass (w.length - 1)) =
      .deposit (phasePass (w.length - 1) % 32) true false true := by
  obtain ⟨hdep, hidle⟩ := stage_keys w hw hL
  constructor
  · intro g hg
    by_cases hout : phasePass (outsBefore g) = g
    · have hm : outsBefore g < w.length - 1 := by
        have := outsBefore_le_last w g hg.le
        rcases Nat.lt_or_eq_of_le this with h | h
        · exact h
        · exfalso; rw [h] at hout; omega
      have hk := hdep (outsBefore g) (by omega)
      rw [hout] at hk
      have hd : decide (outsBefore g = w.length - 1) = false := decide_eq_false (by omega)
      rw [hd] at hk
      exact ⟨g % 32, Or.inr ⟨_, _, hk⟩⟩
    · exact ⟨g % 32, Or.inl (hidle g hg.le hout)⟩
  · have := hdep (w.length - 1) (by omega)
    rw [this]
    have h0 : w.length - 1 - (w.length - 1) = 0 := by omega
    have hm0 : decide (w.length - 1 = 0) = false := decide_eq_false (by omega)
    rw [h0, ← List.head?_eq_getElem?, hw, hm0]
    simp

end Tile.Construction.Passes.Delay.Word



end

-- source: Tile.Construction.Travel.RouteOK
section

set_option autoImplicit false

namespace Tile.Construction.Travel.RouteOK

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl (State written step finalKey initial FinalKey)

@[simp] theorem kind_bitS (v : Bool) : kind (bitS v) = .bit := by cases v <;> rfl

@[simp] theorem kind_sS (m : Bool) : kind (sS m) = .S := by cases m <;> rfl

@[simp] theorem kind_dS (x : Bool) : kind (dS x) = .D := by cases x <;> rfl

theorem runQ_cons (q : Q) (s : Sym) (l : List Sym) :
    runQ q (s :: l) = ((stepQ q s).1 :: (runQ (stepQ q s).2 l).1, (runQ (stepQ q s).2 l).2) := rfl

theorem cbSyms_append (a b : List Ctr) : cbSyms (a ++ b) = cbSyms a ++ cbSyms b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [cbSyms, ih]

theorem postSafe_append {l₁ l₂ : List Sym} (h₁ : PostSafe l₁) (h₂ : PostSafe l₂) :
    PostSafe (l₁ ++ l₂) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact h₁ s h
  · exact h₂ s h

theorem postSafe_ctr (c : Ctr) : PostSafe (ctrSyms c) := by
  induction c with
  | nil => intro s hs; simp [ctrSyms] at hs
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    intro s hs
    simp only [ctrSyms, List.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · simp
    · simp
    · exact ih s hs

theorem postSafe_sS_false : PostSafe [sS false] := by
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  simp

/-- `post` copies a post-safe list. -/
theorem run_post (k : Key) (l r : List Sym) (h : PostSafe l) :
    runQ (.post k) (l ++ r) = (l ++ (runQ (.post k) r).1, (runQ (.post k) r).2) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have hs := h s (List.mem_cons_self ..)
    have ht : PostSafe l := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hstep : stepQ (.post k) s = (s, .post k) := by
      obtain ⟨h1, h2, h3⟩ := hs
      simp only [stepQ]
      cases hk : kind s <;> simp_all
    rw [List.cons_append, runQ_cons, hstep, ih ht]
    rfl

/-- `fin` copies everything. -/
theorem run_fin (k : Key) (l : List Sym) : runQ (.fin k) l = (l, .fin k) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [runQ, stepQ, ih]

theorem run_post_tail (k : Key) (tl : List Sym) (h : TailOK tl) :
    runQ (.post k) tl = (tl, .fin k) := by
  obtain ⟨r, rest, rfl, hr⟩ := h
  rw [run_post k r _ hr, runQ_cons]
  simp [stepQ, run_fin]

theorem step_pre_bit (st : Mode) (n : ℕ) (b : Bool) :
    stepQ (.pre st n) (bitS b) = (bitS b, .pre st n) := by cases b <;> rfl

theorem step_dec0 (idx : ℕ) (bor nz b : Bool) :
    stepQ (.dec idx bor false nz) (bitS b) = (bitS b, .dec idx bor true nz) := by
  cases b <;> rfl

theorem step_dec1 (idx : ℕ) (bor nz a : Bool) :
    stepQ (.dec idx bor true nz) (bitS a) =
      (bitS (if bor then !a else a), .dec idx (bor && !a) false (nz || if bor then !a else a)) := by
  cases a <;> cases bor <;> rfl

theorem step_term0 (idx : ℕ) (b : Bool) :
    stepQ (.term idx false) (bitS b) = (bitS b, .term idx true) := by cases b <;> rfl

theorem step_term1 (idx : ℕ) :
    stepQ (.term idx true) (bitS false) = (bitS false, .term idx false) := rfl

theorem step_scan0 (k : PK) (nz b : Bool) :
    stepQ (.scan k false nz) (bitS b) = (bitS b, .scan k true nz) := by
  cases b <;> cases nz <;> rfl

theorem step_scan1 (k : PK) (nz a : Bool) :
    stepQ (.scan k true nz) (bitS a) = (bitS a, .scan k false (nz || a)) := by
  cases a <;> cases nz <;> rfl

/-- The `pre` phase skips unstarred counters. -/
theorem run_pre (st : Mode) (cnt : ℕ) (cs : List Ctr) (r : List Sym)
    (hc : cnt + cs.length ≤ 15) :
    runQ (.pre st cnt) (cbSyms cs ++ r) =
      (cbSyms cs ++ (runQ (.pre st (cnt + cs.length)) r).1,
        (runQ (.pre st (cnt + cs.length)) r).2) := by
  induction cs generalizing cnt with
  | nil => rfl
  | cons c cs ih =>
    have hbits : ∀ (d : Ctr) (r' : List Sym) (n : ℕ),
        runQ (.pre st n) (ctrSyms d ++ r') = (ctrSyms d ++ (runQ (.pre st n) r').1,
          (runQ (.pre st n) r').2) := by
      intro d r' n
      induction d with
      | nil => rfl
      | cons x d ihd =>
        obtain ⟨b, a⟩ := x
        simp only [ctrSyms, List.cons_append, runQ_cons, step_pre_bit, ihd]
    simp only [List.length_cons] at hc
    have hlt : ¬ 15 < cnt + 1 := by omega
    simp only [cbSyms, List.cons_append, List.append_assoc, runQ_cons, stepQ, kind_sS, hlt,
      if_false, sS_a4, Bool.not_false, if_true]
    rw [hbits, ih (cnt + 1) (by omega)]
    simp only [List.length_cons]
    rw [show cnt + 1 + cs.length = cnt + (cs.length + 1) by omega]

/-- The `dec` phase decrements a counter. -/
theorem run_dec (idx : ℕ) (c : Ctr) (bor nz : Bool) (r : List Sym) :
    runQ (.dec idx bor false nz) (ctrSyms c ++ r) =
      (ctrSyms (decGo bor c).1 ++
          (runQ (.dec idx (decGo bor c).2 false (nz || anyW (decGo bor c).1)) r).1,
        (runQ (.dec idx (decGo bor c).2 false (nz || anyW (decGo bor c).1)) r).2) := by
  induction c generalizing bor nz with
  | nil => simp [ctrSyms, decGo, anyW]
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [ctrSyms, List.cons_append, runQ_cons, step_dec0, step_dec1, decGo, anyW]
    rw [ih]
    simp only [Bool.or_assoc]

/-- The `term` phase copies a zero counter. -/
theorem run_term (idx : ℕ) (c : Ctr) (hz : anyW c = false) (r : List Sym) :
    runQ (.term idx false) (ctrSyms c ++ r) =
      (ctrSyms c ++ (runQ (.term idx false) r).1, (runQ (.term idx false) r).2) := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [anyW, Bool.or_eq_false_iff] at hz
    obtain ⟨ha, hc⟩ := hz
    subst ha
    simp only [ctrSyms, List.cons_append, runQ_cons, step_term0, step_term1, ih hc]

/-- The `scan` phase copies a counter and records a nonzero working digit. -/
theorem run_scan (k : PK) (c : Ctr) (nz : Bool) (r : List Sym) :
    runQ (.scan k false nz) (ctrSyms c ++ r) =
      (ctrSyms c ++ (runQ (.scan k false (nz || anyW c)) r).1,
        (runQ (.scan k false (nz || anyW c)) r).2) := by
  induction c generalizing nz with
  | nil => simp [ctrSyms, anyW]
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [ctrSyms, List.cons_append, runQ_cons, step_scan0, step_scan1, anyW]
    rw [ih]
    simp only [Bool.or_assoc]

/-- The unstarred counters after the current one, then the separator `S`,
start with an unmarked `S` followed by post-safe symbols. -/
theorem cb_sep (cs : List Ctr) (tl : List Sym) :
    ∃ m, cbSyms cs ++ sS false :: tl = sS false :: (m ++ tl) ∧ PostSafe m := by
  induction cs with
  | nil => exact ⟨[], rfl, fun s hs => by simp at hs⟩
  | cons c cs ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨ctrSyms c ++ sS false :: m, ?_, ?_⟩
    · simp only [cbSyms, List.cons_append, List.append_assoc, hm]
    · exact postSafe_append (postSafe_ctr c)
        (postSafe_append (l₁ := [sS false]) postSafe_sS_false hs)

theorem run_head (μ : Mode) (x y : Bool) (r : List Sym) :
    runQ (.d μ false) ([dS x, dS y] ++ r) =
      ([dS x, dS y] ++ (runQ (.pre μ 0) r).1, (runQ (.pre μ 0) r).2) := by
  simp [runQ, stepQ]

/-- **A `D`-mode pass**: on the starred counter `c` (index `|pre| + 1 ≤ 15`)
with no final borrow (value `≥ 1`), the pass writes the decremented counter
and ends with `contD` if the result is nonzero, `contT` if it is zero. -/
theorem dec_pass (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym)
    (hpre : pre.length < 15) (hb : (decGo true c).2 = false) (htl : TailOK tl) :
    runQ (.d .D false) (trvWord x y pre c post tl) =
      (trvWord x y pre (decGo true c).1 post tl,
        .fin (if anyW (decGo true c).1 then .contD else .contT)) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .D x y, run_pre .D 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_dec, hm, runQ_cons]
  simp only [stepQ, kind_sS, hb, Bool.false_or, sS_a4, Bool.or_false, if_false,
    Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord, hm]

/-- **A `T`-mode pass ending the stage at a TDN key**: on a zero counter whose
program key is `tdn*`, the pass erases the star and ends with that key. -/
theorem term_pass_tdn (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym)
    (k : PK) (hpre : pre.length < 15) (hz : anyW c = false)
    (hk : prog (pre.length + 1) = some k) (htdn : k.isTdn = true) (htl : TailOK tl) :
    runQ (.d .T false) (trvWord x y pre c post tl) =
      (trvWord0 x y pre c post tl, .fin (exitKey k false)) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .T x y, run_pre .T 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_term _ c hz, hm, runQ_cons]
  simp only [stepQ, kind_sS, sS_a4, Bool.or_false, if_false, Nat.zero_add, hk, htdn, if_true,
    Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord0, hm]

/-- **A `T`-mode pass moving to the next counter**: on a zero counter whose
program key `k` is not a TDN key, the pass erases the star, stars the next
counter `c'`, and ends with `exitKey k (c' ≠ 0)`. -/
theorem term_pass_move (x y : Bool) (pre : List Ctr) (c c' : Ctr) (post : List Ctr)
    (tl : List Sym) (k : PK) (hpre : pre.length < 15) (hz : anyW c = false)
    (hk : prog (pre.length + 1) = some k) (htdn : k.isTdn = false) (htl : TailOK tl) :
    runQ (.d .T false) (trvWord x y pre c (c' :: post) tl) =
      (trvWord x y (pre ++ [c]) c' post tl, .fin (exitKey k (anyW c'))) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .T x y, run_pre .T 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_term _ c hz]
  simp only [cbSyms, List.cons_append, List.append_assoc, runQ_cons]
  simp only [stepQ, kind_sS, sS_a4, Bool.or_false, if_false, Nat.zero_add, hk, htdn,
    Bool.false_eq_true]
  rw [run_scan, hm, runQ_cons]
  simp only [stepQ, kind_sS, if_false, Bool.false_or, Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord, cbSyms_append, cbSyms, hm]

/-- **Binary decrement**: a counter of value `1 ≤ x < 2^w` decrements to the
counter of value `x - 1`, with no final borrow. -/
theorem decGo_ctrOf (pb : List Bool) (x : ℕ) (h1 : 1 ≤ x) (h2 : x < 2 ^ pb.length) :
    decGo true (ctrOf pb x) = (ctrOf pb (x - 1), false) := by
  induction pb generalizing x with
  | nil => simp at h2; omega
  | cons b pb ih =>
    simp only [List.length_cons, pow_succ] at h2
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hq : 1 ≤ x / 2 := by omega
      have hb : (x % 2 == 1) = false := by simp [hx]
      have e1 : ((x - 1) % 2 == 1) = true := by simp; omega
      have e2 : (x - 1) / 2 = x / 2 - 1 := by omega
      simp only [ctrOf, decGo, hb, Bool.not_false, Bool.and_self, if_true, e1, e2]
      rw [ih (x / 2) hq (by omega)]
    · have hb : (x % 2 == 1) = true := by simp [hx]
      have e1 : ((x - 1) % 2 == 1) = false := by simp; omega
      have e2 : (x - 1) / 2 = x / 2 := by omega
      have hrest : ∀ c : Ctr, decGo false c = (c, false) := by
        intro c
        induction c with
        | nil => rfl
        | cons y c ihc => obtain ⟨b', a'⟩ := y; simp [decGo, ihc]
      simp only [ctrOf, decGo, hb, Bool.not_true, Bool.and_false, if_true, e1, e2, hrest]

/-- **The decrement passes**: before pass `i < v` the leg is in mode `D` on
the word of value `v - i`, and pass `i` emits `contD` (`v - i - 1 ≠ 0`) or
`contT` (`= 0`), writing the word of value `v - i - 1`. -/
theorem leg_run (S : Stage) (v : ℕ) (hS : StageOK S v) :
    ∀ i, i ≤ v → legState S v i = (modeAt v i, S.word (v - i))
  | 0, _ => rfl
  | i + 1, h => by
    have ih := leg_run S v hS i (by omega)
    have hpass := dec_pass S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl hS.pre_lt
      (by rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits)])
      hS.tail
    rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits),
      anyW_ctrOf _ _ (lt_of_le_of_lt (by omega) hS.fits)] at hpass
    have hmi : modeAt v i = .D := by simp [modeAt]; omega
    simp only [legState, ih, hmi]
    rw [show (Stage.word S (v - i)) = trvWord S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl
      from rfl, hpass]
    simp only [finKey, Option.getD_some]
    refine Prod.ext ?_ ?_
    · by_cases h0 : v - i - 1 = 0
      · have : ¬ i + 1 < v := by omega
        simp [h0, keyMode, modeAt, this]
      · have : i + 1 < v := by omega
        simp [h0, keyMode, modeAt, this]
    · show trvWord _ _ _ _ _ _ = trvWord _ _ _ _ _ _
      rw [show v - i - 1 = v - (i + 1) by omega]

/-- **Keys of the decrement passes**: pass `i < v` emits `cont`, `contT`
exactly on the pass whose result is zero. -/
theorem leg_keys_cont (S : Stage) (v : ℕ) (hS : StageOK S v) (i : ℕ) (hi : i < v) :
    legKey S v i = some (if v - i - 1 ≠ 0 then .contD else .contT) := by
  rw [legKey, leg_run S v hS i hi.le]
  have hmi : modeAt v i = .D := by simp [modeAt, hi]
  have hpass := dec_pass S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl hS.pre_lt
    (by rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits)]) hS.tail
  rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits),
    anyW_ctrOf _ _ (lt_of_le_of_lt (by omega) hS.fits)] at hpass
  simp only [hmi]
  rw [show (Stage.word S (v - i)) = trvWord S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl
    from rfl, hpass]
  by_cases h0 : v - i - 1 = 0 <;> simp [finKey, h0]

/-- The zero counter of width `w`. -/
theorem anyW_ctrOf_zero (pb : List Bool) : anyW (ctrOf pb 0) = false := by
  induction pb with
  | nil => rfl
  | cons b pb ih => simp [ctrOf, anyW, ih]

/-- **The exit pass, next stage**: pass `v` emits `exitKey k (c' ≠ 0)` for
the stage's program key `k` and the next counter `c'`, and stars `c'`. -/
theorem leg_key_exit_move (S : Stage) (v : ℕ) (hS : StageOK S v) (k : PK) (c' : Ctr)
    (post' : List Ctr) (hpost : S.post = c' :: post')
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = false) :
    legKey S v v = some (exitKey k (anyW c')) ∧
      (runQ (.d (legState S v v).1 false) (legState S v v).2).1 =
        trvWord S.x S.y (S.pre ++ [ctrOf S.pb 0]) c' post' S.tl := by
  rw [legKey, leg_run S v hS v le_rfl]
  have hmv : modeAt v v = .T := by simp [modeAt]
  simp only [hmv, Nat.sub_self]
  rw [show (Stage.word S 0) = trvWord S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl from rfl, hpost,
    term_pass_move _ _ _ _ _ _ _ k hS.pre_lt (anyW_ctrOf_zero _) hk htdn hS.tail]
  exact ⟨rfl, rfl⟩

theorem tRun_append (s : State) (l₁ l₂ : List Bool) :
    tRun s (l₁ ++ l₂) = ((tRun s l₁).1 ++ (tRun (tRun s l₁).2 l₂).1,
        (tRun (tRun s l₁).2 l₂).2) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons b l ih => simp [tRun, ih]

theorem stepQ_bad (s : Sym) : stepQ .bad s = (s, .bad) := rfl

theorem runQ_bad (l : List Sym) : (runQ .bad l).2 = .bad := by
  induction l with
  | nil => rfl
  | cons s l ih => simpa [runQ, stepQ_bad] using ih

/-- Under the codebook, the table simulates every non-failing structural run. -/
theorem tRun_sim (φ : Q → State)
    (hφ : ∀ (q : Q) (s : Sym), Reach q → (stepQ q s).2 ≠ .bad →
      tRun (φ q) s.bits = ((stepQ q s).1.bits, φ (stepQ q s).2)) :
    ∀ (l : List Sym) (q : Q), Reach q → (runQ q l).2 ≠ .bad →
      tRun (φ q) (symBits l) = (symBits (runQ q l).1, φ (runQ q l).2)
  | [], _, _, _ => rfl
  | s :: l, q, hq, hne => by
    have hs : (stepQ q s).2 ≠ .bad := by
      intro hb
      apply hne
      rw [runQ_cons]
      simp only
      rw [hb]
      exact runQ_bad l
    have ih := tRun_sim φ hφ l (stepQ q s).2 (Reach.next s hq hs)
      (by rw [runQ_cons] at hne; exact hne)
    simp only [symBits, List.flatMap_cons] at ih ⊢
    rw [tRun_append, hφ q s hq hs, ih, runQ_cons]
    rfl

/-- **One pass in the table**: under the codebook, if the structural pass in
mode `μ` on the word `l` ends with key `k`, the table started at the header
state `initial μ` on `1 · bits l` outputs `1 · bits` of the structural output
and ends at a final state of live key `k`. -/
theorem table_pass (hC : TrvCodebook) (μ : Mode) (l : List Sym) (k : Key)
    (hk : (runQ (.d μ false) l).2 = .fin k) :
    (tRun (initial μ) (true :: symBits l)).1 = true :: symBits (runQ (.d μ false) l).1 ∧
      finalKey (tRun (initial μ) (true :: symBits l)).2 = some (.live k) := by
  obtain ⟨φ, h0, h1, h2⟩ := hC
  have hsim := tRun_sim φ h1 l (.d μ false) (Reach.start μ) (by rw [hk]; simp)
  have e : tRun (initial μ) (true :: symBits l) =
      (true :: symBits (runQ (.d μ false) l).1, φ (.fin k)) := by
    simp only [tRun, (h0 μ).1, (h0 μ).2, hsim, hk]
  rw [e]
  exact ⟨rfl, h2 k⟩

/-- **The whole leg in the table** (modulo `TrvCodebook`): for a stage with
counter value `v`, the table's final key of pass `i < v` is `cont` (`contD`
while the decremented counter is nonzero, `contT` on the pass reaching zero),
and every pass writes the next pass's word. -/
theorem leg_keys_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v) (i : ℕ)
    (hi : i < v) :
    tableKey S v i = some (.live (if v - i - 1 ≠ 0 then .contD else .contT)) ∧
      (tRun (initial (legState S v i).1) (true :: symBits (legState S v i).2)).1 =
        true :: symBits (legState S v (i + 1)).2 := by
  have hk := leg_keys_cont S v hS i hi
  unfold legKey at hk
  have hfin : (runQ (.d (legState S v i).1 false) (legState S v i).2).2 =
      .fin (if v - i - 1 ≠ 0 then .contD else .contT) := by
    revert hk
    cases (runQ (.d (legState S v i).1 false) (legState S v i).2).2 <;> simp [finKey]
  obtain ⟨h1, h2⟩ := table_pass hC _ _ _ hfin
  exact ⟨h2, h1⟩

/-- **The exit pass in the table, next stage** (modulo `TrvCodebook`): the
key is `exitKey k (c' ≠ 0)` and the output word stars the next counter. -/
theorem leg_exit_move_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v)
    (k : PK) (c' : Ctr) (post' : List Ctr) (hpost : S.post = c' :: post')
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = false) :
    tableKey S v v = some (.live (exitKey k (anyW c'))) ∧
      (tRun (initial (legState S v v).1) (true :: symBits (legState S v v).2)).1 =
        true :: symBits (trvWord S.x S.y (S.pre ++ [ctrOf S.pb 0]) c' post' S.tl) := by
  obtain ⟨h, hw⟩ := leg_key_exit_move S v hS k c' post' hpost hk htdn
  unfold legKey at h
  have hfin : (runQ (.d (legState S v v).1 false) (legState S v v).2).2 =
      .fin (exitKey k (anyW c')) := by
    revert h
    cases (runQ (.d (legState S v v).1 false) (legState S v v).2).2 <;> simp [finKey]
  obtain ⟨h1, h2⟩ := table_pass hC _ _ _ hfin
  exact ⟨h2, by rw [h1, hw]⟩

end Tile.Construction.Travel.RouteOK



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

/-- Axis interpolation keeps the first coordinate between its endpoints. -/
theorem axisSegment_x_between (a b q : Pt) (hq : q ∈ axisSegment a b) :
    min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 := by
  by_cases hx0 : b.1 - a.1 = 0
  · have hab : a.1 = b.1 := by omega
    by_cases hy0 : b.2.1 - a.2.1 = 0
    · have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
          (a.1, a.2.1,
            a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * ((i + 1 : Nat) : Int))) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1,
            a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
  · by_cases hp : 0 < b.1 - a.1
    · have hablt : a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
          (a.1 + ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn : i < (b.1 - a.1).natAbs := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
      omega
    · have hneg : b.1 - a.1 < 0 := by omega
      have hablt : ¬a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun (i : Nat) =>
          (a.1 + (-1 + -(i : Int)), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [show b.1 - a.1 = -(a.1 - b.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)] at hn'
      omega

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

end Tile.Construction.Passes.Fan.Station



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

-- source: Tile.Construction.Passes.Delay.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Driver

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (rawStorePiece μ p s b).map Prod.fst =
      rawStorePositions p b (delta s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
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

theorem nativeStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeStorePiece μ p s b).map Prod.fst =
      nativeStorePositions p b (delta s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (delta s b).1) (storeX p)
      (rawStorePiece μ p s b) (changedStoreTile μ p s b)
      (storeBridge μ p s b) rfl

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeReturnPiece μ p s b).map Prod.fst =
      nativeReturnPositions p (delta s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath μ p s b).map Prod.fst =
      returnPathPositions p (delta s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (delta s b).1).length)
        (fun i => let q := returnPoint p (delta s b).1 i;
          northShift (sourceStoreY (delta s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile μ p s b)
        (crossesDown p (delta s b).1)
        (returnBridge μ p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

theorem localMoves_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst =
      stationPositions p b (delta s b).1 := by
  simp only [localMoves, stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, nativeReturn_positions]
  rfl

end Tile.Construction.Passes.Delay.Positions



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

theorem reader_bound (b : Bool) : Bounded (-1) (readerPositions b) := by
  unfold Bounded
  cases b <;> decide

theorem store_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (nativeStorePositions p b w) := by
  unfold Bounded
  cases p <;> cases b <;> cases w <;> decide

theorem return_bound (p : Parity) (w : Bool) :
    Bounded (-1) (nativeReturnPositions p w) := by
  unfold Bounded
  cases p <;> cases w <;> decide

theorem guide_bound : Bounded (-1) guidePositions := by
  unfold Bounded
  decide

/-- The station rectangle follows componentwise from its source paths.
Parity and bit cases are confined to each small coordinate component. -/
theorem station_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_bound b q hr
  · exact store_bound p b w q hs
  · exact return_bound p w q ht
  · exact guide_bound q hg
  · subst q; decide

theorem segment_bound (first : Bool) : Bounded (-1) (segmentPositions first) := by
  unfold Bounded
  cases first <;> decide

theorem head_bound : Bounded (-1) headGeom := by unfold Bounded; decide

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

/-- Axis interpolation also stays between the endpoint y coordinates.
When x changes, y is constant; otherwise exchange x and y and reuse the
source interpolation theorem. -/
theorem axisSegment_y_between (a b q : Pt)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 := by
  by_cases hx : b.1-a.1 = 0
  · have hswap : (Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b).map swapXY =
        Tile.Construction.Passes.Fan.StructuralGuide.axisSegment (swapXY a) (swapXY b) := by
      simp [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,swapXY,hx,List.map_map,
          Function.comp_def]
      split_ifs <;> simp [List.map_map,Function.comp_def,swapXY]
    have hm := List.mem_map_of_mem (f := swapXY) hq
    rw [hswap] at hm
    exact Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between _ _ _ hm
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),
          a.2.1,a.2.2)) := by
      simpa [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨min_le_left _ _,le_max_left _ _⟩

/-- A source polyline stays in every rectangle containing its corners.
The proof is independent of path length and of DELAY control labels. -/
theorem polyline_xy_bounds (xs : List Pt) (xlo xhi ylo yhi : Int) :
    (∀ q ∈ xs, xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi) →
    ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs,
      xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi := by
  induction xs with
  | nil => simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_cons,
          List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hx := Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between a b q hs
        have hy := axisSegment_y_between a b q hs
        have hxl := le_min ha.1 hb.1
        have hxu := max_le ha.2.1 hb.2.1
        have hyl := le_min ha.2.2.1 hb.2.2.1
        have hyu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

theorem mem_cleanAfter (previous : Pt) (xs : List Pt) {q : Pt}
    (hq : q ∈ cleanAfter previous xs) : q ∈ xs := by
  induction xs generalizing previous with
  | nil => simp [cleanAfter] at hq
  | cons a rest ih =>
    simp only [cleanAfter] at hq
    split_ifs at hq
    · exact List.mem_cons_of_mem _ (ih _ hq)
    · rcases List.mem_cons.mp hq with heq | hr
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons_of_mem _ (ih _ hr)

theorem mem_cleanCorners (xs : List Pt) {q : Pt}
    (hq : q ∈ cleanCorners xs) : q ∈ xs := by
  cases xs with
  | nil => simp [cleanCorners] at hq
  | cons a rest =>
    rcases List.mem_cons.mp hq with heq | hr
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons_of_mem _ (mem_cleanAfter a rest hr)

/-- Bounds of the source excursion corners, with the first-pass cap
restricted to its actual offset 17.  No path cells are enumerated. -/
theorem excursionCorners_bounds (v : Int) (bit first final : Bool)
    (hvlo : 1 ≤ v) (hvhi : v ≤ 17) (hfirst : first = true → v = 17) :
    ∀ q ∈ excursionCorners 31 0 v bit first final,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners] at hfirst ⊢ <;> omega

theorem excursionPoints_bounds (ph : Nat) (bit first final : Bool)
    (hvlo : 1 ≤ depositOffset ph) (hvhi : depositOffset ph ≤ 17)
    (hfirst : first = true → depositOffset ph = 17) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  apply polyline_xy_bounds
  intro q hq
  exact excursionCorners_bounds _ _ _ _ hvlo hvhi hfirst q (mem_cleanCorners _ hq)

theorem tailPoints_bounds (fromZ1 : Bool) :
    ∀ q ∈ tailPoints 31 0 fromZ1,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ -1 ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  cases fromZ1 <;> decide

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

theorem prefixPoints_bounds (k : DKey)
    (hdep : ∀ ph bit first final, k = .deposit ph bit first final →
      1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
      (first = true → depositOffset ph = 17)) :
    ∀ q ∈ prefixPoints 31 0 k,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if k.first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  cases k with
  | dormant => simp [prefixPoints]
  | idle ph => exact tailPoints_bounds false
  | deposit ph bit first final =>
    have hd := hdep ph bit first final rfl
    have he := excursionPoints_bounds ph bit first final hd.1 hd.2.1 hd.2.2
    intro q hq
    cases final
    · simp only [prefixPoints,Bool.false_eq_true,if_false,List.mem_append] at hq
      rcases hq with hex | ht
      · exact he q hex
      · have h := tailPoints_bounds true q (List.mem_of_mem_drop ht)
        change -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25
        cases first <;> simp_all <;> omega
    · exact he q hq

theorem serial_prefix_bound (s : DState) :
    Bounded (if (keyOf s).first then -15 else -1)
      (serialPrefixPositions (keyOf s)) := by
  have hp := prefixPoints_bounds (keyOf s) (fun ph bit first final hk => by
    have h := keyOf_deposit_conditions s ph bit first final hk
    exact ⟨h.1,h.2.1,h.2.2.1⟩)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have h := hp _ (List.getElem_mem i.isLt)
  simpa [pointPosition,point,pos] using h

/-- The source continuing prefix, including its final fork, satisfies the
stage rectangle for every actual source control state. -/
theorem prefix_bound (s : DState) :
    Bounded (if (keyOf s).first then -15 else -1) (prefixGeom (keyOf s)) := by
  intro q hq
  unfold prefixGeom at hq
  split_ifs at hq
  · rcases List.mem_append.mp hq with hs | hf
    · exact serial_prefix_bound s q hs
    · simp only [List.mem_singleton] at hf
      subst q
      cases (keyOf s).first <;> decide
  · simp at hq

/-- Final output controls cannot carry the first-pass cap.  Thus their
gate paths satisfy the ordinary y lower bound, not the first-prefix bound. -/
theorem gate_bound (s : DState) : Bounded (-1) (zGeom (keyOf s)) := by
  intro q hq
  by_cases hf : (keyOf s).final = true
  · rw [zGeom,if_pos hf] at hq
    have hfirst : (keyOf s).first = false := by
      cases hk : keyOf s with
      | dormant => simp [hk,DKey.final] at hf
      | idle ph => simp [hk,DKey.final] at hf
      | deposit ph bit first final =>
        have hc := keyOf_deposit_conditions s ph bit first final hk
        have hz : final = true := by simpa [hk,DKey.final] using hf
        simpa [hk,DKey.first] using (hc.2.2.2 hz).2
    have h := serial_prefix_bound s q hq
    simpa [hfirst] using h
  · simp [zGeom,hf] at hq

/-- Consecutive scheduled output phases can only start at offsets 1 or 2.
This is arithmetic on the 32-phase controller, independent of route cells. -/
theorem consecutive_output_offset : ∀ ph : Fin 32, outputPhase ph = true →
    outputPhase ⟨(ph.val + 1) % 32, Nat.mod_lt _ (by omega)⟩ = true →
    depositOffset ph.val ≤ 2 := by decide

/-- A deposit key retains the valid source state's scheduled phase. -/
theorem keyOf_deposit_phase (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    ∃ hph : ph < 32, outputPhase ⟨ph,hph⟩ = true := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hp : n.val = ph := (DKey.deposit.inj heq).1
      subst ph
      refine ⟨n.isLt,?_⟩
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      exact hv.1

/-- Continuing excursions reach at most one cell above the output offset.
The first-pass cap extends downward and does not change this bound. -/
theorem excursion_upper (ph : Nat) (bit first : Bool) (U : Int)
    (hvlo : 1 ≤ depositOffset ph) (hvhi : depositOffset ph ≤ 17)
    (hfirst : first = true → depositOffset ph = 17)
    (hU : 8 ≤ U) (hvU : depositOffset ph + 1 ≤ U) :
    ∀ q ∈ excursionPoints 31 0 ph bit first false, q.2.1 ≤ U := by
  have hc : ∀ q ∈ excursionCorners 31 0 (depositOffset ph) bit first false,
      q.2.1 ≤ U := by
    cases bit <;> cases first <;>
      simp [excursionCorners] at hfirst ⊢ <;> omega
  have hb := polyline_xy_bounds
    (cleanCorners (excursionCorners 31 0 (depositOffset ph) bit first false))
    (-3) 51 (if first then -15 else -1) U (by
      intro q hq
      have hm := mem_cleanCorners _ hq
      have h := excursionCorners_bounds _ _ _ _ hvlo hvhi hfirst q hm
      exact ⟨h.1,h.2.1,h.2.2.1,hc q hm⟩)
  intro q hq
  exact (hb q hq).2.2.2

theorem tailPoints_y (fromZ1 : Bool) : ∀ q ∈ tailPoints 31 0 fromZ1,
    2 ≤ q.2.1 ∧ q.2.1 ≤ 8 := by cases fromZ1 <;> decide

/-- Upper bound for a continuing source prefix, parametrized by the
scheduled deposit offset. Final keys contribute no continuing prefix. -/
theorem prefix_upper (s : DState) (U : Int) (hU : 8 ≤ U)
    (hdep : ∀ ph bit first, keyOf s = .deposit ph bit first false →
      depositOffset ph + 1 ≤ U) :
    ∀ q ∈ prefixGeom (keyOf s), q 1 ≤ U := by
  intro q hq
  unfold prefixGeom at hq
  split_ifs at hq with hcont
  · rcases List.mem_append.mp hq with hq | hq
    · have hp : ∀ r ∈ prefixPoints 31 0 (keyOf s), r.2.1 ≤ U := by
        intro r hr
        cases hk : keyOf s with
        | dormant => simp [hk,Tile.Construction.Passes.Delay.West.continuing] at hcont
        | idle ph =>
          exact le_trans (tailPoints_y false r (by simpa [hk,prefixPoints] using hr)).2 hU
        | deposit ph bit first final =>
          cases final
          · have hd := keyOf_deposit_conditions s ph bit first false hk
            have he := excursion_upper ph bit first U hd.1 hd.2.1 hd.2.2.1 hU
              (hdep ph bit first hk)
            have hr' : r ∈ excursionPoints 31 0 ph bit first false ++
                (tailPoints 31 0 true).drop 1 := by simpa [hk,prefixPoints] using hr
            rcases List.mem_append.mp hr' with hr' | hr'
            · exact he r hr'
            · exact le_trans (tailPoints_y true r (List.mem_of_mem_drop hr')).2 hU
          · simp [hk,Tile.Construction.Passes.Delay.West.continuing] at hcont
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      exact hp _ (List.getElem_mem i.isLt)
    · simp only [List.mem_singleton] at hq
      subst q
      exact hU
  · simp at hq

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.StageBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StageBoxes

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Positions

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageNear

theorem reader_rect (b : Bool) : Encloses stationRect (readerPositions b) := by
  unfold Encloses
  cases b <;> decide

theorem store_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (nativeStorePositions p b w) := by
  unfold Encloses
  cases p <;> cases b <;> cases w <;> decide

theorem return_rect (p : Parity) (w : Bool) :
    Encloses stationRect (nativeReturnPositions p w) := by
  unfold Encloses
  cases p <;> cases w <;> decide

theorem guide_rect : Encloses stationRect guidePositions := by
  unfold Encloses
  decide

/-- The station occupies y≤20; the reset segment and head begin at y=8.
This rules out their forward-generation contact without a pair census. -/
theorem station_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_rect b q hr
  · exact store_rect p b w q hs
  · exact return_rect p w q ht
  · exact guide_rect q hg
  · subst q; decide

theorem segment_rect (first : Bool) : Encloses segmentRect (segmentPositions first) := by
  unfold Encloses
  cases first <;> decide

theorem head_rect : Encloses headRect headGeom := by
  unfold Encloses
  decide

end Tile.Construction.Passes.Delay.StageBoxes



end

-- source: Tile.Construction.Passes.Delay.StagePrefixNear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StagePrefixNear

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StageNear

/-- Every continuing prefix is below y=19, including the first cap. -/
theorem continuing_prefix_upper (s : DState) :
    ∀ q ∈ prefixGeom (keyOf s), q 1 ≤ 18 :=
  prefix_upper s 18 (by omega) (fun ph bit first hk => by
    have h := keyOf_deposit_conditions s ph bit first false hk
    omega)

end Tile.Construction.Passes.Delay.StagePrefixNear



end

-- source: Tile.Construction.Passes.Delay.Stage
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StagePrefixNear

open Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Construction.Passes.Delay.StageBoxes

open Tile.Construction.Passes.Delay.StageNear

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey isOutPhase)

section Keys

variable {w : List Bool}

open Tile.Construction.Passes.Delay.Word Tile.Construction.Passes.Delay.Transducer in
/-- **The key of pass `g`** (`g ≤ p_{L-1}`): idle at an idle phase, or the
deposit of output `m` at `g = p_m`. -/
theorem passKey_cases (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) :
    (isOutPhase (g % 32) = false ∧ passKey w g = .idle (g % 32)) ∨
    (∃ m < w.length, g = phasePass m ∧ isOutPhase (g % 32) = true ∧
      passKey w g = .deposit (g % 32) ((w[w.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = w.length - 1))) := by
  obtain ⟨hdep, hidle⟩ := stage_keys w hw hL
  by_cases hout : phasePass (outsBefore g) = g
  · right
    have hm := outsBefore_le_last w g hg
    refine ⟨outsBefore g, by omega, hout.symm, (output_iff g).1 hout, ?_⟩
    have := hdep (outsBefore g) (by omega)
    rw [hout] at this
    exact this
  · left
    refine ⟨?_, hidle g hg hout⟩
    cases h : isOutPhase (g % 32)
    · rfl
    · exact absurd ((output_iff g).2 h) hout

theorem passKey_first (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) (h : (passKey w g).first = true) : g = 0 := by
  rcases passKey_cases hw hL g hg with ⟨-, hk⟩ | ⟨m, -, hgm, -, hk⟩
  · rw [hk] at h; simp [DKey.first] at h
  · rw [hk] at h
    simp only [DKey.first, decide_eq_true_eq] at h
    subst h
    simp [hgm, Tile.Construction.Passes.Delay.Transducer.phasePass]

end Keys

section Cells

variable (p0 : Parity) (w : List Bool)

end Cells

theorem st_bound (p : Parity) (b bp : Bool) : Bounded (-1) (geom p b bp) :=
  station_bound p b bp

theorem route_bound : Bounded (-1) segGeomF ∧ Bounded (-1) segGeomM ∧ Bounded (-1) headGeom :=
  ⟨segment_bound true,segment_bound false,head_bound⟩

section Apart

variable {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

theorem pre_ylo (hg : g ≤ lastPass w) (h : 1 ≤ g) :
    (-1 : ℤ) ≤ (if (passKey w g).first then -15 else -1) := by
  cases hf : (passKey w g).first
  · simp
  · exact absurd (passKey_first hw hL g hg hf) (by omega)

end Apart

end Tile.Construction.Passes.Delay.Stage



end

-- source: Tile.Construction.Chain.Word
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Word

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Edge)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Chain.MarkedCounter (Stage)

open Tile.Construction.Chain.MarkedCounter.V2

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

open Tile.Construction.Select.Select (encF enc)

theorem recsFrom_cb (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) :
    ∀ (k r : ℕ), recsFrom { c with cb := x } mk r k = recsFrom c mk r k
  | 0, _ => rfl
  | k + 1, r => by simp only [recsFrom, recsFrom_cb c mk x k (r + 1)]; rfl

section Codec

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe seedWord seedContent seedMarks)

open Tile.Construction.Model.WordCodec (tileIdx)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) (hn : code.tiles.length = n)

end Codec

end Tile.Construction.Chain.Word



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

-- source: Tile.Construction.Passes.Out.WindowGate
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.WindowGate

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.Templates (GenKind chainRoles kinds0 kinds1 kinds3 kindCells)

/-- `place` is injective in the turned point. -/
theorem place_inj {n : ℕ} {b : Position 3} {s s' : ℕ} {v w : Pt}
    (h : place n b s v = place n b s' w) : rot v s = rot w s' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [place] at h0 h1 h2
  generalize rot v s = p at h0 h1 h2 ⊢
  generalize rot w s' = q at h0 h1 h2 ⊢
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  simp [vec] at h0 h1 h2
  simp only [Prod.mk.injEq]
  exact ⟨by linarith, by linarith, by linarith⟩

end Tile.Construction.Passes.Out.WindowGate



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

/-- At the last generation the key is the final deposit. -/
theorem key_last (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation = lastGeneration run.original.bits) :
    run.key = .deposit (lastGeneration run.original.bits % 32) true false true := by
  rw [run_key_eq, hg]
  exact (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).2

/-- An idle key is not the last generation. -/
theorem lt_of_idle (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits) {phase : ℕ}
    (hk : run.key = .idle phase) : run.generation < lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with h | h
  · exact h
  · rw [key_last run hw h] at hk
    cases hk

/-- A continuing key is not the last generation. -/
theorem lt_of_continuing (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits)
    (hk : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    run.generation < lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with h | h
  · exact h
  · rw [key_last run hw h] at hk
    cases hk

theorem bitRun_length {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool), (bitRun delta s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp only [bitRun, List.length_cons, bitRun_length delta _ w]

theorem output_length (m : Engine) (w : List Bool) : (Engine.output m w).length = w.length :=
  bitRun_length _ _ _

theorem tdm_bitRun (j : Fin 3) :
    ∀ (s : (Engine.tdm j).State) (w : List Bool), (bitRun (Engine.tdm j).delta s w).1 = w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun]
    rw [tdm_bitRun j _ w]
    rfl

theorem tdm_output (j : Fin 3) (w : List Bool) : Engine.output (.tdm j) w = w :=
  tdm_bitRun j _ w

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Transport.BayWord
section

set_option autoImplicit false

namespace Tile.Construction.Transport.BayWord

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage cursorMarks)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Fan.StructuralWord (fanRun fanInit bayBit chainDigits fan_word)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **The marks of the bay word**: the stage marks after the last ALIGN/PACE phase. -/
theorem stage_fan (lv : ℕ × Fin 4) {j n : ℕ} (hj : j < n) :
    stage lv j n (n + 1) = ⟨none, none, some (j + 1), some lv, none, some j⟩ := by
  unfold stage cursorMarks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stage_fan_sstar (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).sstar = none := by rw [stage_fan lv hj]

theorem stage_fan_bdag (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).bdag = some (j + 1) := by rw [stage_fan lv hj]

end Tile.Construction.Transport.BayWord



end

-- source: Tile.Construction.Travel.Word
section

set_option autoImplicit false

namespace Tile.Construction.Travel.Word

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms postSyms sTarget)

open Tile.Construction.Travel.RouteOK (bitS sS eS dS ctrSyms trvWord trvWord0 symBits ctrOf anyW Stage StageOK TailOK PostSafe tRun modeAt prog exitKey PK Ctr)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (encF enc)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedCounters pad5)

open Tile.Construction.Travel.TrvKey (Key Mode)

open Tile.Construction.Travel.TrvControl (finalKey initial FinalKey)

open Tile.Construction.Passes.Out.OutgoingSource (Engine)

theorem bitRun_travel (μ : Mode) : ∀ (s : Tile.Construction.Travel.TrvControl.State)
    (w : List Bool),
    Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.delta (.travel μ)) s w = tRun s w
  | _, [] => rfl
  | s, b :: w => by
      have ih := bitRun_travel μ (Tile.Construction.Travel.TrvControl.step s b) w
      simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun, tRun, Engine.delta]
      rw [ih]
      rfl

/-- **TravelSymBridge-1.** The installed TRAVEL engine is `tRun` from its header state. -/
theorem engine_travel_eq_tRun (μ : Mode) (w : List Bool) :
    Engine.output (.travel μ) w = (tRun (initial μ) w).1 ∧
      Engine.finalState (.travel μ) w = (tRun (initial μ) w).2 := by
  have h := bitRun_travel μ (initial μ) w
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem symBits_toT_sym (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : symBits (toT s) =
    encF s := by
  cases s <;> rfl

theorem symBits_append (l₁ l₂ : List Tile.Construction.Travel.RouteOK.Sym) :
    symBits (l₁ ++ l₂) = symBits l₁ ++ symBits l₂ := by
  simp [symBits]

/-- **TravelSymBridge-2.** -/
theorem symBits_toT (l : List Tile.Construction.Passes.Out.CarriedWord.Sym) :
    symBits (l.flatMap toT) = bits l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [List.flatMap_cons, symBits_append, ih, symBits_toT_sym,
          Tile.Construction.Select.SiteIndex.bits_cons]

theorem toT_cnts (c : List (Bool × Bool)) :
    (c.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2).flatMap toT =
        ctrSyms c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
      obtain ⟨b, a⟩ := x
      rw [List.map_cons, List.flatMap_cons, ih]
      rfl

theorem toT_cbSyms_unstarred (ss : Option ℕ) : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    (∀ j, i ≤ j → j < i + cs.length → ss ≠ some j) →
    (Tile.Construction.Passes.Out.CarriedWord.cbSyms ss i cs).flatMap toT =
        Tile.Construction.Travel.RouteOK.cbSyms cs
  | _, [], _ => rfl
  | i, c :: cs, h => by
      have hi : decide (ss = some i) = false := by
        simpa using h i le_rfl (by simp)
      have ih := toT_cbSyms_unstarred ss (i + 1) cs
        (fun j h1 h2 => h j (by omega) (by simp; omega))
      simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, hi, List.flatMap_cons,
          List.flatMap_append, toT_cnts, ih]
      rfl

theorem trvTail_eq (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) (y : Option ℕ) :
    trvTail { c with cb := x } { mk with sstar := y } = trvTail c mk := by
  simp only [trvTail, Tile.Construction.Chain.Word.recsFrom_cb,
      Tile.Construction.Chain.Word.recsFrom_sstar]
  rfl

/-- A rendered word with the star on the counter `ctr` is `trvWord`. -/
theorem render_toT_star (c : Content) (mk : Marks) (pre : List Ctr) (ctr : Ctr)
    (post : List Ctr) (hcb : c.cb = pre ++ ctr :: post) (hs : mk.sstar = some pre.length) :
    (render c mk).flatMap toT = trvWord c.dig.1 c.dig.2 pre ctr post (trvTail c mk) := by
  have h1 := toT_cbSyms_unstarred (some pre.length) 0 pre (fun j _ h2 => by simp; omega)
  have h2 := toT_cbSyms_unstarred (some pre.length) (pre.length + 1) post
    (fun j h1 _ => by simp; omega)
  rw [Tile.Construction.Chain.Word.render_eq, hcb, cw_cbSyms_append, hs, Nat.zero_add]
  simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.flatMap_append,
      List.flatMap_cons, h1, h2, toT_cnts,
    decide_true, Tile.Construction.Chain.Word.tailSyms, trvWord, trvTail, List.cons_append,
        List.append_assoc]
  rfl

/-- A rendered word with no star whose counter block is `pre ++ ctr :: post` is `trvWord0`. -/
theorem render_toT_none (c : Content) (mk : Marks) (pre : List Ctr) (ctr : Ctr)
    (post : List Ctr) (hcb : c.cb = pre ++ ctr :: post) (hs : mk.sstar = none) :
    (render c mk).flatMap toT = trvWord0 c.dig.1 c.dig.2 pre ctr post (trvTail c mk) := by
  have h1 := toT_cbSyms_unstarred none 0 pre (fun j _ _ => by simp)
  have h2 := toT_cbSyms_unstarred none (pre.length + 1) post (fun j _ _ => by simp)
  rw [Tile.Construction.Chain.Word.render_eq, hcb, cw_cbSyms_append, hs, Nat.zero_add]
  simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.flatMap_append,
      List.flatMap_cons, h1, h2, toT_cnts,
    Tile.Construction.Chain.Word.tailSyms, trvWord0, trvTail, List.cons_append, List.append_assoc]
  rfl

theorem slot_last (N k j : ℕ) (hj : j + 1 = (chainVals N k).length) :
    slot k j = Tile.Construction.Chain.Word.chainLast k := by
  unfold slot
  rcases chain_shape N k with h | h | h <;> omega

theorem ctrOf_zero : ∀ (pb : List Bool), ctrOf pb 0 = pb.map fun b => (b, false)
  | [] => rfl
  | b :: pb => by simp [ctrOf, ctrOf_zero pb]

theorem spentC_slot (N k j : ℕ) (hs : slot k j < 15) :
    spentC ((seedCB N).getD (slot k j) []) = ctrOf (pbOf N k j) 0 := by
  rw [ctrOf_zero, pbOf, spentC, List.map_map]
  rfl

theorem preCB_succ (N k j : ℕ) (hs : slot k j < 15) :
    preCB N k (j + 1) = preCB N k j ++ [ctrOf (pbOf N k j) 0] := by
  have hl := seedCB_length N
  have hd : j < ((seedCB N).drop (sTarget k)).length := by
    simp only [List.length_drop, hl]; unfold slot at hs; omega
  rw [← spentC_slot N k j hs, preCB, preCB, List.take_succ_eq_append_getElem hd, List.map_append,
    List.append_assoc, List.getElem_drop, getD_eq_getElem' (by rw [hl]; exact hs)]
  rfl

theorem postCB_succ (N k j : ℕ) (hs : slot k j + 1 < 15) :
    postCB N k j = ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1)) :: postCB N k (j + 1) := by
  have hs' : slot k (j + 1) < 15 := by unfold slot at hs ⊢; omega
  have hl := seedCB_length N
  rw [← seedCB_slot N k (j + 1) hs', postCB, postCB,
    List.drop_eq_getElem_cons (by rw [hl]; exact hs), getD_eq_getElem' (by rw [hl]; exact hs')]
  rfl

/-- The block of the first pass of stage `0` is the canonical block. -/
theorem stageCB_first (N k : ℕ) (hs : slot k 0 < 15) :
    stageCB N k 0 (stageVal N k 0) = seedCB N := by
  have hl := seedCB_length N
  rw [stageCB, ← seedCB_slot N k 0 hs, preCB, postCB, List.take_zero, List.map_nil,
    List.append_nil, getD_eq_getElem' (by rw [hl]; exact hs)]
  simp only [slot, Nat.add_zero]
  rw [← List.drop_eq_getElem_cons, List.take_append_drop]

/-- `spend` as take / spent middle / drop. -/
theorem spend_split (l : List Ctr) (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi < l.length) :
    Tile.Construction.Chain.Word.spend lo hi l =
      l.take lo ++ ((l.drop lo).take (hi - lo)).map spentC ++
        spentC (l.getD hi []) :: l.drop (hi + 1) := by
  rw [getD_eq_getElem' hhi]
  apply List.ext_getElem
  · simp [Tile.Construction.Chain.Word.length_spend]; omega
  · intro i h1 h2
    simp only [Tile.Construction.Chain.Word.spend, List.getElem_mapIdx]
    by_cases ha : i < lo
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
      simp [show ¬ (lo ≤ i) by omega]
    · by_cases hb : i < hi
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.length_take,
          List.length_drop]
        rw [if_pos ⟨by omega, by omega⟩]
        simp only [Tile.Construction.Chain.Word.zeroW, spentC]
        congr 2
        omega
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases hc : i = hi
        · subst hc
          simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
          rw [if_pos ⟨by omega, le_rfl⟩]
          have : i - (min lo l.length + min (i - lo) (l.length - lo)) = 0 := by omega
          simp only [this, List.getElem_cons_zero, Tile.Construction.Chain.Word.zeroW, spentC]
        · have hlen : (l.take lo ++ ((l.drop lo).take (hi - lo)).map spentC).length = hi := by
            simp; omega
          obtain ⟨t, ht⟩ : ∃ t, i - hi = t + 1 := ⟨i - hi - 1, by omega⟩
          simp only [hlen, ht, List.getElem_cons_succ, List.getElem_drop]
          rw [if_neg (by omega)]
          congr 1
          omega

/-- The final block of the last stage is `spend (sTarget k) (chainLast k) (seedCB N)`. -/
theorem stageCB_last (N k j : ℕ) (hj : j + 1 = (chainVals N k).length) :
    preCB N k j ++ ctrOf (pbOf N k j) 0 :: postCB N k j =
      Tile.Construction.Chain.Word.spend (sTarget k) (Tile.Construction.Chain.Word.chainLast k)
          (seedCB N) := by
  have hs : slot k j < 15 := slot_lt N k j (by omega)
  have hlast := slot_last N k j hj
  have hl := seedCB_length N
  rw [spend_split _ _ _ (by rw [← hlast]; unfold slot; omega) (by rw [hl, ← hlast]; exact hs),
    ← hlast, ← spentC_slot N k j hs, preCB, postCB]
  simp only [slot, Nat.add_sub_cancel_left, List.append_assoc]

/-- **StageWord.** -/
theorem stageWord_eq (c : Content) (mk : Marks) (N k j q : ℕ)
    (hj : j < (chainVals N k).length) :
    stageWord c mk N k j q =
      true :: symBits ((stageOf c mk N k j).word (stageVal N k j - q)) := by
  have hs := slot_lt N k j hj
  unfold stageWord
  rw [← symBits_toT, render_toT_star _ _ (preCB N k j) (ctrOf (pbOf N k j) (stageVal N k j - q))
    (postCB N k j) rfl (by simp [preCB_length N k j hs]), trvTail_eq]
  rfl

/-- The first TRAVEL word of chain `k` is LIFT₁'s output word (§1.3). -/
theorem stageWord_first (c : Content) (mk : Marks) (N k : ℕ) (hcb : c.cb = seedCB N) :
    stageWord c mk N k 0 0 = true :: bits (render c { mk with sstar := some (sTarget k) }) := by
  have hs : slot k 0 < 15 := slot_lt N k 0 (by rcases chain_shape N k with h | h | h <;> omega)
  unfold stageWord
  rw [Nat.sub_zero, stageCB_first N k hs, ← hcb]
  rfl

/-- **W4, decrement pass.** On pass `q < V_j` of stage `j` the installed TRAVEL engine (mode
`modeAt V_j q = D`) writes the word of pass `q + 1` and ends with `contD` (`V_j - q - 1 ≠ 0`)
or `contT`. -/
theorem travel_step (c : Content) (mk : Marks) (N k j q : ℕ) (hj : j < (chainVals N k).length)
    (hq : q < stageVal N k j) :
    Engine.output (.travel (modeAt (stageVal N k j) q)) (stageWord c mk N k j q) =
        stageWord c mk N k j (q + 1) ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) q))
          (stageWord c mk N k j q)) =
        some (.live (if stageVal N k j - q - 1 ≠ 0 then .contD else .contT)) := by
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj
  obtain ⟨hkey, hout⟩ := Tile.Construction.Travel.RouteOK.leg_keys_table
      Tile.Construction.Travel.TrvCodebook.codebook S V hS q hq
  have h0 := Tile.Construction.Travel.RouteOK.leg_run S V hS q hq.le
  have h1 := Tile.Construction.Travel.RouteOK.leg_run S V hS (q + 1) hq
  rw [h0, h1] at hout
  rw [Tile.Construction.Travel.RouteOK.tableKey, h0] at hkey
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V q) (stageWord c mk N k j q)
  rw [eo, ef, stageWord_eq c mk N k j q hj, stageWord_eq c mk N k j (q + 1) hj]
  exact ⟨hout, hkey⟩

/-- **W4, exit to the next stage.** On pass `q = V_j` of a non-final stage `j` the engine (mode
`T`) writes the first word of stage `j + 1` and ends with `exitKey pk true`
(`nextD`/`delayD`/`tdmD`), `pk` the program key of the slot. -/
theorem travel_exit (c : Content) (mk : Marks) (N k j : ℕ) (hj : j + 1 < (chainVals N k).length)
    (pk : PK) (hpk : prog (slot k j + 1) = some pk) (htdn : pk.isTdn = false) :
    Engine.output (.travel (modeAt (stageVal N k j) (stageVal N k j)))
        (stageWord c mk N k j (stageVal N k j)) = stageWord c mk N k (j + 1) 0 ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) (stageVal N k j)))
          (stageWord c mk N k j (stageVal N k j))) = some (.live (exitKey pk true)) := by
  have hj' : j < (chainVals N k).length := by omega
  have hs := slot_lt N k j hj'
  have hs1 : slot k j + 1 < 15 := by
    have := slot_lt N k (j + 1) hj; unfold slot at this ⊢; omega
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj'
  have hpre : S.pre.length = slot k j := preCB_length N k j hs
  have hpost : S.post = ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1)) :: postCB N k (j + 1) :=
    postCB_succ N k j hs1
  obtain ⟨hkey, hout⟩ := Tile.Construction.Travel.RouteOK.leg_exit_move_table
      Tile.Construction.Travel.TrvCodebook.codebook S V hS
    pk _ _ hpost (by rw [hpre]; exact hpk) htdn
  have h0 := Tile.Construction.Travel.RouteOK.leg_run S V hS V le_rfl
  rw [h0] at hout
  rw [Tile.Construction.Travel.RouteOK.tableKey, h0] at hkey
  have hnz : anyW (ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1))) = true := by
    have hs' : slot k (j + 1) < 15 := slot_lt N k (j + 1) hj
    have hlt : stageVal N k (j + 1) < 2 ^ (pbOf N k (j + 1)).length :=
      (stageOK_canonical c mk N k (j + 1) hj).fits
    rw [Tile.Construction.Travel.RouteOK.anyW_ctrOf _ _ hlt]
    simpa using (stageVal_pos N k (j + 1) hj).ne'
  rw [hnz] at hkey
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V V) (stageWord c mk N k j V)
  rw [eo, ef, stageWord_eq c mk N k j V hj', stageWord_eq c mk N k (j + 1) 0 hj, Nat.sub_zero]
  refine ⟨?_, hkey⟩
  rw [hout]
  show true :: symBits (trvWord c.dig.1 c.dig.2 (preCB N k j ++ [ctrOf (pbOf N k j) 0]) _ _ _) = _
  rw [← preCB_succ N k j hs]
  rfl

/-- **W4, the last exit.** On pass `q = V_j` of the last stage the engine (mode `T`) erases the
star and writes `render (spentContent k c) {mk with sstar := none}` (every working digit of the
chain's slots spent), ending with the TDN key `exitKey pk false`. -/
theorem travel_last (c : Content) (mk : Marks) (N k j : ℕ) (hcb : c.cb = seedCB N)
    (hj : j + 1 = (chainVals N k).length)
    (pk : PK) (hpk : prog (slot k j + 1) = some pk) (htdn : pk.isTdn = true) :
    Engine.output (.travel (modeAt (stageVal N k j) (stageVal N k j)))
        (stageWord c mk N k j (stageVal N k j)) =
        true :: bits (render (Tile.Construction.Chain.Word.spentContent k c)
            { mk with sstar := none }) ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) (stageVal N k j)))
          (stageWord c mk N k j (stageVal N k j))) = some (.live (exitKey pk false)) := by
  have hj' : j < (chainVals N k).length := by omega
  have hs := slot_lt N k j hj'
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj'
  have hpre : S.pre.length = slot k j := preCB_length N k j hs
  have hrun := Tile.Construction.Travel.RouteOK.term_pass_tdn S.x S.y S.pre (ctrOf S.pb 0) S.post
      S.tl pk
    hS.pre_lt (Tile.Construction.Travel.RouteOK.anyW_ctrOf_zero _) (by rw [hpre]; exact hpk) htdn
        hS.tail
  have hmT : modeAt V V = .T := by simp [modeAt]
  obtain ⟨hout, hkey⟩ := Tile.Construction.Travel.RouteOK.table_pass
      Tile.Construction.Travel.TrvCodebook.codebook .T
    (S.word 0) (exitKey pk false) (by rw [Tile.Construction.Travel.RouteOK.Stage.word, hrun])
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V V) (stageWord c mk N k j V)
  rw [eo, ef, stageWord_eq c mk N k j V hj', Nat.sub_self, hmT]
  refine ⟨?_, hkey⟩
  have hcb' : (Tile.Construction.Chain.Word.spentContent k c).cb = S.pre ++ ctrOf S.pb 0 ::
      S.post := by
    simp only [Tile.Construction.Chain.Word.spentContent, hcb]
    exact (stageCB_last N k j hj).symm
  rw [hout, Tile.Construction.Travel.RouteOK.Stage.word, hrun]
  show true :: symBits (trvWord0 S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl) = _
  rw [← symBits_toT, render_toT_none _ _ S.pre (ctrOf S.pb 0) S.post hcb' rfl]
  have ht : trvTail (Tile.Construction.Chain.Word.spentContent k c) { mk with sstar := none } =
      trvTail c mk :=
    trvTail_eq c mk _ _
  rw [ht]
  rfl

end Tile.Construction.Travel.Word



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

@[simp] theorem toBool_ofBool (b : Bool) : (Parity.ofBool b).toBool = b := by
  cases b <;> rfl

@[simp] theorem flip_flip (p : Parity) : p.flip.flip = p := by
  cases p <;> rfl

/-- **UNIFORM relaunch.**  The final DELAY deposit relaunches TRAVEL at the
entry parity. -/
theorem delayNew_launch (run : DelayRun) {phase : ℕ} {b f : Bool}
    (hk : run.key = .deposit phase b f true) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits) :
    uniformLaunch run.parity phase = run.entryParity := by
  have hG : run.generation = lastGeneration run.original.bits := by
    rcases Nat.lt_or_eq_of_le hg with hlt | heq
    · exfalso
      obtain ⟨ph, hph⟩ := (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).1 _ hlt
      rw [← run_key_eq, hk] at hph
      rcases hph with h | ⟨_, _, h⟩ <;> cases h
    · exact heq
  have hk' := key_last run hw hG
  rw [hk] at hk'
  injection hk' with hph
  have hmod : lastGeneration run.original.bits % 32 % 2 =
      lastGeneration run.original.bits % 2 := Nat.mod_mod_of_dvd _ (by decide)
  unfold uniformLaunch DelayRun.parity
  rw [hph, hmod, hG]
  rcases Nat.mod_two_eq_zero_or_one (lastGeneration run.original.bits) with h | h <;>
    simp [h]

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

theorem mem_cleanAfter (previous : Pt) (xs : List Tile.Construction.Model.Scale.Pt) {q : Pt}
    (hq : q ∈ Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanAfter previous xs) : q ∈
        xs := by
  induction xs generalizing previous with
  | nil => simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanAfter] at hq
  | cons a rest ih =>
    simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanAfter] at hq
    split_ifs at hq
    · exact List.mem_cons_of_mem _ (ih _ hq)
    · rcases List.mem_cons.mp hq with heq | hr
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons_of_mem _ (ih _ hr)

theorem mem_cleanCorners (xs : List Tile.Construction.Model.Scale.Pt) {q : Pt}
    (hq : q ∈ Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanCorners xs) : q ∈ xs := by
  cases xs with
  | nil => simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanCorners] at hq
  | cons a rest =>
    rcases List.mem_cons.mp hq with heq | hr
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons_of_mem _ (mem_cleanAfter a rest hr)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

/-- The excursion corners at the last column, for an actual deposit offset. -/
theorem excursion_box (v : ℤ) (bit first final : Bool) (hv : 1 ≤ v ∧ v ≤ 17)
    (hf : first = true → v = 17) :
    ∀ q ∈ excursionCorners 31 0 v bit first final, InBox 31 51 (-15) 21 (-3) 4 q := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, InBox] at hf ⊢ <;> omega

/-- The repaired deposit corners
(`Tile.Construction.Passes.Delay.DepositRepairGeometry.corners`). -/
theorem repaired_box (v : ℤ) (bit first final : Bool) (hv : 1 ≤ v ∧ v ≤ 17)
    (hf : first = true → v = 17) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final,
        InBox 31 52 (-12) 24 (-3) 5 q := by
  have hold : ∀ r ∈ (excursionCorners 31 0 v bit first final).map
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,
      InBox 31 52 (-12) 24 (-3) 5 r := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    have := excursion_box v bit first final hv hf r0 hr0
    simp only [InBox, Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] at this ⊢
    omega
  have hhead : ∀ r ∈ ([(31, 2, 0), (32, 2, 0)] : List Tile.Construction.Model.Scale.Pt),
      InBox 31 52 (-12) 24 (-3) 5 r := by
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true, InBox]; omega
  have hdet : ∀ r ∈ (if final then [((51 : ℤ), v + 4, (3 : ℤ)), (51, v + 4 + 1, 3),
      (51, v + 4 + 1, 1),
      (51, v + 4, 1)] else [((46 : ℤ), v + 4 + 1, (3 : ℤ)), (46, v + 4 + 1, 1), (46, v + 4, 1)] :
                              List Tile.Construction.Model.Scale.Pt),
      InBox 31 52 (-12) 24 (-3) 5 r := by
    cases final <;> simp only [List.cons_append, List.nil_append, List.forall_mem_cons,
                        List.not_mem_nil, false_implies, implies_true, and_true, InBox, ite_true,
                        ite_false, Bool.false_eq_true] <;> omega
  have htl : ∀ r ∈ (if final then [] else [((31 : ℤ), (5 : ℤ), (1 : ℤ)), (31, 2, 1), (31, 2, 5),
      (32, 2, 5), (32, 8, 5)] : List Tile.Construction.Model.Scale.Pt),
          InBox 31 52 (-12) 24 (-3) 5 r := by
    cases final <;> simp only [List.cons_append, List.nil_append, List.forall_mem_cons,
        List.not_mem_nil, false_implies, implies_true, and_true, InBox, ite_true, ite_false,
        Bool.false_eq_true,
      List.forall_mem_nil] <;> omega
  intro q hq
  simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
    List.mem_append] at hq
  rcases hq with ((h0 | (ht | hd) | hdr) | htl')
  · exact hhead q h0
  · exact hold q (List.mem_of_mem_take ht)
  · exact hdet q hd
  · exact hold q (List.mem_of_mem_drop hdr)
  · exact htl q htl'

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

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

theorem out_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .out) :
    idx = 0 ∧ (legAt n bay idx).hi = 0 ∧ (legAt n bay idx).dz = 0 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem lift_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .lift) :
    idx = 1 ∧ (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = 7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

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

theorem tdn_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    idx + 1 = len bay ∧ (legAt n bay idx).hi = 11 - (tdnOff bay : ℤ) ∧ (legAt n bay idx).dz =
        -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [tdnOff, len, segs]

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

theorem seg_one (bay : Fin 3) : segAt bay 1 = .lift := by fin_cases bay <;> rfl

theorem seg_two (bay : Fin 3) : segAt bay 2 = .trv 0 := by fin_cases bay <;> rfl

/-- After DELAY `j` comes TRAVEL stage `j`. -/
theorem next_dly (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ} (hs : segAt bay idx = .dly j) :
    idx + 1 < len bay ∧ segAt bay (idx + 1) = .trv j := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.dly.injEq] at hs;
       subst hs; exact ⟨by simp [len, segs], rfl⟩)

/-- After TDM `j` comes DELAY `j`. -/
theorem next_tdm (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ} (hs : segAt bay idx = .tdm j) :
    idx + 1 < len bay ∧ segAt bay (idx + 1) = .dly j := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.tdm.injEq] at hs;
       subst hs; exact ⟨by simp [len, segs], rfl⟩)

/-- After TRAVEL stage `j`: the program key of slot `slot k j + 1` names the next leg (a
non-final stage) or the stage is the chain's last and TDN follows. -/
theorem next_trv (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    idx + 1 < len bay ∧
      ((j + 1 < (chainVals n (chainK bay)).length ∧
          ((prog (slot (chainK bay) j + 1) = some .n ∧ segAt bay (idx + 1) = .trv (j + 1)) ∨
           (prog (slot (chainK bay) j + 1) = some .dly ∧ segAt bay (idx + 1) = .dly (j + 1)) ∨
           (prog (slot (chainK bay) j + 1) = some .tdm ∧ segAt bay (idx + 1) = .tdm (j + 1)))) ∨
       (j + 1 = (chainVals n (chainK bay)).length ∧ segAt bay (idx + 1) = .tdn ∧
          ∃ pk, prog (slot (chainK bay) j + 1) = some pk ∧ pk.isTdn = true ∧
            ∃ hoff : tdnOff bay < 12,
              Tile.Construction.Travel.TrvKey.receiver (Tile.Construction.Travel.RouteOK.exitKey pk
                  false) =
                .tdn ⟨tdnOff bay, hoff⟩)) := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs;
       subst hs
       refine ⟨by simp [len, segs], ?_⟩
       first
         | (left; refine ⟨by simp [chainVals, Tile.Construction.Model.Scale.counters,
              Tile.Construction.Passes.Fan.StructuralWord.chainId], ?_⟩
            first
              | (left; exact ⟨rfl, rfl⟩)
              | (right; left; exact ⟨rfl, rfl⟩)
              | (right; right; exact ⟨rfl, rfl⟩))
         | (right; exact ⟨by simp [chainVals, Tile.Construction.Model.Scale.counters,
              Tile.Construction.Passes.Fan.StructuralWord.chainId], rfl, _, rfl, rfl, by
                  decide, rfl⟩))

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

theorem phiBase_succ (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    phiBase n bay (idx + 1) = phiBase n bay idx + segFlips n bay (segAt bay idx) := by
  unfold phiBase segAt
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp [List.getElem?_eq_getElem h]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem framed_cK (ρ : Root) (bay : Fin 3) : Framed (cK ρ bay) := ρ.framed

theorem cK_cb (ρ : Root) (bay : Fin 3) : (cK ρ bay).cb = ρ.content.cb := rfl

theorem digVal_cK (ρ : Root) (bay : Fin 3) : digVal (cK ρ bay).dig = chainId bay :=
  Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits bay

theorem chainId_cases (bay : Fin 3) : chainId bay = 0 ∨ chainId bay = 1 ∨ chainId bay = 3 := by
  fin_cases bay <;> simp [chainId]

theorem copy_bitRun (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) :
    ∀ (st : (Engine.copy j).State) (w : List Bool),
      (Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.copy j).delta st w).1 = w
  | _, [] => rfl
  | st, b :: w => by
    simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun]
    rw [copy_bitRun j _ w]
    rfl

theorem copy_output (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (w : List Bool) :
    Engine.output (.copy j) w = w :=
  copy_bitRun j _ w

theorem tdn_bitRun (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    ∀ (st : (Engine.tdn j).State) (w : List Bool),
      (Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.tdn j).delta st w).1 = w
  | _, [] => rfl
  | st, b :: w => by
    simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun]
    rw [tdn_bitRun j _ w]
    rfl

theorem tdn_output (j : Tile.Construction.Passes.Tdn.Core.Pass) (w : List Bool) :
    Engine.output (.tdn j) w = w :=
  tdn_bitRun j _ w

/-- The next pass of a leg with step `d`. -/
theorem advance (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Tile.Construction.Chain.RetentionHome.Leg}
    {d : ℤ} (hd : ℓ.dz = d)
    (i : ℕ) :
    (legFrame n b s ℓ (i : ℤ)).shift (Tile.Checker.TreeStock.pos 0 17 d) =
      legFrame n b s ℓ ((i + 1 : ℕ) : ℤ) := by
  have h := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n b s ℓ i 1
  rw [hd, mul_one, mul_one] at h
  rw [h]; push_cast; rfl

/-- The last pass of a non-DELAY leg hands to pass `0` of the next leg. -/
theorem seam' (n : ℕ) (ρ : Root) (bay : Fin 3) (s : ℕ) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) {i : ℕ} (hi : (legAt n bay idx).hi = (i : ℤ)) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s (idx + 1) 0 := by
  have := Tile.Construction.Passes.Out.OutgoingLegs.seam n bay h hd
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
  rw [hi, hdz] at this
  unfold fr; rw [this]; rfl

theorem fr_succ (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s idx (i + 1) :=
  advance n _ s hdz i

/-- A generation-`0` DELAY run sits at its entry frame. -/
theorem run_frame_zero (run : DelayRun) (h : run.generation = 0) : run.frame = run.entryFrame := by
  unfold DelayRun.frame
  rw [h]
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ rfl
  show run.entryFrame.place _ = run.entryFrame.origin
  rw [show Tile.Checker.TreeStock.pos 0 (17 * ((0 : ℕ) : ℤ)) 0 = 0 by
    funext k; fin_cases k <;> simp [Tile.Checker.TreeStock.pos]]
  exact Tile.Construction.Passes.Out.OutgoingFrames.place_zero _

theorem bit_flip {r x : Bool} {m : ℕ} (h : r = xor x (oddB m)) : (!r) = xor x (oddB (m + 1)) := by
  rw [Tile.Construction.Passes.Out.OutgoingParity.oddB_succ, h]; cases x <;> cases oddB m <;> rfl

theorem toBool_flip' (p : Tile.Construction.Passes.Delay.Control.Parity) : p.flip.toBool =
    !p.toBool := by
  cases p <;> rfl

theorem word_write_bits (w : WordVersion) (b : List Bool) : (w.write b).bits = b := rfl

theorem render_len (c : Content) (mk mk' : Marks) :
    (true :: bits (render c mk)).length = (true :: bits (render c mk')).length := by
  simp only [List.length_cons, Tile.Construction.Dispatch.Cube.len_render c mk mk']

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

theorem phi_one (n : ℕ) (bay : Fin 3) (i : ℕ) : phi n bay 1 i = 1 + i := by
  simp only [phi, Tile.Construction.Passes.Out.OutgoingLegs.seg_one, passFlips]
  congr 1
  fin_cases bay <;> rfl

theorem phi_two (n : ℕ) (bay : Fin 3) (i : ℕ) : phi n bay 2 i = 4 + i := by
  simp only [phi, Tile.Construction.Passes.Out.OutgoingLegs.seg_two, passFlips]
  congr 1
  fin_cases bay <;> rfl

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

theorem not_dly_out {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .out) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_lift {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .lift) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_trv {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .trv j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_tdm {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .tdm j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

/-- **OUT → LIFT₁** (`bterm`), with W2. -/
theorem handoff_out {piece : SourcePiece} (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .out) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    At n ρ bay s 1 0 ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨rfl, hfr, hkind, hbits⟩ := hcl
  obtain ⟨rfl, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg
  cases piece
  case bterm word side odd exit =>
    simp only [SourcePiece.context, RunKind.out.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hout := Tile.Construction.Passes.Out.Word.bterm_output (side := ρ.side)
        (odd := !ρ.fanParity) word (cK ρ bay)
      (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1)) (ρ.chosen.val + 1) hbits
      (framed_cK ρ bay) (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ ρ.chosen.isLt)
      (Tile.Construction.Transport.BayWord.stage_fan_bdag _ _ _ ρ.chosen.isLt) (Nat.succ_pos _)
          ρ.chosen.isLt exit
    refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, hsend, ?_, ?_,
        ?_⟩
    · rw [word_write_bits, hout, ← hlen, hbits]; exact render_len _ _ _
    · rw [phi_one]
      simp only [runBit, Tile.Construction.Passes.Out.OutgoingParity.toBool_ofBool]
      cases ρ.fanParity <;> rfl
    · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_one]
      refine ⟨?_, Or.inl ⟨rfl, ⟨_, rfl⟩, ?_⟩⟩
      · rw [hfr]
        exact seam' n ρ bay s (by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                    bay; omega)
          (not_dly_out hseg) hhi hdz
      · rw [word_write_bits, hout]; rfl
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem dig3 (ρ : Root) (bay : Fin 3) :
    digVal (cK ρ bay).dig = 0 ∨ digVal (cK ρ bay).dig = 1 ∨ digVal (cK ρ bay).dig = 3 := by
  rw [digVal_cK]; exact chainId_cases bay

theorem stageVal_pos' (n : ℕ) (bay : Fin 3) {j : ℕ} (hj : j < (chainVals n (chainId bay)).length) :
    modeAt (stageVal n (chainId bay) j) 0 = .D := by
  simp [modeAt, Tile.Construction.Travel.Word.stageVal_pos n _ j hj]

theorem phi_trv {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .trv j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_succ_trv {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hidx : idx < len bay)
    (hseg : segAt bay idx = .trv j) :
    phi n bay (idx + 1) 0 = phi n bay idx (stageVal n (chainId bay) j) + 1 := by
  rw [phi_trv hseg]
  simp only [phi, phiBase_succ n bay hidx, hseg, segFlips]
  cases segAt bay (idx + 1) <;> simp [passFlips] <;> omega

/-- The DELAY run started at generation `0` by a handoff. -/
theorem dly_entry_clause {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx j : ℕ} (run : DelayRun)
    (hg : run.generation = 0) (hm : run.mode = .D) (hF : run.entryFrame = fr n ρ bay s idx 0)
    (hw : run.original.bits = wTrv n ρ bay j 0) :
    Clause n ρ bay s idx 0 ⟨run.word, .delay run⟩ run.entryFrame (.dly j) :=
  ⟨run, rfl, (run_frame_zero run hg).symm, hF, hg, hm, hw, by rw [hg]; exact Nat.zero_le _⟩

theorem phi_dly {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .dly j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx := by
  simp [phi, hseg, passFlips]

theorem phi_tdm {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .tdm j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_tdn {n : ℕ} {bay : Fin 3} {idx : ℕ} (hseg : segAt bay idx = .tdn) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

end Handoff

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Arm.Passes
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Arm.Passes

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver OutExit OutColumn EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

open Tile.Construction.Passes.Out.OutgoingEnvelope

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

theorem adv_out {piece : SourcePiece} (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .out) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  have hi : i = 0 := by
    have hcl := hA.2.2.2.2; rw [hseg] at hcl; exact hcl.1
  obtain ⟨h0, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hA.1 hseg
  exact ⟨1, 0, Or.inr ⟨by omega, rfl⟩, handoff_out hA hseg h⟩

theorem adv_lift (W3o : Lift1Output) (W3k : Lift1Key)
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .lift) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hcases⟩ := hcl
  obtain ⟨rfl, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg
  rw [phi_one] at hbit
  rcases hcases with ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩
  · cases piece
    case lift1 word p' key live =>
      simp only [SourcePiece.context, RunKind.lift1.injEq] at hkind hsend hlen hbits hbit
      subst hkind
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ho := W3o (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
      have hk := W3k (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
      rw [digVal_cK] at ho hk
      rw [cK_cb, hcb, firstModeD, if_pos rfl] at hk
      have hbits' : word.bits = true :: bits (render (cK ρ bay) (mk0 ρ bay)) := hbits
      rw [hbits', hk] at live
      have hkey : key = .D := (Option.some.inj live).symm
      subst hkey
      refine ⟨1, 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output .lift1 word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      · rw [phi_one]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [hseg]
        refine ⟨?_, Or.inr (Or.inl ⟨rfl, ⟨_, rfl⟩, ?_⟩)⟩
        · rw [hfr]; exact fr_succ n ρ bay s 1 0 hdz
        · show Engine.output .lift1 word.bits = _
          rw [hbits', ho]; rfl
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)
  · cases piece
    case copy word p' pass mode =>
      simp only [SourcePiece.context, RunKind.copy.injEq] at hkind hsend hlen hbits hbit
      obtain ⟨rfl, rfl, rfl⟩ := hkind
      simp only [SourcePiece.handoff, Fin.isValue, Fin.val_zero, if_true, Option.some.injEq,
        HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨1, 2, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.copy 0) word.bits).length = _
        rw [copy_output, hlen]
      · rw [phi_one]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [hseg]
        refine ⟨?_, Or.inr (Or.inr ⟨rfl, ⟨_, rfl⟩, ?_⟩)⟩
        · rw [hfr]; exact fr_succ n ρ bay s 1 1 hdz
        · show Engine.output (.copy 0) word.bits = _
          rw [copy_output]; exact hbits
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)
  · cases piece
    case copy word p' pass mode =>
      simp only [SourcePiece.context, RunKind.copy.injEq] at hkind hsend hlen hbits hbit
      obtain ⟨rfl, rfl, rfl⟩ := hkind
      simp only [SourcePiece.handoff, Fin.isValue, Fin.val_one, one_ne_zero, if_false,
        Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hj : 0 < (chainVals n (chainId bay)).length := by
        rcases Tile.Construction.Travel.Word.chain_shape n (chainId bay) with h | h | h <;> omega
      refine ⟨2, 0, Or.inr ⟨rfl, rfl⟩, by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                              bay; omega, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.copy 1) word.bits).length = _
        rw [copy_output, hlen]
      · rw [phi_two]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_two]
        refine ⟨?_, Nat.zero_le _, ⟨p'.flip, ?_⟩, ?_⟩
        · rw [hfr]
          exact seam' n ρ bay s (by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                      bay; omega)
            (not_dly_lift hseg) hhi hdz
        · rw [stageVal_pos' n bay hj]; rfl
        · show Engine.output (.copy 1) word.bits = _
          rw [copy_output, hbits]
          unfold wTrv
          rw [Tile.Construction.Travel.Word.stageWord_first _ _ _ _ (by rw [cK_cb, hcb])]
          rfl
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)

theorem adv_trv (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .trv j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hiV, ⟨p, hkind⟩, hbits⟩ := hcl
  obtain ⟨hj, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg
  have hcb' : (cK ρ bay).cb = Tile.Construction.Seed.MacroSeedWord.seedCB n := by rw [cK_cb, hcb]
  cases piece
  case travelRoute word p' mode key live =>
    simp only [SourcePiece.context, RunKind.travel.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [SourcePiece.handoff, Option.some.injEq] at h
    have hbits' : word.bits = stageWord (cK ρ bay) (mk0 ρ bay) n (chainId bay) j i := hbits
    have hout : (SourcePiece.travelRoute word p' (modeAt (stageVal n (chainId bay) j) i) key
        live).output =
        Engine.output (.travel (modeAt (stageVal n (chainId bay) j) i)) word.bits := rfl
    rw [hout] at h
    rcases Nat.lt_or_ge i (stageVal n (chainId bay) j) with hq | hq
    · -- a decrement pass
      obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_step (cK ρ bay) (mk0 ρ bay) n
          (chainId bay) j i hj hq
      rw [← hbits'] at ho hk
      rw [hk] at live
      simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] at live
      subst live
      rw [phi_trv hseg] at hbit
      have hlen' : (Engine.output (.travel (modeAt (stageVal n (chainId bay) j) i))
          word.bits).length =
          Tile.Construction.Model.Scale.wordLengthR5 n := by
              rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      split_ifs at h with hne
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_pos (by omega)]
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_neg (by omega)]
    · -- the exit pass
      obtain rfl : i = stageVal n (chainId bay) j := le_antisymm hiV hq
      have hlen' : (Engine.output (.travel (modeAt (stageVal n (chainId bay) j)
          (stageVal n (chainId bay) j))) word.bits).length =
              Tile.Construction.Model.Scale.wordLengthR5 n := by
        rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      have hflip : ∀ x : Bool, x = p'.flip.toBool →
          x = xor (!ρ.fanParity) (oddB (phi n bay (idx + 1) 0)) := by
        intro x hx; rw [hx, toBool_flip', phi_succ_trv hidx hseg]; exact bit_flip hbit
      obtain ⟨hidx1, hnext⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv n bay hidx hseg
      have hfr' : frame.shift (Tile.Checker.TreeStock.pos 0 17 0) = fr n ρ bay s (idx + 1) 0 := by
        rw [hfr]; exact seam' n ρ bay s hidx1 (not_dly_trv hseg) hhi hdz
      rcases hnext with ⟨hj1, hpk⟩ | ⟨hjl, hsegn, pk, hpk, htdn, hoff, hrec⟩
      · rcases hpk with ⟨hpk, hsegn⟩ | ⟨hpk, hsegn⟩ | ⟨hpk, hsegn⟩
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
          rw [hsegn]
          refine ⟨hfr', Nat.zero_le _, ⟨p'.flip, ?_⟩, ho⟩
          rw [stageVal_pos' n bay hj1]
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, hflip _ rfl, ?_⟩
          · show (Tile.Construction.Passes.Delay.Word.stageRow _ 0).length = _
            rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact hlen'
          · rw [hsegn]
            exact dly_entry_clause _ rfl rfl hfr' ho
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
          rw [hsegn]
          exact ⟨hfr', by norm_num, p'.flip.toBool, rfl, ho⟩
      · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_last (cK ρ bay) (mk0 ρ bay) n
          (chainId bay) j
          hcb' hjl pk hpk htdn
        rw [← hbits'] at ho hk
        rw [hk] at live
        simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
            at live
        subst live
        unfold travelReceiver at h
        rw [hrec] at h
        simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
        rw [hsegn]
        exact ⟨hfr', hoff, p'.flip.toBool, rfl, ho⟩
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem adv_dly {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .dly j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨run, hctx, hfr, hF, hg, hm, hw, hG⟩ := hcl
  have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
    rw [hw]; exact stoppable_of_render _ _
  have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
    have h1 := hlen; rw [hctx] at h1
    change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length =
        _ at h1
    rwa [Tile.Construction.Passes.Delay.Word.stageRow_length] at h1
  rw [hctx] at hsend hbit
  rw [phi_dly hseg] at hbit
  simp only [runBit] at hbit
  cases piece
  case delayIdle run' phase key =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_idle run' hstop hG key
    refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
    · show (Tile.Construction.Passes.Delay.Word.stageRow _ _).length = _
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact holen
    · rw [phi_dly hseg]; exact hbit
    · rw [hseg]
      exact ⟨run'.next, rfl, rfl, hF, by simp [DelayRun.next, hg], hm, hw, by
        simp only [DelayRun.next]; omega⟩
  case delayTail run' dep cont =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run' hstop hG cont
    refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
    · show (Tile.Construction.Passes.Delay.Word.stageRow _ _).length = _
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact holen
    · rw [phi_dly hseg]; exact hbit
    · rw [hseg]
      exact ⟨run'.next, rfl, rfl, hF, by simp [DelayRun.next, hg], hm, hw, by
        simp only [DelayRun.next]; omega⟩
  case delayNew run' dep =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff] at h
    split at h
    next phase b f hk =>
      simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := Tile.Construction.Passes.Out.OutgoingParity.delayNew_launch run' hk hstop hG
      obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_dly bay hidx hseg
      obtain ⟨-, hturnj, hplace⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_turn n bay hidx
          hseg
      obtain ⟨hj, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx1 hsegn
      have hF0 : run'.entryFrame = legFrame n (Tile.Construction.Encoding.GridLayout.slice.embed
          ρ.word.sender) s
          (legAt n bay idx) 0 := by rw [hF]; unfold fr; simp
      have hturn : run'.turnedFrame = fr n ρ bay s (idx + 1) 0 := by
        rw [Tile.Construction.Passes.Out.OutgoingFrames.delay_turn n run' hF0 (by rw [holen]; rfl)
            hturnj hplace]
        unfold fr; simp
      refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, ?_, ?_⟩
      · show run'.original.bits.length = _; exact holen
      · show (Tile.Construction.Passes.Delay.Control.uniformLaunch run'.parity phase).toBool = _
        rw [hl, hbit]
        simp only [phi, phiBase_succ n bay hidx, hseg, segFlips, hsegn, passFlips, Nat.add_zero]
      · rw [hsegn]
        refine ⟨hturn, Nat.zero_le _, ⟨Tile.Construction.Passes.Delay.Control.uniformLaunch
            run'.parity phase, ?_⟩, hw⟩
        rw [hm, stageVal_pos' n bay hj]; rfl
    next => simp at h
  all_goals first
    | (simp [SourcePiece.context] at hctx; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem adv_tdm {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdm j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hi3, p, hkind, hbits⟩ := hcl
  obtain ⟨hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hidx hseg
  rw [phi_tdm hseg] at hbit
  cases piece
  case tdmRoute word pass mode p' =>
    simp only [SourcePiece.context, RunKind.tdm.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl, rfl⟩ := hkind
    simp only [runBit] at hbit
    simp only [SourcePiece.handoff] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.tdm _) word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output, hlen]
      · rw [phi_tdm hseg]; exact bit_flip hbit
      · rw [hseg]
        refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by simp at hlt; omega, !p', rfl, ?_⟩
        show Engine.output (.tdm _) word.bits = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output]; exact hbits
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hi2 : i = 2 := by simp at hlt; omega
      subst hi2
      obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_tdm bay hidx hseg
      have hfr' : frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7)) =
          fr n ρ bay s (idx + 1) 0 := by
        rw [hfr]; exact seam' n ρ bay s hidx1 (not_dly_tdm hseg) (by rw [hhi]; rfl) hdz
      refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, ?_, ?_⟩
      · show (Tile.Construction.Passes.Delay.Word.stageRow _ 0).length = _
        rw [Tile.Construction.Passes.Delay.Word.stageRow_length]
        show (Engine.output (.tdm _) word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output, hlen]
      · show (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p')).toBool = _
        simp only [phi, phiBase_succ n bay hidx, hseg, segFlips, hsegn, passFlips, Nat.add_zero]
        have hb := bit_flip hbit
        rw [show phiBase n bay idx + 3 = phiBase n bay idx + 2 + 1 by omega, ← hb]
        cases p' <;> rfl
      · rw [hsegn]
        refine dly_entry_clause _ rfl rfl hfr' ?_
        show Engine.output (.tdm _) word.bits = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output]; exact hbits
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem adv_tdn {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdn) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hoff, p, hkind, hbits⟩ := hcl
  obtain ⟨-, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hidx hseg
  rw [phi_tdn hseg] at hbit
  cases piece
  case tdnRoute word pass p' =>
    simp only [SourcePiece.context, RunKind.tdn.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [runBit] at hbit
    simp only [SourcePiece.handoff] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.tdn _) word.bits).length = _
        rw [tdn_output, hlen]
      · rw [phi_tdn hseg]; exact bit_flip hbit
      · rw [hseg]
        refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz,
          by first | omega | (simp at hlt; omega), !p', rfl, ?_⟩
        show Engine.output (.tdn _) word.bits = _
        rw [tdn_output]; exact hbits
    · simp at h
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

/-- **Every outgoing handoff advances the index and keeps `At`.** -/
theorem adv_at {n : ℕ} {ρ : Root} {bay : Fin 3}
    {s idx i : ℕ} {frame frame' : NativeFrame} {ctx' : RunContext}
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  cases hseg : segAt bay idx with
  | out => exact adv_out hA hseg h
  | lift => exact adv_lift lift1Output lift1Key hcb hA hseg h
  | trv j => exact adv_trv hcb hA hseg h
  | dly j => exact adv_dly hA hseg h
  | tdm j => exact adv_tdm hA hseg h
  | tdn => exact adv_tdn hA hseg h

end Handoff

section Pass

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {f : NativeFrame}

/-- Under `At`, a DELAY context is its run's context. -/
theorem at_delay {ctx : RunContext} (hA : At n ρ bay s idx i ctx f) (run : DelayRun)
    (hk : ctx.kind = .delay run) : ctx = ⟨run.word, .delay run⟩ := by
  obtain ⟨-, -, -, -, hcl⟩ := hA
  cases hseg : segAt bay idx with
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run', hctx, -⟩ := hcl
      subst hctx
      have : run' = run := by simpa using hk
      rw [this]
  | out => rw [hseg] at hcl; rw [hcl.2.2.1] at hk; cases hk
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
        rw [hp] at hk <;> cases hk
  | trv j => rw [hseg] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdn => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk

theorem delayEnd_context (run : DelayRun) :
    ∀ P ∈ delayEnd run, P.context = ⟨run.word, .delay run⟩ := by
  unfold delayEnd
  split
  · intro P hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  · intro P hP
    rcases List.mem_cons.mp hP with rfl | hP
    · rfl
    · split at hP
      · simp only [List.mem_singleton] at hP; subst hP; rfl
      · simp at hP
  · intro P hP; simp at hP

/-- Every piece of a pass has the pass's run context. -/
theorem pass_context (ctx : RunContext)
    (hw : ∀ run, ctx.kind = .delay run → ctx = ⟨run.word, .delay run⟩) :
    ∀ P ∈ passPieces ctx, P.context = ctx := by
  obtain ⟨w, k⟩ := ctx
  cases k with
  | out side odd =>
      intro P hP
      simp only [passPieces, outPieces] at hP
      split at hP
      · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at hP
        rcases hP with ⟨c, rfl⟩ | rfl | rfl <;> rfl
      · simp at hP
  | lift1 p =>
      intro P hP
      simp only [passPieces, liftPieces] at hP
      split at hP
      · simp only [List.mem_singleton] at hP; subst hP; rfl
      · simp at hP
  | copy p pass mode =>
      intro P hP; simp only [passPieces, List.mem_singleton] at hP; subst hP; rfl
  | travel p mode =>
      intro P hP
      simp only [passPieces, travelPieces, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hP
      rcases hP with ⟨c, rfl⟩ | hP
      · rfl
      · split at hP
        · simp only [List.mem_singleton] at hP; subst hP; rfl
        · simp at hP
  | delay run =>
      have h := hw run rfl
      simp only [RunContext.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro P hP
      simp only [passPieces, delayPieces, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hP
      rcases hP with ⟨c, rfl⟩ | hP
      · rfl
      · exact delayEnd_context run P hP
  | tdm pass mode p =>
      intro P hP
      simp only [passPieces, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hP
      rcases hP with ⟨c, rfl⟩ | rfl <;> rfl
  | tdn pass p =>
      intro P hP
      simp only [passPieces, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hP
      rcases hP with ⟨c, rfl⟩ | rfl <;> rfl

end Pass

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end Root

end Tile.Construction.Arm.Passes



end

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

/-- Without the first-pass cap, the OLD source's excursion corners
    start at y=-1 or higher, for every legal positive offset. -/
theorem old_nonfirst_y_lower (v : Int) (bit final : Bool)
    (hv : 1 ≤ v) :
    ∀ q ∈ excursionCorners 31 0 v bit false final, -1 ≤ q.2.1 := by
  cases bit <;> cases final <;>
    simp [excursionCorners] <;> omega

/-- The complete REPAIRED nonfirst corner list, including the inserted
    detour and the retained tail, has y>=2. -/
theorem nonfirst_corners_y_lower (v : Int) (bit final : Bool)
    (hv : 1 ≤ v) :
    ∀ q ∈ corners v bit false final, 2 ≤ q.2.1 := by
  have hold :
      ∀ q ∈ (excursionCorners 31 0 v bit false final).map
        Tile.Construction.Passes.Delay.DepositRepairGeometry.translate, 2 ≤ q.2.1 := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have hy := old_nonfirst_y_lower v bit final hv r hr
    simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.translate]
    omega
  have hhead :
      ∀ q ∈ ([(31,2,0),(32,2,0)] : List Tile.Construction.Passes.Fan.StructuralGuide.Pt), 2 ≤
          q.2.1 := by
    decide
  have hdet :
      ∀ q ∈
        (if final then
          [(51,v+4,3),(51,v+4+1,3),(51,v+4+1,1),(51,v+4,1)]
        else [(46,v+4+1,3),(46,v+4+1,1),(46,v+4,1)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), 2 ≤ q.2.1 := by
    cases final <;> simp <;> omega
  have htl :
      ∀ q ∈
        (if final then [] else
          [(31,5,1),(31,2,1),(31,2,5),(32,2,5),(32,8,5)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), 2 ≤ q.2.1 := by
    cases final <;> decide
  intro q hq
  simp only [corners,repairedExcursionCorners,List.mem_append] at hq
  rcases hq with (h0 | hm) | ht
  · exact hhead q h0
  · rcases hm with (hpre | hdetour) | hpost
    · exact hold q (List.mem_of_mem_take hpre)
    · exact hdet q hdetour
    · exact hold q (List.mem_of_mem_drop hpost)
  · exact htl q ht

/-- Sharp LOWER bound for the ACTUAL repaired prefix, at every source
    deposit with first=false; independent of parity, bit and final flag. -/
theorem repaired_points_nonfirst_y_lower
    (s : DState) (ph : Nat) (bit final : Bool)
    (hk : keyOf s = .deposit ph bit false final) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit false final,
      2 ≤ q.2.1 := by
  obtain ⟨hv0,hv1,_,_⟩ :=
    Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
      s ph bit false final hk
  intro q hq
  unfold Tile.Construction.Passes.Delay.DepositRepairGeometry.points at hq
  let v : Int := depositOffset ph
  have hc :
      ∀ r ∈ corners v bit false final, 2 ≤ r.2.1 :=
    nonfirst_corners_y_lower v bit final hv0
  have hp :
      ∀ r ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline
          (cleanCorners (corners v bit false final)),
        31 ≤ r.1 ∧ r.1 ≤ 52 ∧ 2 ≤ r.2.1 ∧ r.2.1 ≤ 24 := by
    apply Tile.Construction.Passes.Delay.StageGeometry.polyline_xy_bounds
    intro r hr
    have hc0 : r ∈ corners v bit false final :=
      Tile.Construction.Passes.Delay.Cube.mem_cleanCorners _ hr
    have hb := Tile.Construction.Passes.Delay.Cube.repaired_box v bit false final
      ⟨hv0,hv1⟩ (by intro hf; cases hf) r hc0
    exact ⟨hb.1,hb.2.1,hc r hc0,hb.2.2.2.1⟩
  exact (hp q hq).2.2.1

/-- The OLD source excursion (first=false,final=false) never rises
    beyond y=3 when its original offset v<=2. This is a constructor
    calculation; NOT an application of excursion_upper at U=5. -/
theorem old_early_y_upper (v : Int) (bit : Bool) (hv : v ≤ 2) :
    ∀ q ∈ excursionCorners 31 0 v bit false false,
      q.2.1 ≤ 3 := by
  cases bit <;> simp [excursionCorners] <;> omega

/-- New detour reaches y=v+5<=7, restored tail y<=8,
    and translated original corners y<=6. -/
theorem early_corners_y_upper (v : Int) (bit : Bool) (hv : v ≤ 2) :
    ∀ q ∈ corners v bit false false, q.2.1 ≤ 8 := by
  have hold :
      ∀ q ∈ (excursionCorners 31 0 v bit false false).map
        Tile.Construction.Passes.Delay.DepositRepairGeometry.translate, q.2.1 ≤ 8 := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have hy := old_early_y_upper v bit hv r hr
    simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.translate]
    omega
  have hhead :
      ∀ q ∈ ([(31,2,0),(32,2,0)] : List Tile.Construction.Passes.Fan.StructuralGuide.Pt), q.2.1 ≤
          8 := by
    decide
  have hdet :
      ∀ q ∈
        ([(46,v+4+1,3),(46,v+4+1,1),(46,v+4,1)] :
            List Tile.Construction.Passes.Fan.StructuralGuide.Pt),
          q.2.1 ≤ 8 := by
    simp
    omega
  have htl :
      ∀ q ∈
        ([(31,5,1),(31,2,1),(31,2,5),(32,2,5),(32,8,5)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), q.2.1 ≤ 8 := by
    decide
  intro q hq
  simp only [corners,repairedExcursionCorners,List.mem_append] at hq
  rcases hq with (h0 | hm) | ht
  · exact hhead q h0
  · rcases hm with (hpre | hdetour) | hpost
    · exact hold q (List.mem_of_mem_take hpre)
    · exact hdet q (by simpa using hdetour)
    · exact hold q (List.mem_of_mem_drop hpost)
  · exact htl q (by simpa using ht)

/-- Sharp UPPER bound for the ACTUAL repaired continuing deposit prefix.
    The source-valid key excludes the exceptional first-pass cap when v<=2. -/
theorem repaired_points_early_y_upper
    (s : DState) (ph : Nat) (bit first : Bool)
    (hk : keyOf s = .deposit ph bit first false)
    (hv : depositOffset ph ≤ 2) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first false,
      q.2.1 ≤ 8 := by
  obtain ⟨hv0,hv1,hfirst,_⟩ :=
    Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
      s ph bit first false hk
  have hf : first = false := by
    cases h : first with
    | false => rfl
    | true =>
        have he : depositOffset ph = 17 := hfirst h
        omega
  subst first
  intro q hq
  unfold Tile.Construction.Passes.Delay.DepositRepairGeometry.points at hq
  let v : Int := depositOffset ph
  have hc :
      ∀ r ∈ corners v bit false false, r.2.1 ≤ 8 :=
    early_corners_y_upper v bit hv
  have hp :
      ∀ r ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline
          (cleanCorners (corners v bit false false)),
        31 ≤ r.1 ∧ r.1 ≤ 52 ∧ -12 ≤ r.2.1 ∧ r.2.1 ≤ 8 := by
    apply Tile.Construction.Passes.Delay.StageGeometry.polyline_xy_bounds
    intro r hr
    have hc0 : r ∈ corners v bit false false :=
      Tile.Construction.Passes.Delay.Cube.mem_cleanCorners _ hr
    have hb := Tile.Construction.Passes.Delay.Cube.repaired_box v bit false false
      ⟨hv0,hv1⟩ (by intro hf; cases hf) r hc0
    exact ⟨hb.1,hb.2.1,hb.2.2.1,hc r hc0⟩
  exact (hp q hq).2.2.2

theorem delta_info (s : DState) (b : Bool) :
    statePhase (delta s b).2 = statePhase s ∧
    stateFirst (delta s b).2 = stateFirst s := by
  rcases s with ⟨v,hv⟩
  cases v <;> exact ⟨rfl,rfl⟩

theorem run_info (s : DState) :
    ∀ w : List Bool,
      statePhase (Tile.Construction.Passes.Delay.Word.run s w).2 = statePhase s ∧
      stateFirst (Tile.Construction.Passes.Delay.Word.run s w).2 = stateFirst s
  | [] => ⟨rfl,rfl⟩
  | b :: w => by
      have hi := run_info (delta s b).2 w
      have hd := delta_info s b
      exact ⟨hi.1.trans hd.1, hi.2.trans hd.2⟩

theorem start_phase (ph : Nat) (first : Bool) :
    statePhase (startOf ph first) = ph % 32 := by
  unfold startOf
  dsimp only
  split <;> rfl

theorem start_first_false (ph : Nat) :
    stateFirst (startOf ph false) = false := by
  unfold startOf
  dsimp only
  split <;> simp [stateFirst]

theorem passStart_phase (g : Nat) :
    statePhase (Tile.Construction.Passes.Delay.Word.passStart g) = g % 32 := by
  by_cases hg : g = 0
  · subst g
    exact start_phase 0 true
  · simp only [Tile.Construction.Passes.Delay.Word.passStart,hg,if_false]
    rw [start_phase,Nat.mod_mod]

theorem passStart_first_false (g : Nat) (hg : 0 < g) :
    stateFirst (Tile.Construction.Passes.Delay.Word.passStart g) = false := by
  have hn : g ≠ 0 := by omega
  simp only [Tile.Construction.Passes.Delay.Word.passStart,hn,if_false]
  exact start_first_false (g % 32)

theorem deposit_fields (s : DState)
    (ph : Nat) (bit first final : Bool)
    (hk : keyOf s = .deposit ph bit first final) :
    ph = statePhase s ∧ first = stateFirst s := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle q => simp [keyOf] at hk
  | output q f held seen =>
      simp only [keyOf] at hk
      split at hk
      · cases hk
      · cases hk
        exact ⟨rfl,rfl⟩

/-- Exact actual run phase, AND its later-generation first flag.
    This works even for malformed mathematical words; it does NOT
    claim a next run is scheduled or active. -/
theorem actual_run_deposit_info
    (run : DelayRun) (ph : Nat) (bit first final : Bool)
    (hk : run.key = .deposit ph bit first final) :
    ph = run.generation % 32 ∧
      (0 < run.generation → first = false) := by
  have hk' := hk
  rw [Tile.Construction.Passes.Delay.Generation.run_key_eq] at hk'
  change keyOf (Tile.Construction.Passes.Delay.Word.run
    (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)).2 =
      .deposit ph bit first final at hk'
  have hf := deposit_fields _ ph bit first final hk'
  have hi := run_info (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)
  refine ⟨hf.1.trans (hi.1.trans (passStart_phase run.generation)),?_⟩
  intro hpos
  exact hf.2.trans
    (hi.2.trans (passStart_first_false run.generation hpos))

/-- Two ORIGINAL consecutive deposit runs imply the earlier original
    deposit excursion offset is <=2. This is the source 32-phase theorem
    plus phase preservation, NOT a 32-phase calculation in this file. -/
theorem actual_consecutive_deposit_offset
    (run : DelayRun)
    (ph ph' : Nat) (bit first bit' first' final' : Bool)
    (hk : run.key = .deposit ph bit first false)
    (hk' : run.next.key = .deposit ph' bit' first' final') :
    depositOffset ph ≤ 2 := by
  obtain ⟨hph,hout⟩ :=
    Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_phase
      run.finalState ph bit first false hk
  obtain ⟨hph',hout'⟩ :=
    Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_phase
      run.next.finalState ph' bit' first' final' hk'
  have h0 := (actual_run_deposit_info run ph bit first false hk).1
  have h1 := (actual_run_deposit_info run.next ph' bit' first' final' hk').1
  have hstep : ph' = (ph + 1) % 32 := by
    calc
      ph' = run.next.generation % 32 := h1
      _ = (run.generation + 1) % 32 := rfl
      _ = (run.generation % 32 + 1) % 32 := by omega
      _ = (ph + 1) % 32 := by rw [h0]
  have hnextOut : outputPhase
      (⟨(ph + 1) % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) = true := by
    have he : (⟨(ph + 1) % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) =
      ⟨ph',hph'⟩ := Fin.ext hstep.symm
    rw [he]
    exact hout'
  exact Tile.Construction.Passes.Delay.StageGeometry.consecutive_output_offset
    ⟨ph,hph⟩ hout hnextOut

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

/-- Source frames of consecutive generations differ by exactly the native row pitch. -/
theorem next_frame (run : DelayRun) :
    run.next.frame = run.frame.shift (Tile.Checker.TreeStock.pos 0 17 0) := by
  have shift_shift (f : NativeFrame) (a b : Position 3) :
      (f.shift a).shift b = f.shift (a+b) :=
    congrArg (fun origin => (⟨origin,f.turn⟩ : NativeFrame))
      (Tile.Construction.Tower.PredSeams.frame_shift_place f a b)
  change run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*((run.generation+1:Nat):Int)) 0) =
    (run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*(run.generation:Int)) 0)).shift
      (Tile.Checker.TreeStock.pos 0 17 0)
  rw [shift_shift]
  congr 1
  funext k
  fin_cases k <;> simp [Tile.Checker.TreeStock.pos] <;> ring

/-- A physical source handoff between two DELAY contexts is exactly the
original generation successor; final deposits hand off to TRAVEL instead. -/
theorem delay_source_next
    (piece : SourcePiece) (run run' : DelayRun) (f f' : NativeFrame)
    (hk : piece.context.kind = .delay run)
    (hn : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    run' = run.next ∧ f' = run.next.frame := by
  cases piece
  case delayIdle r ph key =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq,
      RunContext.mk.injEq,RunKind.delay.injEq] at hn
    exact ⟨hn.1.2.symm,hn.2.symm⟩
  case delayTail r dep cont =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq,
      RunContext.mk.injEq,RunKind.delay.injEq] at hn
    exact ⟨hn.1.2.symm,hn.2.symm⟩
  case delayNew r dep =>
    simp only [SourcePiece.handoff] at hn
    split at hn <;> simp at hn
  all_goals first
    | (simp [SourcePiece.context] at hk; done)
    | (simp [SourcePiece.handoff] at hn; done)

/-- The actual last-piece handoff pins the next DELAY run and its frame.
This is an implication from the retained source edge, not a successor-existence
claim for arbitrary runs. -/
theorem delay_next_eq
    (run run' : DelayRun) (f f' : NativeFrame)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    run' = run.next ∧ f' = run.frame.shift (Tile.Checker.TreeStock.pos 0 17 0) := by
  cases hl : (Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).getLast? with
  | none => simp only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_none] at hn; cases hn
  | some piece =>
    have hmem := List.mem_of_getLast? hl
    have hp := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
      (by intro r hr; cases RunKind.delay.inj hr; rfl) piece hmem
    have hh : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f') := by
      simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hn
    obtain ⟨hr,hf⟩ := delay_source_next piece run run' f f'
      (congrArg RunContext.kind hp) hh
    exact ⟨hr,hf.trans (next_frame run)⟩

/-- Only the source idle/tail handoffs stay in DELAY. -/
theorem delay_source_continuing
    (piece : SourcePiece) (run run' : DelayRun) (f f' : NativeFrame)
    (hk : piece.context.kind = .delay run)
    (hn : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    Tile.Construction.Passes.Delay.West.continuing run.key = true := by
  cases piece
  case delayIdle r ph key =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    rw [key]
    rfl
  case delayTail r dep cont =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    exact cont
  case delayNew r dep =>
    simp only [SourcePiece.handoff] at hn
    split at hn <;> simp at hn
  all_goals first
    | (simp [SourcePiece.context] at hk; done)
    | (simp [SourcePiece.handoff] at hn; done)

/-- An actual next-DELAY edge produces continuing, rather than assuming it. -/
theorem continuing_of_delay_next
    (run run' : DelayRun) (f f' : NativeFrame)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    Tile.Construction.Passes.Delay.West.continuing run.key = true := by
  cases hl : (Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).getLast? with
  | none => simp only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_none] at hn; cases hn
  | some piece =>
    have hp := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
      (by intro r hr; cases RunKind.delay.inj hr; rfl) piece (List.mem_of_getLast? hl)
    have hh : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f') := by
      simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hn
    exact delay_source_continuing piece run run' f f' (congrArg RunContext.kind hp) hh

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

theorem source_length (run : DelayRun) :
    run.word.bits.length = run.original.bits.length := by
  exact Tile.Construction.Passes.Delay.Word.stageRow_length run.original.bits run.generation

theorem source_key (run : DelayRun) :
    run.key =
      Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation :=
  Tile.Construction.Passes.Delay.Generation.run_key_eq run

theorem source_parity (run : DelayRun) :
    run.parity = Tile.Construction.Passes.Delay.Stage.par run.entryParity run.generation := rfl

theorem origin_coords (L : Nat) (c : Fin L) :
    columnOrigin L c.val = pos (32 * (c.val : Int)) 0 0 := by
  exact Tile.Construction.Dispatch.Cube.columnOrigin_coords L c.val c.isLt

/-- The actual forward column c, normalized in the old suffix atlas.
    A single coordinate identity, with L positive because c : Fin L. -/
theorem station_coordinate (run : DelayRun)
    (c : Fin run.word.bits.length) (q : Position 3) :
    atlasSite run (Position.translate
       (columnOrigin run.word.bits.length c.val) q) =
      Position.translate
        (Tile.Construction.Passes.Delay.Stage.ofs (-32 * ((run.original.bits.length - 1 - c.val :
            Nat) : Int))
          (17 * (run.generation : Int))) q := by
  rw [origin_coords]
  have hl := source_length run
  have hc := c.isLt
  dsimp [atlasSite]
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, Tile.Construction.Passes.Delay.Stage.ofs, pos] <;> omega

/-- Actual source output at c is delta(stateAt(current prefix),read[c]).
    This is a generic arbitrary-list induction, not phase enumeration. -/
theorem bitRun_at {State : Type}
    (δ : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool) (c : Nat) (hc : c < w.length),
    (bitRun δ s w).1[c]? =
      some (δ (Tile.Construction.Passes.Out.OutgoingSource.controlAt δ s w c) (w[c]'hc)).1 := by
  intro s w
  induction w generalizing s with
  | nil =>
      intro c hc
      simp at hc
  | cons b bs ih =>
      intro c hc
      cases c with
      | zero => simp [bitRun, Tile.Construction.Passes.Out.OutgoingSource.controlAt]
      | succ c =>
          have hc' : c < bs.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hc
          have hh := ih (δ s b).2 c hc'
          simpa [bitRun, Tile.Construction.Passes.Out.OutgoingSource.controlAt, List.take_succ_cons]
              using hh

/-- The next-stage row, at *this actual column*, is precisely the
    installed transition's written bit. No free output agreement. -/
theorem stage_written_at (run : DelayRun)
    (c : Fin run.word.bits.length) :
    ((Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
        (run.generation+1))[c.val]?).getD false =
      (delta
        (Engine.stateAt (.delay run.initial) run.word.bits c.val)
        (run.word.bits[c.val]'c.isLt)).1 := by
  have hrun :
      Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
        (run.generation+1) =
        Engine.output (.delay run.initial) run.word.bits := by
    change
      (Tile.Construction.Passes.Delay.Word.run run.initial run.word.bits).1 =
        (bitRun delta run.initial run.word.bits).1
    rw [Tile.Construction.Passes.Delay.Generation.bitRun_delay_eq]
  rw [hrun]
  have ht := bitRun_at delta run.initial run.word.bits c.val c.isLt
  have he :
      (Engine.output (.delay run.initial) run.word.bits)[c.val]? =
        some (delta
          (Engine.stateAt (.delay run.initial) run.word.bits c.val)
          (run.word.bits[c.val]'c.isLt)).1 := by
    exact ht
  rw [he]
  rfl

theorem station_read_write (run : DelayRun)
    (c : Fin run.word.bits.length) :
    Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits run.generation
         (run.original.bits.length - 1 - c.val) =
        run.word.bits[c.val]'c.isLt ∧
    Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits (run.generation+1)
         (run.original.bits.length - 1 - c.val) =
      (delta
        (Engine.stateAt (.delay run.initial) run.word.bits c.val)
        (run.word.bits[c.val]'c.isLt)).1 := by
  have hl := source_length run
  have hi : run.original.bits.length - 1 -
      (run.original.bits.length - 1 - c.val) = c.val := by omega
  constructor
  · unfold Tile.Construction.Passes.Delay.Stage.rowBit
    rw [hi]
    change ((run.word.bits[c.val]?).getD false) = _
    rw [List.getElem?_eq_getElem c.isLt, Option.getD_some]
  · unfold Tile.Construction.Passes.Delay.Stage.rowBit
    rw [hi]
    exact stage_written_at run c

/-- EXACT actual source station's move membership -> old StCell.
    Tiles remain the original `delayTile`; only fst is projected. -/
theorem station_to_StCell
    (run : DelayRun) (c : Fin run.word.bits.length)
    (j : Fin 4) (m : SMove)
    (hm : m ∈ (SourcePiece.delayStation run c).moves j) :
    Tile.Construction.Passes.Delay.Stage.StCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
  let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
  let b := run.word.bits[c.val]'c.isLt
  have hpos : u.1 ∈
      Tile.Construction.Passes.Delay.Positions.stationPositions run.parity b (delta s b).1 := by
    have hmem : u.1 ∈
        ((Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity s b).map
            Prod.fst) :=
      List.mem_map_of_mem hu
    have he := Tile.Construction.Passes.Delay.Positions.localMoves_positions run.mode run.parity s b
    change (Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity s b).map
        Prod.fst = _ at he
    rw [he] at hmem
    exact hmem
  obtain ⟨br,bw⟩ := station_read_write run c
  refine ⟨run.original.bits.length - 1 - c.val, by
      have hc := c.isLt
      rw [← source_length run] <;> omega,
    u.1, ?_, ?_⟩
  · change u.1 ∈ Tile.Construction.Passes.Delay.Positions.stationPositions
      (Tile.Construction.Passes.Delay.Stage.par run.entryParity run.generation)
      (Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits run.generation
          (run.original.bits.length-1-c.val))
      (Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits (run.generation+1)
          (run.original.bits.length-1-c.val))
    rw [← source_parity run,br,bw]
    exact hpos
  · exact station_coordinate run c u.1

/-- Position-only translation for any old source move. -/
theorem mem_translated
    (xs : List LMove) (v : Position 3)
    (m : LMove)
    (hm : m ∈ xs.map (Tile.Checker.FiniteSingletonTrace.translateMove v)) :
    ∃ q ∈ xs.map Prod.fst, m.1 = Position.translate v q := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact ⟨u.1, List.mem_map_of_mem hu, rfl⟩

/-- One algebraic normalization, reused for prefix/fork/segment/head.
    The expression is source x, not a moved tile label. -/
theorem shift_to_atlas (run : DelayRun) (a k : Nat)
    (ha : a + k = run.word.bits.length - 1)
    (q : Position 3) :
    atlasSite run (Position.translate (pos (32*(a : Int)) 0 0) q) =
       Position.translate (Tile.Construction.Passes.Delay.Stage.ofs (-32*(k : Int))
          (17*(run.generation : Int))) q := by
  have hn := source_length run
  dsimp [atlasSite, Tile.Construction.Passes.Delay.Stage.ofs]
  funext d
  fin_cases d <;>
    simp [pos, Position.translate_apply] <;>
    omega

/-- The old route's original prefix (only when emitted by delayIdle),
    using the actual original prefixPiece_shift theorem. -/
theorem old_prefix_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : LMove)
    (hm : m ∈ prefixPiece run.mode run.parity run.key
      (32*(run.word.bits.length : Int)-1) 0) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
        (atlasSite run m.1) := by
  have hh := Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift
    run.mode run.parity run.key
    (32*(run.word.bits.length : Int)-1)
  have he : (32*(run.word.bits.length : Int)-1)-31 =
      32*((run.word.bits.length - 1 : Nat) : Int) := by
    omega
  rw [hh, he] at hm
  obtain ⟨q,hq,hpos⟩ := mem_translated _ _ _ hm
  refine ⟨q, ?_, ?_⟩
  · change q ∈ prefixGeom (Tile.Construction.Passes.Delay.Word.passKey run.original.bits
       run.generation)
    rw [← source_key run]
    simp only [prefixGeom, hcont, ↓reduceIte,
      List.mem_append]
    left
    simpa only [Tile.Construction.Passes.Delay.StageGeometry.prefixPiece_positions] using hq
  · rw [hpos]
    simpa using shift_to_atlas run (run.word.bits.length-1) 0
      (by omega) q

/-- The fork actually emitted between original prefix and old segment 0. -/
theorem old_fork_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
      (atlasSite run (pos (32*(run.word.bits.length : Int)-1) 8 5)) := by
  refine ⟨pos 31 8 5, ?_, ?_⟩
  · change pos 31 8 5 ∈
      prefixGeom (Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation)
    rw [← source_key run]
    simp [prefixGeom,hcont]
  · have hx : 32*(run.word.bits.length : Int)-1 =
        32*((run.word.bits.length - 1 : Nat) : Int)+31 := by
      omega
    rw [hx]
    funext d
    fin_cases d <;> simp [atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
                        Position.translate_apply,pos] <;> omega

/-- Source segment at j=i+1, in the old retained reversed index sequence.
    Its old first flag is exactly the atlas i=0 flag. -/
theorem old_segment_atlas (run : DelayRun) (i : Nat)
    (hi : i < run.word.bits.length)
    (m : LMove)
    (hm : m ∈ segmentPiece run.mode run.parity run.key
      (decide (i+1=run.word.bits.length)) (32*((i+1 : Nat) : Int)-1) 0) :
    Tile.Construction.Passes.Delay.Stage.SegCell run.original.bits run.generation
      (atlasSite run m.1) := by
  have hshift := Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift
    run.mode run.parity run.key
    (decide (i+1=run.word.bits.length))
    (32*((i+1 : Nat) : Int)-1)
  have hx : (32*((i+1 : Nat) : Int)-1)-31 = 32*(i : Int) := by omega
  rw [hshift,hx] at hm
  obtain ⟨q,hq,hpos⟩ := mem_translated _ _ _ hm
  refine ⟨run.original.bits.length-1-i, ?_, q, ?_, ?_⟩
  · rw [← source_length run]
    omega
  · have hq' : q ∈ segmentPositions (decide (i+1=run.word.bits.length)) := by
      rw [← Tile.Construction.Passes.Delay.SegmentGeometry.segmentPiece_positions]
      exact hq
    change q ∈ (if run.original.bits.length-1-i=0 then segGeomF else segGeomM)
    rw [← source_length run]
    by_cases hf : i+1=run.word.bits.length
    · have hz : run.word.bits.length-1-i=0 := by omega
      simpa only [hf,decide_true,if_pos hz] using hq'
    · have hz : run.word.bits.length-1-i≠0 := by omega
      simpa only [hf,decide_false,if_neg hz] using hq'
  · rw [hpos]
    rw [← source_length run]
    exact shift_to_atlas run i (run.word.bits.length-1-i)
      (by omega) q

/-- The head remains the actual original headPiece at x=-1. -/
theorem old_head_atlas (run : DelayRun)
    (m : LMove)
    (hm : m ∈ headPiece run.mode run.parity run.key
      (nextLaunch run.mode run.parity run.key) (-1) 0) :
    Tile.Construction.Passes.Delay.Stage.HeadCell run.original.bits run.generation
      (atlasSite run m.1) := by
  have hq : m.1 ∈ headGeom := by
    rw [← Tile.Construction.Passes.Delay.StageGeometry.headPiece_positions]
    exact List.mem_map_of_mem hm
  refine ⟨m.1,hq,?_⟩
  dsimp [atlasSite, Tile.Construction.Passes.Delay.Stage.ofs]
  rw [source_length]

/-- The LITERAL source fork + reversed segments + head from
    Tile.Construction.Passes.Delay.Cube.drop_continuing; no fabricated successor or gate. -/
theorem old_rest_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : LMove)
    (hm : m ∈
      ([(pos (32*(run.word.bits.length : Int)-1) 8 5,
          tailForkTile run.mode run.parity run.key)] ++
      ((List.range run.word.bits.length).reverse.flatMap fun i =>
        segmentPiece run.mode run.parity run.key
          (decide (i+1=run.word.bits.length))
          (32*((i+1 : Nat) : Int)-1) 0) ++
      headPiece run.mode run.parity run.key
        (nextLaunch run.mode run.parity run.key) (-1) 0)) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.SegCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.HeadCell run.original.bits run.generation
        (atlasSite run m.1) := by
  simp only [List.mem_append,List.mem_singleton] at hm
  rcases hm with (rfl | hm) | hm
  · exact Or.inl (old_fork_atlas run hL hcont)
  · obtain ⟨i,hi,hs⟩ := List.mem_flatMap.mp hm
    have hi' : i < run.word.bits.length :=
      List.mem_range.mp (List.mem_reverse.mp hi)
    exact Or.inr (Or.inl (old_segment_atlas run i hi' m hs))
  · exact Or.inr (Or.inr (old_head_atlas run m hm))

/-- The source has a true prefix and a legal route key, as given by
    the incoming actual At in the public theorem. -/
theorem continue_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : LMove)
    (hm : m ∈ continuingPiece run.mode run.parity run.key
      0 0 run.word.bits.length) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.SegCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.HeadCell run.original.bits run.generation
        (atlasSite run m.1) := by
  rcases Tile.Construction.Passes.Delay.Cube.mem_continuing run.mode run.parity
      run.key run.word.bits.length hm with hp | hr
  · exact Or.inl (old_prefix_atlas run hL hcont m (by
      simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hp))
  · exact old_rest_atlas run hL hcont m (by simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
                                              using hr)

/-- The *entire actual idle route* is included in the old atlas.
    This is not a claim about any repaired deposit prefix. -/
theorem delayIdle_to_RoundCell
    (run : DelayRun) (phase : Nat) (key : run.key = .idle phase)
    (j : Fin 4) (m : SMove)
    (hm : m ∈ (SourcePiece.delayIdle run phase key).moves j)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits) :
    Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  have hlt : run.generation < Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits :=
    Tile.Construction.Passes.Delay.Generation.lt_of_idle run hw hg key
  have hc : Tile.Construction.Passes.Delay.West.continuing run.key = true := by
    rw [key]; rfl
  simp only [SourcePiece.moves] at hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  have hu' : u ∈ continuingPiece run.mode run.parity run.key
      0 0 run.word.bits.length := by
    rw [key]
    exact hu
  have hL : 0 < run.word.bits.length := by rw [source_length]; have := hw.2; omega
  have hh := continue_atlas run hL hc u hu'
  right; left
  exact ⟨hlt,hh⟩

/-- The *actual retained tail*, after the original prefix deletion.
    Uses the checked drop_continuing lemma. -/
theorem delayTail_to_RoundCell
    (run : DelayRun)
    (deposit : ∃ ph bit first final,
      run.key = .deposit ph bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (j : Fin 4) (m : SMove)
    (hm : m ∈ (SourcePiece.delayTail run deposit continuing).moves j)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits) :
    Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  have hlt : run.generation < Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits :=
    Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hg continuing
  simp only [SourcePiece.moves] at hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at hu
  have hL : 0 < run.word.bits.length := by rw [source_length]; have := hw.2; omega
  have hh := old_rest_atlas run hL continuing u (by simpa
                                                      [sub_eq_add_neg,add_comm,add_left_comm,
                                                      add_assoc] using hu)
  right; left
  exact ⟨hlt,hh⟩

/-- The public entry is membership in the ACTUAL emitted delayPieces,
    not a free atlas-membership premise. -/
theorem emitted_old_to_round
    (run : DelayRun) (P : SourcePiece)
    (hP : P ∈ delayPieces run) (hOld : OldConstructor P)
    (j : Fin 4) (m : SMove) (hm : m ∈ P.moves j)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits) :
    Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  unfold delayPieces at hP
  rcases List.mem_append.mp hP with hs | he
  · obtain ⟨c,hc,hP⟩ := List.mem_map.mp hs
    subst P
    exact Or.inl (station_to_StCell run c j m hm)
  · unfold delayEnd at he
    split at he
    · simp only [List.mem_singleton] at he
      subst P
      exact delayIdle_to_RoundCell run _ _ j m hm hw hg
    · rcases List.mem_cons.mp he with hnew | htail
      · subst P; cases hOld
      · split at htail
        · simp only [List.mem_singleton] at htail
          subst P
          exact delayTail_to_RoundCell run _ _ j m hm hw hg
        · simp at htail
    · simp at he

theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

/-- Rebase a physical collision in two genuine consecutive source frames
into a collision in the same old stage atlas. No tile is changed. -/
theorem next_atlas_eq (run : DelayRun) (m t : SMove)
    (he : run.frame.place m.1 = run.next.frame.place t.1) :
    atlasSite run m.1 = atlasSite run.next t.1 := by
  change (run.entryFrame.shift (pos 0 (17*(run.generation:Int)) 0)).place m.1 =
    (run.entryFrame.shift (pos 0 (17*((run.generation+1:Nat):Int)) 0)).place t.1 at he
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place,
      Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := place_inj run.entryFrame he
  have hlen : run.next.word.bits.length = run.word.bits.length := by
    rw [source_length,source_length]
    rfl
  unfold atlasSite
  rw [hlen]
  funext d
  have hd := congrFun hp d
  fin_cases d <;>
    simp [Tile.Construction.Passes.Delay.Stage.ofs,pos,Position.translate_apply,DelayRun.next]
        at * <;> omega

end LegacyAtlas

/-- The existing old atlas has no cell below its ordinary row bound on a
noninitial original generation. -/
theorem round_y_lower (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (hpos : 0 < run.generation) (c : Position 3)
    (hc : Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits
        run.generation c) :
    17*(run.generation:Int)-1 ≤ c 1 := by
  have tr (k : Nat) (q : Position 3)
      (he : c = Position.translate (Tile.Construction.Passes.Delay.Stage.ofs (-32*(k:Int))
        (17*(run.generation:Int))) q) (hy : -1 ≤ q 1) :
      17*(run.generation:Int)-1 ≤ c 1 := by
    have hh := congrFun he (1 : Fin 3)
    simp [Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
        Position.translate_apply] at hh
    omega
  rcases hc with hs | hr
  · obtain ⟨k,hk,q,hq,he⟩ := hs
    exact tr k q he (Tile.Construction.Passes.Delay.Stage.st_bound _ _ _ q hq).2.2.1
  · rcases hr with ⟨hlt,hpre | hseg | hhead⟩ | ⟨hlast,hz⟩
    · obtain ⟨q,hq,he⟩ := hpre
      have hb := Tile.Construction.Passes.Delay.StageGeometry.prefix_bound
        (Tile.Construction.Passes.Delay.Stage.passState run.original.bits run.generation) q hq
      have hy := Tile.Construction.Passes.Delay.Stage.pre_ylo hw.1 hw.2 hg (by omega)
      have hqlo := hb.2.2.1
      change (if (Tile.Construction.Passes.Delay.Word.passKey run.original.bits
          run.generation).first
        then (-15:Int) else -1) ≤ q 1 at hqlo
      exact tr 0 q he (hy.trans hqlo)
    · obtain ⟨k,hk,q,hq,he⟩ := hseg
      have hb : Tile.Construction.Passes.Delay.StageGeometry.Bounded (-1)
          (if k=0 then segGeomF else segGeomM) := by
        split
        · exact (Tile.Construction.Passes.Delay.Stage.route_bound).1
        · exact (Tile.Construction.Passes.Delay.Stage.route_bound).2.1
      exact tr k q he (hb q hq).2.2.1
    · obtain ⟨q,hq,he⟩ := hhead
      exact tr (run.original.bits.length-1) q he
        ((Tile.Construction.Passes.Delay.Stage.route_bound).2.2 q hq).2.2.1
    · obtain ⟨q,hq,he⟩ := hz
      have hb := Tile.Construction.Passes.Delay.StageGeometry.gate_bound
        (Tile.Construction.Passes.Delay.Stage.passState run.original.bits run.generation) q hq
      exact tr 0 q he hb.2.2.1

/-- The repaired prefix of a noninitial original generation has y>=2.
Its original key and installed point-list membership produce the bound. -/
theorem new_move_nonfirst_y_lower (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (hg : 0 < run.generation) (hL : 0 < run.word.bits.length)
    (j : Fin 4) (m : StringMove)
    (hm : m ∈ (SourcePiece.delayNew run dep).moves j) : 2 ≤ m.1 1 := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  obtain ⟨ph,bit,first,final,hkey⟩ := dep
  have hf := (actual_run_deposit_info run ph bit first final hkey).2 hg
  subst first
  have hpts : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (depositParams run ⟨ph,bit,false,final,hkey⟩) =
      Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit false final := by
    have hk' : Tile.Construction.Passes.Delay.DepositRepairStock.key
        (depositParams run ⟨ph,bit,false,final,hkey⟩) = .deposit ph bit false final := hkey
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
    rw [hk']
  let q := Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
    (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (depositParams run ⟨ph,bit,false,final,hkey⟩)) i
  have hq0 : q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (depositParams run ⟨ph,bit,false,final,hkey⟩) := List.getElem_mem i.isLt
  have hq : q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit false final :=
    Eq.mp (congrArg (fun xs => q ∈ xs) hpts) hq0
  have hy := repaired_points_nonfirst_y_lower run.finalState ph bit final hkey q hq
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
  simpa only [q,Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,Position.translate_apply,
    Tile.Checker.TreeStock.pos,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons,
    Matrix.cons_val_zero,zero_add] using hy

/-- Every actual emitted piece of a later generation lies above y=-1.
The old atlas handles S/B; the actual repaired-prefix bound handles N. -/
theorem later_piece_y_lower (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (hpos : 0 < run.generation) (P : SourcePiece)
    (hP : P ∈ Tile.Construction.Arm.Passes.delayPieces run) (j : Fin 4)
    (m : StringMove) (hm : m ∈ P.moves j) : -1 ≤ m.1 1 := by
  by_cases ho : LegacyAtlas.OldConstructor P
  · have ha := LegacyAtlas.emitted_old_to_round run P hP ho j m hm hw hg
    have hy := round_y_lower run hw hg hpos _ ha
    simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
      Tile.Checker.TreeStock.pos,Position.translate_apply] at hy
    omega
  · have hctx := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
      (by intro r hr; cases RunKind.delay.inj hr; rfl) P hP
    have hk := congrArg RunContext.kind hctx
    cases P
    case delayNew r dep =>
      simp only [SourcePiece.context,RunKind.delay.injEq] at hk
      subst r
      have hL : 0 < run.word.bits.length := by
        rw [LegacyAtlas.source_length]
        have := hw.2
        omega
      have hy := new_move_nonfirst_y_lower run dep hpos hL j m hm
      omega
    all_goals first
      | (simp [LegacyAtlas.OldConstructor] at ho; done)
      | (simp [SourcePiece.context] at hk; done)

/-- Two real DELAY continuation edges separate every source move of the
first and third original generations. Both repaired prefixes and retained
old components are included, with their complete source tiles unchanged. -/
theorem gap_two_piece_positions_ne
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame))
    (hn' : Tile.Construction.Arm.Passes.passNext ⟨run.next.word,.delay run.next⟩ run.next.frame =
      some (.outgoing ⟨run.next.next.word,.delay run.next.next⟩ run.next.next.frame))
    (P Q : SourcePiece) (hP : P ∈ Tile.Construction.Arm.Passes.delayPieces run)
    (hQ : Q ∈ Tile.Construction.Arm.Passes.delayPieces run.next.next)
    (m t : StringMove) (hm : m ∈ P.moves f.turn)
    (ht : t ∈ Q.moves run.next.next.frame.turn) :
    f.place m.1 ≠ run.next.next.frame.place t.1 := by
  obtain ⟨hf,_,_,hw,hg⟩ := at_delay_source_data run f hA
  have hc := continuing_of_delay_next run run.next f run.next.frame hn
  have hc' := continuing_of_delay_next run.next run.next.next run.next.frame run.next.next.frame hn'
  have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hg hc
  have hg' : run.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass
      run.original.bits := hlt
  have hlt' := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run.next hw hg' hc'
  have hg'' : run.next.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass
      run.original.bits := hlt'
  have hly := later_piece_y_lower run.next.next hw hg''
    (by change 0 < run.generation+1+1; omega) Q hQ _ t ht
  have hL : 1 ≤ run.word.bits.length := by
    rw [LegacyAtlas.source_length]
    have := hw.2
    omega
  have hctx := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
    (by intro r hr; cases RunKind.delay.inj hr; rfl) P hP
  have hb := Tile.Construction.Passes.Delay.Cube.delay_moves_box P run
      (congrArg RunContext.kind hctx) hL _ hm
  have huy : m.1 1 ≤ 25 := hb.2.2.2.1
  intro he
  rw [hf] at he
  change (run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*(run.generation:Int)) 0)).place
      m.1 =
    (run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*((run.generation+1+1:Nat):Int))
        0)).place t.1 at he
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place,
      Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := LegacyAtlas.place_inj run.entryFrame he
  have hy := congrFun hp (1 : Fin 3)
  simp [Tile.Checker.TreeStock.pos] at hy
  omega

/-- The exact complete emitted pass lists two real DELAY generations apart
have disjoint positions, including both repaired N and retained S/B pieces. -/
theorem gap_two_positions_disjoint
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame))
    (hn' : Tile.Construction.Arm.Passes.passNext ⟨run.next.word,.delay run.next⟩ run.next.frame =
      some (.outgoing ⟨run.next.next.word,.delay run.next.next⟩ run.next.next.frame)) :
    List.Disjoint
      (((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst)
      (((Tile.Construction.Arm.Passes.passPieces ⟨run.next.next.word,.delay run.next.next⟩).flatMap
          fun Q =>
        Tile.Construction.Intake.DeliveryMoves.placed run.next.next.frame
          (Q.moves run.next.next.frame.turn)).map Prod.fst) := by
  intro x hx hx'
  simp only [List.map_flatMap,Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,
    Function.comp_def,List.mem_flatMap,List.mem_map] at hx hx'
  obtain ⟨P,hP,m,hm,he⟩ := hx
  obtain ⟨Q,hQ,t,ht,he'⟩ := hx'
  exact gap_two_piece_positions_ne run f hA hn hn' P Q hP hQ m t hm ht
    (he.trans he'.symm)

theorem station_east_y (p : Parity) (b w : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w,
      q 0 = 31 → 1 ≤ q 1 ∧ q 1 ≤ 9 := by
  have hr : ∀ q ∈ Tile.Construction.Passes.Delay.Positions.readerPositions b, q 0 ≤ 7 := by
    cases b <;> decide
  have hs : ∀ q ∈ Tile.Construction.Passes.Delay.Positions.nativeStorePositions p b w, q 0 ≤ 7 := by
    cases p <;> cases b <;> cases w <;> decide
  have ht : ∀ q ∈ Tile.Construction.Passes.Delay.Positions.nativeReturnPositions p w, q 0 ≤ 7 := by
    cases p <;> cases w <;> decide
  have hg : ∀ q ∈ Tile.Construction.Passes.Delay.Positions.guidePositions, 1 ≤ q 1 ∧ q 1 ≤ 9 := by
    decide
  intro q hq hx
  simp only [Tile.Construction.Passes.Delay.Positions.stationPositions,List.mem_append,
      List.mem_singleton,
    or_assoc] at hq
  rcases hq with hq | hq | hq | hq | hq
  · have := hr q hq; omega
  · have := hs q hq; omega
  · have := ht q hq; omega
  · exact hg q hq
  · subst q; decide

theorem first_segment_y_upper :
    ∀ q ∈ Tile.Construction.Passes.Delay.SegmentGeometry.segmentPositions true,
      q 1 ≤ 18 := by
  decide

/-- The idle phase does not change the original tail's position list. -/
theorem idle_prefix_bounds (ph : Nat) (q : Position 3)
    (hq : q ∈ prefixGeom (.idle ph)) : q 0 ≤ 32 ∧ 2 ≤ q 1 := by
  have h : ∀ q ∈ prefixGeom (.idle 0), q 0 ≤ 32 ∧ 2 ≤ q 1 := by decide
  exact h q hq

/-- In the rightmost source strip, retained old components of a nonfinal
generation lie below y=19. The old final gate is excluded by the actual bound. -/
theorem round_right_y_upper (run : DelayRun)
    (hg : run.generation < Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (c : Position 3)
    (hc : Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits
        run.generation c)
    (hx : 31 ≤ c 0) : c 1 ≤ 17*(run.generation:Int)+18 := by
  have tr (k : Nat) (q : Position 3)
      (he : c = Position.translate (Tile.Construction.Passes.Delay.Stage.ofs (-32*(k:Int))
        (17*(run.generation:Int))) q) (hy : q 1 ≤ 18) :
      c 1 ≤ 17*(run.generation:Int)+18 := by
    have hh := congrFun he (1 : Fin 3)
    simp [Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
        Position.translate_apply] at hh
    omega
  rcases hc with hs | hr
  · obtain ⟨k,hk,q,hq,he⟩ := hs
    have hb := Tile.Construction.Passes.Delay.StageBoxes.station_rect _ _ _ q hq
    simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
        Tile.Construction.Passes.Delay.StageBoxes.stationRect] at hb
    have hcx := congrFun he (0 : Fin 3)
    simp [Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
        Position.translate_apply] at hcx
    have heast : q 0 = 31 := by omega
    have hy := station_east_y _ _ _ q hq heast
    exact tr k q he (by omega)
  · rcases hr with ⟨hlt,hpre | hseg | hhead⟩ | ⟨hlast,hz⟩
    · obtain ⟨q,hq,he⟩ := hpre
      have hy := Tile.Construction.Passes.Delay.StagePrefixNear.continuing_prefix_upper
        (Tile.Construction.Passes.Delay.Stage.passState run.original.bits run.generation) q hq
      exact tr 0 q he hy
    · obtain ⟨k,hk,q,hq,he⟩ := hseg
      have hb := Tile.Construction.Passes.Delay.StageBoxes.segment_rect (decide (k=0)) q
        (by by_cases hk0 : k=0 <;> simpa [hk0,segGeomF,segGeomM] using hq)
      simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
          Tile.Construction.Passes.Delay.StageBoxes.segmentRect] at hb
      have hcx := congrFun he (0 : Fin 3)
      simp [Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
          Position.translate_apply] at hcx
      have hk0 : k=0 := by omega
      subst k
      have hq' : q ∈ Tile.Construction.Passes.Delay.SegmentGeometry.segmentPositions true := by
          simpa using hq
      exact tr 0 q he (first_segment_y_upper q hq')
    · obtain ⟨q,hq,he⟩ := hhead
      have hb := Tile.Construction.Passes.Delay.StageBoxes.head_rect q hq
      simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
          Tile.Construction.Passes.Delay.StageBoxes.headRect] at hb
      have hcx := congrFun he (0 : Fin 3)
      simp [Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
          Position.translate_apply] at hcx
      omega
    · omega

/-- Transfer a point-y fact through the original repaired emitter. Its
last-column translation has zero y offset; the full tile is retained. -/
theorem new_move_y_transfer (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (hL : 0 < run.word.bits.length) (j : Fin 4) (m : StringMove)
    (hm : m ∈ (SourcePiece.delayNew run dep).moves j) (P : Int → Prop)
    (h : ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints (depositParams run dep),
        P q.2.1) :
    P (m.1 1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  have hb := h _ (List.getElem_mem i.isLt)
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
  simpa only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,Position.translate_apply,
    Tile.Checker.TreeStock.pos,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons,
    Matrix.cons_val_zero,zero_add] using hb

theorem new_move_y_upper (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (hL : 0 < run.word.bits.length) (j : Fin 4) (m : StringMove)
    (hm : m ∈ (SourcePiece.delayNew run dep).moves j) : m.1 1 ≤ 24 := by
  apply new_move_y_transfer run dep hL j m hm (fun y => y ≤ 24)
  obtain ⟨ph,bit,first,final,hkey⟩ := dep
  have hpts : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (depositParams run ⟨ph,bit,first,final,hkey⟩) =
      Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final := by
    have hk' : Tile.Construction.Passes.Delay.DepositRepairStock.key
        (depositParams run ⟨ph,bit,first,final,hkey⟩) = .deposit ph bit first final := hkey
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
    rw [hk']
  rw [hpts]
  obtain ⟨hv0,hv1,hfirst,_⟩ := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
    run.finalState ph bit first final hkey
  have hb : ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final,
      Tile.Construction.Passes.Delay.Cube.InBox 31 52 (-12) 24 (-3) 5 q :=
    Tile.Construction.Passes.Delay.Cube.polyline_box _ (fun q hq =>
      Tile.Construction.Passes.Delay.Cube.repaired_box _ bit first final ⟨hv0,hv1⟩ hfirst q
        (Tile.Construction.Passes.Delay.Cube.mem_cleanCorners _ hq))
  intro q hq
  exact (hb q hq).2.2.2.1

theorem new_move_early_y_upper (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key = .deposit ph bit first false)
    (hv : depositOffset ph ≤ 2)
    (hL : 0 < run.word.bits.length) (j : Fin 4) (m : StringMove)
    (hm : m ∈ (SourcePiece.delayNew run dep).moves j) : m.1 1 ≤ 8 := by
  apply new_move_y_transfer run dep hL j m hm (fun y => y ≤ 8)
  have hpts : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints (depositParams run dep) =
      Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first false := by
    have hk' : Tile.Construction.Passes.Delay.DepositRepairStock.key (depositParams run dep) =
        .deposit ph bit first false := hk
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
    rw [hk']
  rw [hpts]
  exact repaired_points_early_y_upper run.finalState ph bit first hk hv

/-- Retained old components cannot meet a repaired prefix one real source
generation later: the right strip is below 19 while the later N starts at 19. -/
theorem old_next_new_ne (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation < Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (m : StringMove)
    (ha : Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits
        run.generation
      (LegacyAtlas.atlasSite run m.1))
    (dep : ∃ ph bit first final, run.next.key = .deposit ph bit first final)
    (t : StringMove) (ht : t ∈ (SourcePiece.delayNew run.next dep).moves run.next.frame.turn) :
    run.frame.place m.1 ≠ run.next.frame.place t.1 := by
  have hlen : run.next.word.bits.length = run.word.bits.length := by
    rw [LegacyAtlas.source_length,LegacyAtlas.source_length]
    rfl
  have hL : 0 < run.word.bits.length := by
    rw [LegacyAtlas.source_length]
    have := hw.2
    omega
  have hL' : 0 < run.next.word.bits.length := by omega
  have hs := Tile.Construction.Passes.Delay.CrossConsistent.repaired_new_slices run.next dep _ hL' t
      ht
  have hyN := new_move_nonfirst_y_lower run.next dep
    (by change 0 < run.generation+1; omega) hL' _ t ht
  intro he
  have he' := LegacyAtlas.next_atlas_eq run m t he
  have hcX : 31 ≤ LegacyAtlas.atlasSite run m.1 0 := by
    rw [he']
    simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
      Position.translate_apply]
    have hsX := hs.1
    rw [hlen] at hsX
    omega
  have hb := round_right_y_upper run hg _ ha hcX
  have hy := congrFun he' (1 : Fin 3)
  simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
    Position.translate_apply,DelayRun.next] at hy hb
  omega

/-- Against a later idle round, N is separated from stations and the old prefix
by its two left slices, and from segments/head by y<=24 versus y>=25. -/
theorem new_next_idle_old_ne (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg' : run.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (ph' : Nat) (hk' : run.next.key = .idle ph')
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (m : StringMove) (hm : m ∈ (SourcePiece.delayNew run dep).moves run.frame.turn)
    (t : StringMove)
    (hb : Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits
        run.next.generation
      (LegacyAtlas.atlasSite run.next t.1)) :
    run.frame.place m.1 ≠ run.next.frame.place t.1 := by
  have hL : 0 < run.word.bits.length := by
    rw [LegacyAtlas.source_length]
    have := hw.2
    omega
  have hs := Tile.Construction.Passes.Delay.CrossConsistent.repaired_new_slices run dep _ hL m hm
  have hmy := new_move_y_upper run dep hL _ m hm
  have hlt' := Tile.Construction.Passes.Delay.Generation.lt_of_idle run.next hw hg' hk'
  intro he
  have he' := LegacyAtlas.next_atlas_eq run m t he
  rcases hb with hst | hr
  · obtain ⟨k,hk,q,hq,hpos⟩ := hst
    have hqbox := Tile.Construction.Passes.Delay.StageBoxes.station_rect _ _ _ q hq
    simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
        Tile.Construction.Passes.Delay.StageBoxes.stationRect] at hqbox
    have hqx := congrFun (he'.trans hpos) (0 : Fin 3)
    have hqy := congrFun (he'.trans hpos) (1 : Fin 3)
    simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
      Position.translate_apply,DelayRun.next] at hqx hqy
    have hx : m.1 0 = 32*(run.word.bits.length:Int)-1 := by omega
    have hqe : q 0 = 31 := by omega
    have hyN := (hs.2.1 hx).2
    have hyQ := (station_east_y _ _ _ q hq hqe).1
    omega
  · rcases hr with ⟨hlt,hpre | hseg | hhead⟩ | ⟨hlast,hz⟩
    · obtain ⟨q,hq,hpos⟩ := hpre
      have hq' : q ∈ prefixGeom (.idle ph') := by
        have hekey : Tile.Construction.Passes.Delay.Word.passKey run.original.bits
            run.next.generation = .idle ph' :=
          (LegacyAtlas.source_key run.next).symm.trans hk'
        rw [hekey] at hq
        exact hq
      have hqb := idle_prefix_bounds ph' q hq'
      have hqx := congrFun (he'.trans hpos) (0 : Fin 3)
      have hqy := congrFun (he'.trans hpos) (1 : Fin 3)
      simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
          Tile.Checker.TreeStock.pos,
        Position.translate_apply,DelayRun.next] at hqx hqy
      have hxe : m.1 0 = 32*(run.word.bits.length:Int)-1 ∨
          m.1 0 = 32*(run.word.bits.length:Int) := by omega
      rcases hxe with hx | hx
      · have hyN := (hs.2.1 hx).2; omega
      · have hyN := (hs.2.2 hx).2; omega
    · obtain ⟨k,hk,q,hq,hpos⟩ := hseg
      have hq' : q ∈ Tile.Construction.Passes.Delay.SegmentGeometry.segmentPositions
          (decide (k=0)) := by
        by_cases hk0 : k=0 <;> simpa [hk0,segGeomF,segGeomM] using hq
      have hqbox := Tile.Construction.Passes.Delay.StageBoxes.segment_rect _ q hq'
      simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
          Tile.Construction.Passes.Delay.StageBoxes.segmentRect] at hqbox
      have hqy := congrFun (he'.trans hpos) (1 : Fin 3)
      simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
          Tile.Checker.TreeStock.pos,
        Position.translate_apply,DelayRun.next] at hqy
      omega
    · obtain ⟨q,hq,hpos⟩ := hhead
      have hqbox := Tile.Construction.Passes.Delay.StageBoxes.head_rect q hq
      simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
          Tile.Construction.Passes.Delay.StageBoxes.headRect] at hqbox
      have hqy := congrFun (he'.trans hpos) (1 : Fin 3)
      simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
          Tile.Checker.TreeStock.pos,
        Position.translate_apply,DelayRun.next] at hqy
      omega
    · exact (Nat.ne_of_lt (show run.next.generation <
        Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits from hlt')) hlast

/-- A repaired prefix versus later retained components: the genuine next
key is idle, or another deposit forces the earlier repaired prefix below 9. -/
theorem new_next_old_ne (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg' : run.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : StringMove) (hm : m ∈ (SourcePiece.delayNew run dep).moves run.frame.turn)
    (t : StringMove)
    (hb : Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits
        run.next.generation
      (LegacyAtlas.atlasSite run.next t.1)) :
    run.frame.place m.1 ≠ run.next.frame.place t.1 := by
  obtain hidle | ⟨k,hk,hgen,hout,hkey⟩ := Tile.Construction.Passes.Delay.Stage.passKey_cases
    hw.1 hw.2 run.next.generation hg'
  · have hk' : run.next.key = .idle (run.next.generation%32) := by
      rw [LegacyAtlas.source_key]
      exact hidle.2
    exact new_next_idle_old_ne run hw hg' _ hk' dep m hm t hb
  · have hk' : run.next.key = .deposit (run.next.generation%32)
        ((run.original.bits[run.original.bits.length-1-k]?).getD false)
        (decide (k=0)) (decide (k=run.original.bits.length-1)) := by
      rw [LegacyAtlas.source_key]
      exact hkey
    obtain ⟨ph,bit,first,final,hkey0⟩ := dep
    have hf : final=false := by
      cases final with
      | false => rfl
      | true => simp [hkey0,Tile.Construction.Passes.Delay.West.continuing] at hc
    subst final
    have hv := actual_consecutive_deposit_offset run ph _ bit first _ _ _ hkey0 hk'
    have hL : 0 < run.word.bits.length := by
      rw [LegacyAtlas.source_length]
      have := hw.2
      omega
    have hyN := new_move_early_y_upper run ⟨ph,bit,first,false,hkey0⟩
      ph bit first hkey0 hv hL _ m hm
    have hyOld := round_y_lower run.next hw hg'
      (by change 0 < run.generation+1; omega) _ hb
    intro he
    have he' := LegacyAtlas.next_atlas_eq run m t he
    have hy := congrFun he' (1 : Fin 3)
    simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
      Position.translate_apply,DelayRun.next] at hy hyOld
    omega

theorem new_next_new_ne (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (dep' : ∃ ph bit first final, run.next.key = .deposit ph bit first final)
    (m t : StringMove)
    (hm : m ∈ (SourcePiece.delayNew run dep).moves run.frame.turn)
    (ht : t ∈ (SourcePiece.delayNew run.next dep').moves run.next.frame.turn) :
    run.frame.place m.1 ≠ run.next.frame.place t.1 := by
  obtain ⟨ph,bit,first,final,hkey⟩ := dep
  obtain ⟨ph',bit',first',final',hkey'⟩ := dep'
  have hf : final=false := by
    cases final with
    | false => rfl
    | true => simp [hkey,Tile.Construction.Passes.Delay.West.continuing] at hc
  subst final
  have hv := actual_consecutive_deposit_offset run ph ph' bit first bit' first' final' hkey hkey'
  have hL : 0 < run.word.bits.length := by
    rw [LegacyAtlas.source_length]
    have := hw.2
    omega
  have hL' : 0 < run.next.word.bits.length := by
    rw [LegacyAtlas.source_length]
    change 0 < run.original.bits.length
    have := hw.2
    omega
  have hmy := new_move_early_y_upper run ⟨ph,bit,first,false,hkey⟩
    ph bit first hkey hv hL _ m hm
  have hty := new_move_nonfirst_y_lower run.next ⟨ph',bit',first',final',hkey'⟩
    (by change 0 < run.generation+1; omega) hL' _ t ht
  intro he
  have he' := LegacyAtlas.next_atlas_eq run m t he
  have hy := congrFun he' (1 : Fin 3)
  simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
    Position.translate_apply,DelayRun.next] at hy
  omega

theorem new_of_not_old (run : DelayRun) (P : SourcePiece)
    (hP : P ∈ Tile.Construction.Arm.Passes.delayPieces run) (ho : ¬ LegacyAtlas.OldConstructor P) :
    ∃ dep, P = SourcePiece.delayNew run dep := by
  have hctx := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
    (by intro r hr; cases RunKind.delay.inj hr; rfl) P hP
  have hk := congrArg RunContext.kind hctx
  cases P
  case delayNew r dep =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    exact ⟨dep,rfl⟩
  all_goals first
    | (simp [LegacyAtlas.OldConstructor] at ho; done)
    | (simp [SourcePiece.context] at hk; done)

/-- One genuine DELAY continuation separates every complete source piece
of the two generations, including all four retained/repaired component pairs. -/
theorem adjacent_piece_positions_ne
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame))
    (P Q : SourcePiece) (hP : P ∈ Tile.Construction.Arm.Passes.delayPieces run)
    (hQ : Q ∈ Tile.Construction.Arm.Passes.delayPieces run.next)
    (m t : StringMove) (hm : m ∈ P.moves f.turn)
    (ht : t ∈ Q.moves run.next.frame.turn) :
    f.place m.1 ≠ run.next.frame.place t.1 := by
  obtain ⟨hf,_,_,hw,hg⟩ := at_delay_source_data run f hA
  have hc := continuing_of_delay_next run run.next f run.next.frame hn
  have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hg hc
  have hg' : run.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass
      run.original.bits := hlt
  subst f
  by_cases hoP : LegacyAtlas.OldConstructor P
  · by_cases hoQ : LegacyAtlas.OldConstructor Q
    · exact LegacyAtlas.adjacent_old_positions_ne run run.next run.frame run.next.frame
        hA hn P Q hP hQ hoP hoQ m t hm ht
    · obtain ⟨dep,rfl⟩ := new_of_not_old run.next Q hQ hoQ
      have ha := LegacyAtlas.emitted_old_to_round run P hP hoP _ m hm hw hg
      exact old_next_new_ne run hw hlt m ha dep t ht
  · obtain ⟨dep,rfl⟩ := new_of_not_old run P hP hoP
    by_cases hoQ : LegacyAtlas.OldConstructor Q
    · have hb := LegacyAtlas.emitted_old_to_round run.next Q hQ hoQ _ t ht hw hg'
      exact new_next_old_ne run hw hg' dep hc m hm t hb
    · obtain ⟨dep',rfl⟩ := new_of_not_old run.next Q hQ hoQ
      exact new_next_new_ne run hw hc dep dep' m t hm ht

/-- Exact whole-pass position disjointness for an actual adjacent DELAY
handoff. No output-word, liveness, first-flag or shared-frame premise is added. -/
theorem adjacent_positions_disjoint
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame)) :
    List.Disjoint
      (((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst)
      (((Tile.Construction.Arm.Passes.passPieces ⟨run.next.word,.delay run.next⟩).flatMap fun Q =>
        Tile.Construction.Intake.DeliveryMoves.placed run.next.frame
            (Q.moves run.next.frame.turn)).map Prod.fst) := by
  intro x hx hx'
  simp only [List.map_flatMap,Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,
    Function.comp_def,List.mem_flatMap,List.mem_map] at hx hx'
  obtain ⟨P,hP,m,hm,he⟩ := hx
  obtain ⟨Q,hQ,t,ht,he'⟩ := hx'
  exact adjacent_piece_positions_ne run f hA hn P Q hP hQ m t hm ht (he.trans he'.symm)

end Tile.Construction.Passes.Delay.AdjacentConsistent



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

/-- Source rotations are injective, via the checked native quarter turn. -/
theorem rot_injective (s : Nat) : Function.Injective
    (fun u : Tile.Construction.Model.Scale.Pt => Tile.Construction.Model.Scale.rot u s) := by
  intro u v he
  have hv := congrArg Tile.Construction.Chain.RetentionHome.vec he
  rw [Tile.Construction.Passes.Out.OutgoingFrames.vec_rot,
      Tile.Construction.Passes.Out.OutgoingFrames.vec_rot] at hv
  have hw := QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow (s%4)) hv
  have hp := congrArg ptOf hw
  rcases u with ⟨ux,uy,uz⟩
  rcases v with ⟨vx,vy,vz⟩
  simpa [ptOf,Tile.Construction.Chain.RetentionHome.vec] using hp

/-- Same-leg collisions preserve the exact unrotated 17-pitch y equation. -/
theorem same_leg_y_eq (leg : Tile.Construction.Chain.RetentionHome.Leg) (i j : Int)
    (u v : Tile.Construction.Model.Scale.Pt)
    (he : leg.place i u = leg.place j v) :
    leg.y + 17*i + u.2.1 = leg.y + 17*j + v.2.1 := by
  change leg.T + Tile.Construction.Model.Scale.rot (leg.ox+u.1,leg.y+17*i+u.2.1,
      leg.z+leg.dz*i+u.2.2) leg.j =
    leg.T + Tile.Construction.Model.Scale.rot (leg.ox+v.1,leg.y+17*j+v.2.1,leg.z+leg.dz*j+v.2.2)
        leg.j at he
  have hl := rot_injective leg.j (add_left_cancel he)
  exact congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) hl

/-- The exact actual frame translates source-site equality to equality of
leg cells in their common sender block. Both original full moves stay inputs. -/
theorem at_site_eq_leg {n : Nat} {root : Root} {bay : Fin 3} {s idx i idx' j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx' j Q.context g)
    (he : f.place a.1 = g.place b.1) :
    (legAt n bay idx).place (i:Int) (ptOf a.1) =
      (legAt n bay idx').place (j:Int) (ptOf b.1) := by
  rw [at_frame_eq hA,at_frame_eq hB] at he
  unfold fr at he
  rw [Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place,
      Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place] at he
  exact rot_injective s (Tile.Construction.Passes.Out.WindowGate.place_inj he)

/-- An actual same-leg meeting has pass gap at most one, or at most two
for DELAY. This does not assert separation between distinct legs. -/
theorem at_same_leg_collision_gap {n : Nat} {root : Root} {bay : Fin 3} {s idx i j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : f.place a.1 = g.place b.1) :
    i ≤ j + passGap (segAt bay idx) ∧ j ≤ i + passGap (segAt bay idx) := by
  have hu := (at_source_local_box hA ha).2
  have hv := (at_source_local_box hB hb).2
  have hy := same_leg_y_eq (legAt n bay idx) (i:Int) (j:Int)
    (ptOf a.1) (ptOf b.1) (at_site_eq_leg hA hB he)
  cases hs : segAt bay idx <;>
    simp only [hs,LocalBox,passGap,Tile.Construction.Chain.Footprint.stdBox,
        Tile.Construction.Passes.Delay.Cube.dlyBoxR] at hu hv ⊢ <;>
    omega

end Tile.Construction.Arm.Consistent



end

-- source: Tile.Construction.Arm.WholeArmConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.WholeArmConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind NativeFrame SourcePiece StringMove DelayRun HandoffTarget WordVersion OutExit EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wLift0)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len tdnOff)

open Tile.Construction.Arm.Passes (passPieces passNext Adv liftPieces outPieces)

open Tile.Construction.Arm.Trajectory (ShortPair OrderedPair)

noncomputable section

theorem move_mem_pass
    {ctx : RunContext} {f : NativeFrame}
    {P : SourcePiece} {a : StringMove}
    (hP : P ∈ passPieces ctx) (ha : a ∈ P.moves f.turn) :
    (f.place a.1, a.2) ∈ passMoves ctx f := by
  apply List.mem_flatMap.mpr
  refine ⟨P, hP, ?_⟩
  unfold Tile.Construction.Intake.DeliveryMoves.placed
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

theorem site_mem_pass
    {ctx : RunContext} {f : NativeFrame}
    {P : SourcePiece} {a : StringMove}
    (hP : P ∈ passPieces ctx) (ha : a ∈ P.moves f.turn) :
    f.place a.1 ∈ passSites ctx f :=
  List.mem_map.mpr
    ⟨(f.place a.1, a.2), move_mem_pass hP ha, rfl⟩

theorem moves_ne_of_pass_disjoint
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hd : List.Disjoint (passSites ctx f) (passSites ctx' g))
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  intro he
  apply List.disjoint_left.mp hd (site_mem_pass hP ha)
  simpa only [he] using site_mem_pass hQ hb

/-- Functional full-tile agreement; no global arm nodup conclusion. -/
theorem siteConsistent_of_positions_nodup :
    ∀ (l : List Tile.Construction.Intake.DeliveryLinks.Move),
      (l.map Prod.fst).Nodup →
        Tile.Construction.Progress.ColoredOneStep.SiteConsistent l
  | [], _ => by
      intro a ha
      cases ha
  | x :: xs, h => by
      have hh := List.nodup_cons.mp h
      intro a ha b hb he
      rcases List.mem_cons.mp ha with hax | hax
      · subst a
        rcases List.mem_cons.mp hb with hbx | hbx
        · subst b
          rfl
        · exfalso
          apply hh.1
          have hm : b.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hbx
          simpa only [←he] using hm
      · rcases List.mem_cons.mp hb with hbx | hbx
        · subst b
          exfalso
          apply hh.1
          have hm : a.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hax
          simpa only [he] using hm
        · exact siteConsistent_of_positions_nodup xs hh.2
            a hax b hbx he

theorem same_pass_tiles
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hA : At n root bay s idx i ctx f)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves f.turn)
    (he : f.place a.1 = f.place b.1) :
    a.2 = b.2 := by
  have hc : Tile.Construction.Progress.ColoredOneStep.SiteConsistent (passMoves ctx f) :=
    siteConsistent_of_positions_nodup (passMoves ctx f)
      (Tile.Construction.Arm.Consistent.pass_at_positions_nodup ctx f hA)
  exact hc
    (f.place a.1, a.2) (move_mem_pass hP ha)
    (f.place b.1, b.2) (move_mem_pass hQ hb) he

theorem passNext_of_next
    {ctx ctx' : RunContext} {f f' : NativeFrame}
    (hn : Tile.Construction.Arm.Trajectory.next (ctx, f) = some (ctx', f')) :
    passNext ctx f = some (.outgoing ctx' f') := by
  unfold Tile.Construction.Arm.Trajectory.next at hn
  split at hn
  next c g hp =>
    obtain ⟨hc, hg⟩ := Prod.mk.inj (Option.some.inj hn)
    simpa only [hc, hg] using hp
  next =>
    simp at hn

/-- Reconstruct the private trajectory advancement proof from public source. -/
theorem passNext_at
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : At n root bay s idx i ctx f)
    (hn : passNext ctx f = some (.outgoing ctx' g)) :
    ∃ idx' j, Adv idx i idx' j ∧
      At n root bay s idx' j ctx' g := by
  unfold passNext at hn
  obtain ⟨P, hP, hh⟩ := Option.bind_eq_some_iff.mp hn
  have hc := Tile.Construction.Arm.Passes.pass_context ctx
    (fun run hk => Tile.Construction.Arm.Passes.at_delay hA run hk)
    P (List.mem_of_getLast? hP)
  exact Tile.Construction.Arm.Passes.adv_at hcb
    (by rw [hc]; exact hA) hh

theorem delay_one_hop_disjoint
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    (hseg : segAt bay idx = .dly stage)
    (hA : At n root bay s idx i ctx f)
    (hB : At n root bay s idx j ctx' g)
    (hn : passNext ctx f = some (.outgoing ctx' g)) :
    List.Disjoint (passSites ctx f) (passSites ctx' g) := by
  have hca := hA.2.2.2.2
  have hcb := hB.2.2.2.2
  rw [hseg] at hca hcb
  obtain ⟨run, hc, -⟩ := hca
  obtain ⟨run', hc', -⟩ := hcb
  subst ctx
  subst ctx'
  obtain ⟨hr, hg⟩ :=
    Tile.Construction.Passes.Delay.AdjacentConsistent.delay_next_eq run run' f g hn
  subst run'
  have hgn : g = run.next.frame :=
    hg.trans (Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame run).symm
  clear hg
  subst g
  exact Tile.Construction.Passes.Delay.AdjacentConsistent.adjacent_positions_disjoint
    run f hA hn

/-- The final generation i+2 forces the retained middle pass to be i+1
of this same leg. No DELAY generation is specialized to zero. -/
theorem delay_two_hop_disjoint
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {mid : Tile.Construction.Arm.Trajectory.Pass}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hseg : segAt bay idx = .dly stage)
    (hA : At n root bay s idx i ctx f)
    (hB : At n root bay s idx (i+2) ctx' g)
    (hn : Tile.Construction.Arm.Trajectory.next (ctx, f) = some mid)
    (hn' : Tile.Construction.Arm.Trajectory.next mid = some (ctx', g)) :
    List.Disjoint (passSites ctx f) (passSites ctx' g) := by
  have hca := hA.2.2.2.2
  have hcb' := hB.2.2.2.2
  rw [hseg] at hca hcb'
  obtain ⟨run, hc, -⟩ := hca
  obtain ⟨run2, hc2, -, -, hgen2, -⟩ := hcb'
  subst ctx
  subst ctx'
  rcases mid with ⟨ctx1, f1⟩
  have hp1 := passNext_of_next hn
  have hp2 := passNext_of_next hn'
  obtain ⟨midIdx, k, hs1, hM⟩ := passNext_at hcb hA hp1
  obtain ⟨lastIdx, q, hs2, hE⟩ := passNext_at hcb hM hp2
  have hgenq :=
    (Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run2 g hE).2.1
  have hq : q = i+2 := by omega
  have hmid : midIdx = idx ∧ k = i+1 := by
    rcases hs1 with hs | ⟨hidx, hk⟩
    · exact hs
    · rcases hs2 with ⟨hlast, hqk⟩ | ⟨hlast, hq0⟩ <;> omega
  obtain ⟨hmidIdx, hk⟩ := hmid
  subst midIdx
  subst k
  have hcm := hM.2.2.2.2
  rw [hseg] at hcm
  obtain ⟨run1, hc1, -⟩ := hcm
  subst ctx1
  obtain ⟨hr1, hf1⟩ :=
    Tile.Construction.Passes.Delay.AdjacentConsistent.delay_next_eq run run1 f f1 hp1
  subst run1
  have hf1n : f1 = run.next.frame :=
    hf1.trans (Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame run).symm
  clear hf1
  subst f1
  obtain ⟨hr2, hg⟩ :=
    Tile.Construction.Passes.Delay.AdjacentConsistent.delay_next_eq
      run.next run2 run.next.frame g hp2
  subst run2
  have hgn : g = run.next.next.frame :=
    hg.trans (Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame run.next).symm
  clear hg
  subst g
  exact Tile.Construction.Passes.Delay.AdjacentConsistent.gap_two_positions_disjoint
    run f hA hp1 hp2

/-- Every same-leg branch uses the original coupled pass pair. -/
theorem same_leg_tiles_proof
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (hA : At n root bay s idx i ctx f)
    (hB : At n root bay s idx j ctx' g)
    (hcP : P.context = ctx) (hcQ : Q.context = ctx')
    (hij : i ≤ j)
    (hshort : ShortPair idx i idx j (ctx, f) (ctx', g))
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : f.place a.1 = g.place b.1) :
    a.2 = b.2 := by
  by_cases hsame : j = i
  · have hv : (ctx, f) = (ctx', g) := hshort.1 rfl hsame
    obtain ⟨hc, hf⟩ := Prod.mk.inj hv
    rw [←hc] at hQ
    rw [←hf] at hb he
    exact same_pass_tiles hA hP hQ ha hb he
  · have hA' : At n root bay s idx i P.context f := by
      rw [hcP]
      exact hA
    have hB' : At n root bay s idx j Q.context g := by
      rw [hcQ]
      exact hB
    have hgap :=
      Tile.Construction.Arm.Consistent.at_same_leg_collision_gap hA' hB' ha hb he
    have finish
        (hd : List.Disjoint (passSites ctx f) (passSites ctx' g)) :
        a.2 = b.2 :=
      False.elim (moves_ne_of_pass_disjoint hd hP hQ ha hb he)
    have hsuc
        (hG : Tile.Construction.Arm.Consistent.passGap (segAt bay idx) = 1) :
        j = i+1 := by
      have hh := hgap.2
      rw [hG] at hh
      omega
    have hnext (hj : j = i+1) :
        passNext ctx f = some (.outgoing ctx' g) :=
      passNext_of_next (hshort.2.1 rfl hj)
    cases hseg : segAt bay idx with
    | out =>
        have hcl := hB.2.2.2.2
        rw [hseg] at hcl
        have hj0 : j = 0 := hcl.1
        omega
    | lift =>
        have hj : j = i+1 :=
          hsuc (by simp only [hseg, Tile.Construction.Arm.Consistent.passGap])
        have hB1 : At n root bay s idx (i+1) ctx' g := by
          simpa only [hj] using hB
        exact False.elim
            (Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.lift_adjacent_at_positions_ne
          hseg hA' (by simpa only [hj] using hB') ha hb he)
    | trv stage =>
        have hj : j = i+1 :=
          hsuc (by simp only [hseg, Tile.Construction.Arm.Consistent.passGap])
        have hcl := hB.2.2.2.2
        rw [hseg] at hcl
        have hjV :
            j ≤ Tile.Construction.Travel.Word.stageVal n
              (Tile.Construction.Passes.Fan.StructuralWord.chainId bay) stage := hcl.2.1
        exact finish
          (Tile.Construction.Travel.AdjacentConsistent.adjacent_sameleg_travel_positions_disjoint
            hseg hA (by omega) (hnext hj))
    | dly stage =>
        have hh : j ≤ i+2 := by
          simpa only [hseg, Tile.Construction.Arm.Consistent.passGap] using hgap.2
        have hj : j = i+1 ∨ j = i+2 := by omega
        rcases hj with hj1 | hj2
        · exact finish
            (delay_one_hop_disjoint hseg hA hB (hnext hj1))
        · obtain ⟨mid, hm, hm'⟩ := hshort.2.2 rfl hj2
          have hB2 : At n root bay s idx (i+2) ctx' g := by
            simpa only [hj2] using hB
          exact finish
            (delay_two_hop_disjoint hcb hseg hA hB2 hm hm')
    | tdm stage =>
        have hj : j = i+1 :=
          hsuc (by simp only [hseg, Tile.Construction.Arm.Consistent.passGap])
        have hcl := hB.2.2.2.2
        rw [hseg] at hcl
        obtain ⟨hfr, hj3, p, hk, hw⟩ := hcl
        exact False.elim
            (Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.tdm_adjacent_at_positions_ne
          hseg hA' (by simpa only [hj] using hB') ha hb he)
    | tdn =>
        have hj : j = i+1 :=
          hsuc (by simp only [hseg, Tile.Construction.Arm.Consistent.passGap])
        exact False.elim
            (Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.tdn_adjacent_at_positions_ne
          hseg hA' (by simpa only [hj] using hB') ha hb he)

open Tile.Blocks

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha}
  {x : Position 2} {u : TileType 2 (GluePort code.Label)}

end

end Tile.Construction.Arm.WholeArmConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Arm in
open Tile.Construction.Arm.WholeArmConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind NativeFrame SourcePiece StringMove DelayRun HandoffTarget WordVersion OutExit EntryRef) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wLift0) in
open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len tdnOff) in
open Tile.Construction.Arm.Passes (passPieces passNext Adv liftPieces outPieces) in
open Tile.Construction.Arm.Trajectory (ShortPair OrderedPair) in
theorem solution :
    ∀ {n : Nat} {root : Root} {bay : Fin 3} {s idx i j : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (hA : At n root bay s idx i ctx f)
    (hB : At n root bay s idx j ctx' g)
    (hcP : P.context = ctx) (hcQ : Q.context = ctx')
    (hij : i ≤ j)
    (hshort : ShortPair idx i idx j (ctx, f) (ctx', g))
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : f.place a.1 = g.place b.1),
    a.2 = b.2 :=
  @Tile.Construction.Arm.WholeArmConsistent.same_leg_tiles_proof
end
