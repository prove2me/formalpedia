-- Prove2me | solution 1 for Tile.Construction.Platform.PointwiseUniversalReduction.colored_one_step
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:15:27.039867+00:00
-- url     : https://prove2.me/submissions/85c3ba8a-d9c8-43bb-953c-07d9b81b9b0e

import Definitions.hex_06.hex_c1.Def_Tile_Construction_Platform_Semantics
import Theorems.hex_31.hex_0e.Thm_Tile_Construction_Travel_TrvCodebook_codebook
import Theorems.hex_d5.hex_61.Thm_Tile_Construction_Arm_WholeArmConsistent_pre_siteConsistent
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Theorems.hex_70.hex_a1.Thm_Tile_Construction_Intake_ProspectiveWordCoupling_prospective_chosen_decoded
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_c6.hex_a6.Thm_Tile_Construction_Tower_PreSeedForeignApart_occupant_own
import Theorems.hex_ce.hex_83.Thm_Tile_Construction_Intake_NonseedDelivery_deliveryScript_of_prefix
import Theorems.hex_22.hex_79.Thm_Tile_Construction_Intake_OwnOutgoingPreApart_outgoing_pre_apart
import Theorems.hex_10.hex_79.Thm_Tile_Construction_Select_StationOnPre_selectStation_mem_pre
import Theorems.hex_86.hex_85.Thm_Tile_Construction_Intake_OwnReceiverPreApart_receiver_pre_apart
import Theorems.hex_f7.hex_c0.Thm_Tile_Construction_Dispatch_OffTrunkArm_dispatch_site_mem
import Theorems.hex_9d.hex_a2.Thm_Tile_Construction_Intake_ProductiveOut_outExit_of_bond
import Theorems.hex_28.hex_4f.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_2o
import Theorems.hex_aa.hex_79.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_2e
import Theorems.hex_19.hex_87.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_0o
import Theorems.hex_9d.hex_e1.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_3o
import Theorems.hex_41.hex_cc.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_0e
import Theorems.hex_38.hex_3a.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_3e
import Theorems.hex_a8.hex_17.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_1o
import Theorems.hex_d0.hex_c9.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_1e
import Theorems.hex_57.hex_dc.Thm_Tile_Construction_Select_Output_select_exit_output
import Theorems.hex_ad.hex_2a.Thm_Tile_Construction_Select_ReturnSamePath_return_take_prefix
import Theorems.hex_f3.hex_79.Thm_Tile_Construction_Select_SameTakeOutput_same_take_exit_output_unique
import Theorems.hex_fd.hex_d1.Thm_Tile_Construction_Select_TakeUnique_take_role_eq
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf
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

-- source: Tile.Construction.Progress.FirstMissing
section

set_option autoImplicit false

namespace Tile.Construction.Progress.FirstMissing

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **First-missing rule** (M4 §0.3). Under stock membership, per-entry parents
and compatibility, if some listed tile is not present exactly, the first such
entry is vacant in `X` and attachable there. -/
theorem first_missing_canAttach (S : System d Label) (X : S.State)
    (script : List (Position d × TileType d (GluePort Label)))
    (stock : ∀ a ∈ script, a.2 ∈ S.tileSet)
    (parent : ∀ i : Fin script.length, ParentAt S X.1 script i)
    (compatible : Compatible X.1 script)
    (missing : ∃ a ∈ script, X.1 a.1 ≠ some a.2) :
    ∃ a ∈ script, X.1 a.1 = none ∧ S.CanAttach X a.1 a.2 := by
  classical
  have hex : ∃ n, ∃ h : n < script.length,
      X.1 (script.get ⟨n,h⟩).1 ≠ some (script.get ⟨n,h⟩).2 := by
    obtain ⟨a,ha,hne⟩ := missing
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i.val,i.isLt,hne⟩
  let n := Nat.find hex
  obtain ⟨hn,hmiss⟩ := Nat.find_spec hex
  have hmin : ∀ m < n, ∀ h : m < script.length,
      X.1 (script.get ⟨m,h⟩).1 = some (script.get ⟨m,h⟩).2 := by
    intro m hm h
    by_contra hne
    exact Nat.find_min hex hm ⟨h,hne⟩
  let i : Fin script.length := ⟨n,hn⟩
  have hmem : script.get i ∈ script := List.get_mem script i
  have hvac : X.1 (script.get i).1 = none := by
    rcases compatible _ hmem with h | h
    · exact h
    · exact (hmiss h).elim
  refine ⟨script.get i,hmem,hvac,stock _ hmem,?_⟩
  obtain ⟨e,neighbor,hbond,hsrc⟩ := parent i
  have hnb : X.1 (Position.translate e.step (script.get i).1) = some neighbor := by
    rcases hsrc with ⟨j,hj,hpos,htile⟩ | h
    · rw [← hpos,← htile]
      exact hmin j.val hj j.isLt
    · exact h
  apply enabledAt_of_singleSideSufficient hvac
  refine ⟨e,?_⟩
  unfold contribution
  rw [hnb]
  exact hbond

end Tile.Construction.Progress.FirstMissing



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

end Data

namespace Data

variable (D : Data)

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Transport.RenderFields
section

set_option autoImplicit false

namespace Tile.Construction.Transport.RenderFields

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem RenderedEq.symm {c c' : Content} (h : RenderedEq c c') : RenderedEq c' c := by
  obtain ⟨hn, hd, hcb, hp, ht⟩ := h
  exact ⟨hn.symm, hd.symm, hcb.symm, hp.symm, fun r s h1 h2 => (ht r s h1 (hn ▸ h2)).symm⟩

@[simp] theorem toks_nil : toks [] = [] := rfl

theorem toks_cons (x : Sym) (l : List Sym) : toks (x :: l) = symToks x ++ toks l := by
  simp [toks]

theorem toks_append (l l' : List Sym) : toks (l ++ l') = toks l ++ toks l' := by
  simp [toks, List.flatMap_append]

theorem decode_encF (x : Sym) (l : List Bool) : decode (encF x ++ l) = symToks x ++ decode l := by
  cases x with
  | D x => rfl
  | cnt b a => rfl
  | S st => rfl
  | B st dg => rfl
  | SEG v => rfl
  | flag m em t => cases m <;> rfl
  | P x => rfl
  | E => rfl

theorem decode_bits : ∀ l : List Sym, decode (bits l) = toks l
  | [] => rfl
  | x :: l => by rw [bits_cons, decode_encF, decode_bits l, toks_cons]

/-- Equal bit rows have equal chunk lists. -/
theorem toks_eq_of_bits {l l' : List Sym} (h : bits l = bits l') : toks l = toks l' := by
  rw [← decode_bits l, h, decode_bits]

theorem shape_eq_of_toks {l l' : List Sym} (h : toks l = toks l') : shape l = shape l' := by
  simp only [shape, h]

@[simp] theorem shape_nil : shape [] = [] := rfl

theorem shape_cons (x : Sym) (l : List Sym) :
    shape (x :: l) = (symToks x).map erase ++ shape l := by
  simp [shape, toks_cons]

theorem shape_append (l l' : List Sym) : shape (l ++ l') = shape l ++ shape l' := by
  simp [shape, toks_append]

theorem length_toks (l : List Sym) : (toks l).length = (shape l).length := by
  simp [shape]

theorem shape_cnts : ∀ k : List (Bool × Bool),
    shape (k.map fun x => Sym.cnt x.1 x.2) = pairToks k
  | [] => rfl
  | p :: k => by
      rw [List.map_cons, shape_cons, shape_cnts k]
      rfl

theorem shape_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    shape (cbSyms ss i cb) = cbShape cb
  | _, [] => rfl
  | i, k :: ks => by
      rw [cbSyms, shape_cons, shape_append, shape_cnts, shape_cbSyms ss (i + 1) ks]
      rfl

theorem shape_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    shape (flagSyms L em t i ms) = flagShape ms
  | _, [] => rfl
  | i, m :: ms => by
      rw [flagSyms, shape_cons, shape_flagSyms L em t (i + 1) ms]
      rfl

theorem shape_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) : shape (segSyms c live em t r s) = segShape (c.tab r s) := by
  rw [segSyms, shape_cons, shape_flagSyms]
  rfl

theorem shape_recSyms (c : Content) (mk : Marks) (r : ℕ) :
    shape (recSyms c mk r) = recShape c r := by
  rw [recSyms, shape_cons, segsOf, shape_append, shape_append, shape_append, shape_segSyms,
    shape_segSyms, shape_segSyms, shape_segSyms]
  simp [recShape, symToks, erase]

theorem shape_recsFrom (c : Content) (mk : Marks) : ∀ r k : ℕ,
    shape (recsFrom c mk r k) = recsShape c r k
  | _, 0 => rfl
  | r, k + 1 => by
      rw [recsFrom, shape_append, shape_recSyms, shape_recsFrom c mk (r + 1) k]
      rfl

theorem shape_preSyms (c : Content) (mk : Marks) :
    shape (preSyms c mk) = .D c.dig.1 :: .D c.dig.2 :: (cbShape c.cb ++ [.S false]) := by
  rw [preSyms, shape_append, shape_append, shape_cbSyms]
  rfl

theorem shape_postSyms (c : Content) :
    shape (postSyms c) = .S false :: (c.probe.map Tok.bit ++ [.S false, .E]) := by
  have hp : ∀ l : List Bool, shape (l.map Sym.P) = l.map Tok.bit := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, shape_cons, ih]; rfl
  rw [postSyms, shape_cons, shape_append, hp]
  rfl

/-- **The shape of a render depends on the content only.** -/
theorem shape_render (c : Content) (mk : Marks) : shape (render c mk) = renderShape c := by
  rw [render, shape_append, shape_append, shape_preSyms, shape_cons, shape_recsFrom,
    shape_postSyms]
  simp [renderShape, symToks, erase]

/-- Cancel a run of tokens drawn from one injective family, followed on both sides by a token
outside the family. -/
theorem map_append_cancel {α : Type} (f : α → Tok) (hf : Function.Injective f) (P : Tok → Prop)
    (hP : ∀ a, P (f a)) :
    ∀ (l l' : List α) (Y Y' : List Tok), (∀ t, Y.head? = some t → ¬ P t) →
      (∀ t, Y'.head? = some t → ¬ P t) → l.map f ++ Y = l'.map f ++ Y' → l = l' ∧ Y = Y'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], a :: l', Y, _, hY, _, h => by
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      exact absurd (hP a) (hY (f a) (by simp [h]))
  | a :: l, [], _, Y', _, hY', h => by
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      exact absurd (hP a) (hY' (f a) (by simp [← h]))
  | a :: l, b :: l', Y, Y', hY, hY', h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, h⟩ := h
      obtain ⟨hl, hYY⟩ := map_append_cancel f hf P hP l l' Y Y' hY hY' h
      exact ⟨by rw [hf hab, hl], hYY⟩

theorem pairToks_cancel : ∀ (k k' : List (Bool × Bool)) (Y Y' : List Tok),
    (∀ t, Y.head? = some t → ¬ IsBit t) → (∀ t, Y'.head? = some t → ¬ IsBit t) →
      pairToks k ++ Y = pairToks k' ++ Y' → k = k' ∧ Y = Y'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa [pairToks] using h⟩
  | [], p :: k', Y, _, hY, _, h => by
      simp only [pairToks, List.nil_append, List.cons_append] at h
      exact ((hY (Tok.bit p.1) (by simp [h])) trivial).elim
  | p :: k, [], _, Y', _, hY', h => by
      simp only [pairToks, List.nil_append, List.cons_append] at h
      exact ((hY' (Tok.bit p.1) (by simp [← h])) trivial).elim
  | p :: k, q :: k', Y, Y', hY, hY', h => by
      simp only [pairToks, List.cons_append, List.cons.injEq, Tok.bit.injEq] at h
      obtain ⟨h1, h2, h⟩ := h
      obtain ⟨hk, hYY⟩ := pairToks_cancel k k' Y Y' hY hY' h
      exact ⟨by rw [Prod.ext h1 h2, hk], hYY⟩

theorem head_S_notBit (st : Bool) (Y : List Tok) :
    ∀ t, (Tok.S st :: Y).head? = some t → ¬ IsBit t := by
  intro t ht
  simp only [List.head?_cons, Option.some.injEq] at ht
  subst ht; exact id

/-- `CB` followed by an `S` starts with an `S`. -/
theorem cbShape_append_S (cb : List (List (Bool × Bool))) (Z : List Tok) :
    ∃ Y, cbShape cb ++ (.S false :: Z) = .S false :: Y := by
  cases cb with
  | nil => exact ⟨Z, rfl⟩
  | cons k ks => exact ⟨pairToks k ++ cbShape ks ++ .S false :: Z, by simp [cbShape]⟩

theorem cbShape_cancel : ∀ (cb cb' : List (List (Bool × Bool))) (X X' : List Tok),
    cbShape cb ++ (.S false :: .B false false :: X) = cbShape cb' ++
        (.S false :: .B false false :: X') →
      cb = cb' ∧ X = X'
  | [], [], _, _, h => ⟨rfl, by simpa [cbShape] using h⟩
  | [], k :: ks, X, X', h => by
      exfalso
      simp only [cbShape, List.nil_append, List.cons_append, List.cons.injEq, eq_self_iff_true,
          true_and] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X')
      rw [List.append_assoc, hY] at h
      cases k with
      | nil => simp [pairToks] at h
      | cons p k => simp [pairToks] at h
  | k :: ks, [], X, X', h => by
      exfalso
      simp only [cbShape, List.nil_append, List.cons_append, List.cons.injEq, eq_self_iff_true,
          true_and] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X)
      rw [List.append_assoc, hY] at h
      cases k with
      | nil => simp [pairToks] at h
      | cons p k => simp [pairToks] at h
  | k :: ks, k' :: ks', X, X', h => by
      simp only [cbShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and,
          List.append_assoc] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X)
      obtain ⟨Y', hY'⟩ := cbShape_append_S ks' (.B false false :: X')
      rw [hY, hY'] at h
      obtain ⟨hk, hYY⟩ := pairToks_cancel k k' _ _ (head_S_notBit _ _) (head_S_notBit _ _) h
      rw [← hY, ← hY'] at hYY
      obtain ⟨hks, hX⟩ := cbShape_cancel ks ks' X X' hYY
      exact ⟨by rw [hk, hks], hX⟩

/-- Records followed by an `S` start with a `B` or an `S`, never a flag. -/
theorem recsShape_head (c : Content) (r k : ℕ) (Y : List Tok) :
    ∀ t, (recsShape c r k ++ (.S false :: Y)).head? = some t → ¬ IsF t := by
  intro t ht
  cases k with
  | zero =>
      simp only [recsShape, List.nil_append, List.head?_cons, Option.some.injEq] at ht
      subst ht; exact id
  | succ k =>
      simp only [recsShape, recShape, List.cons_append, List.head?_cons, Option.some.injEq] at ht
      subst ht; exact id

theorem flagShape_cancel (ms ms' : List Mark) (Y Y' : List Tok)
    (hY : ∀ t, Y.head? = some t → ¬ IsF t) (hY' : ∀ t, Y'.head? = some t → ¬ IsF t)
    (h : flagShape ms ++ Y = flagShape ms' ++ Y') : ms = ms' ∧ Y = Y' :=
  map_append_cancel (fun m => Tok.F m false false)
    (fun a b hab => by simpa using hab) IsF (fun _ => trivial) ms ms' Y Y' hY hY' h

theorem segShape_cancel (ms ms' : List Mark) (Y Y' : List Tok)
    (hY : ∀ t, Y.head? = some t → ¬ IsF t) (hY' : ∀ t, Y'.head? = some t → ¬ IsF t)
    (h : segShape ms ++ Y = segShape ms' ++ Y') : ms = ms' ∧ Y = Y' := by
  simp only [segShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and] at h
  exact flagShape_cancel ms ms' Y Y' hY hY' h

theorem segShape_head (ms : List Mark) (Y : List Tok) :
    ∀ t, (segShape ms ++ Y).head? = some t → ¬ IsF t := by
  intro t ht
  simp only [segShape, List.cons_append, List.head?_cons, Option.some.injEq] at ht
  subst ht; exact id

theorem recsShape_cancel {c c' : Content} : ∀ (r k k' : ℕ) (Y Y' : List Tok),
    recsShape c r k ++ (.S false :: Y) = recsShape c' r k' ++ (.S false :: Y') →
      k = k' ∧ (∀ i s, r ≤ i → i < r + k → c.tab i s = c'.tab i s) ∧ Y = Y'
  | _, 0, 0, _, _, h => ⟨rfl, fun _ _ h1 h2 => by omega, by simpa [recsShape] using h⟩
  | _, 0, k' + 1, _, _, h => by simp [recsShape, recShape] at h
  | _, k + 1, 0, _, _, h => by simp [recsShape, recShape] at h
  | r, k + 1, k' + 1, Y, Y', h => by
      simp only [recsShape, recShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and,
        List.append_assoc] at h
      obtain ⟨h0, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h1, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h2, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h3, h⟩ := segShape_cancel _ _ _ _ (recsShape_head _ _ _ _)
        (recsShape_head _ _ _ _) h
      obtain ⟨hk, ht, hY⟩ := recsShape_cancel (r + 1) k k' Y Y' h
      refine ⟨by rw [hk], fun i s hi1 hi2 => ?_, hY⟩
      rcases Nat.lt_or_ge r i with hri | hri
      · exact ht i s (by omega) (by omega)
      · obtain rfl : i = r := by omega
        fin_cases s
        · exact h0
        · exact h1
        · exact h2
        · exact h3

/-- **RenderFields** (`docs/r5-transport-proof.md` §1.7): the bit row of a render determines the
rendered fields of its content, in particular the record count. -/
theorem render_fields_injective (c c' : Content) (mk mk' : Marks)
    (h : bits (render c mk) = bits (render c' mk')) : RenderedEq c c' := by
  have hs := shape_eq_of_toks (toks_eq_of_bits h)
  rw [shape_render, shape_render] at hs
  simp only [renderShape, List.cons.injEq, Tok.D.injEq] at hs
  obtain ⟨hd1, hd2, hs⟩ := hs
  obtain ⟨hcb, hs⟩ := cbShape_cancel _ _ _ _ hs
  obtain ⟨hn, ht, hs⟩ := recsShape_cancel 1 c.n c'.n _ _ hs
  obtain ⟨hp, -⟩ := map_append_cancel Tok.bit (fun a b hab => by simpa using hab) IsBit
    (fun _ => trivial) c.probe c'.probe _ _ (head_S_notBit _ _) (head_S_notBit _ _) hs
  exact ⟨hn, Prod.ext hd1 hd2, hcb, hp, fun r s h1 h2 => ht r s h1 (by omega)⟩

/-- Split a token equation at pieces of equal shape. -/
theorem toks_split {A B A' B' : List Sym} (h : toks (A ++ B) = toks (A' ++ B'))
    (hs : shape A = shape A') : toks A = toks A' ∧ toks B = toks B' := by
  rw [toks_append, toks_append] at h
  exact List.append_inj h (by rw [length_toks, length_toks, hs])

theorem recsFrom_add (c : Content) (mk : Marks) : ∀ (r a b : ℕ),
    recsFrom c mk r (a + b) = recsFrom c mk r a ++ recsFrom c mk (r + a) b
  | r, 0, b => by simp [recsFrom]
  | r, a + 1, b => by
      rw [show a + 1 + b = (a + b) + 1 by omega, recsFrom_succ, recsFrom_succ,
        recsFrom_add c mk (r + 1) a b, List.append_assoc, show r + 1 + a = r + (a + 1) by omega]

/-- Equal chunk lists of one record under two mark sets give equal chunk lists of each segment. -/
theorem segToks_of_recToks (c : Content) (mk mk' : Marks) (r : ℕ)
    (h : toks (recSyms c mk r) = toks (recSyms c mk' r)) (s : Fin 4) :
    toks (segSyms c mk.live mk.em mk.t r s) = toks (segSyms c mk'.live mk'.em mk'.t r s) := by
  simp only [recSyms, segsOf, toks_cons, List.append_assoc] at h
  have h := (List.append_inj h rfl).2
  have e : ∀ s : Fin 4, shape (segSyms c mk.live mk.em mk.t r s) =
      shape (segSyms c mk'.live mk'.em mk'.t r s) := fun s => by
    rw [shape_segSyms, shape_segSyms]
  obtain ⟨h0, h⟩ := toks_split h (e 0)
  obtain ⟨h1, h⟩ := toks_split h (e 1)
  obtain ⟨h2, h3⟩ := toks_split h (e 2)
  fin_cases s
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- In the LIVE segment, a T mark at ordinal `j` is seen at the same ordinal under the other
marks. -/
theorem flag_t_of_toks {em em' t' : Option ℕ} {L' : Bool} {j : ℕ} :
    ∀ (i : ℕ) (ms : List Mark),
      toks (flagSyms true em (some j) i ms) = toks (flagSyms L' em' t' i ms) →
        i ≤ j → j < i + ms.length → L' = true ∧ t' = some j
  | _, [], _, h1, h2 => by simp at h2; omega
  | i, m :: ms, h, h1, h2 => by
      rw [flagSyms, flagSyms, toks_cons, toks_cons] at h
      obtain ⟨hh, h⟩ := List.append_inj h rfl
      simp only [symToks] at hh
      injection hh with hh _
      injection hh with _ _ ht
      rcases Nat.lt_or_ge i j with hij | hij
      · exact flag_t_of_toks (i + 1) ms h (by omega) (by simp at h2; omega)
      · obtain rfl : i = j := by omega
        have e : (L' && decide (t' = some i)) = true := by simpa using ht.symm
        simpa using e

/-- **RenderMarks, general marks.** If `mk` has LIVE at a real record `lv` and T at an ordinal
of that segment, any `mk'` with the same bit row of the same content has the same LIVE and T. -/
theorem live_t_of_bits {c : Content} {mk mk' : Marks} {lv : ℕ × Fin 4} {j : ℕ}
    (h : bits (render c mk) = bits (render c mk')) (hl : mk.live = some lv) (ht : mk.t = some j)
    (h1 : 1 ≤ lv.1) (h2 : lv.1 ≤ c.n) (h3 : j < (c.tab lv.1 lv.2).length) :
    mk'.live = some lv ∧ mk'.t = some j := by
  have h := toks_eq_of_bits h
  have hsplit : ∀ m : Marks, render c m = (preSyms c m ++ (Sym.B (decide (m.bstar = some 0))
      (decide (m.bdag = some 0)) :: recsFrom c m 1 (lv.1 - 1))) ++
      (recSyms c m lv.1 ++ (recsFrom c m (lv.1 + 1) (c.n - lv.1) ++ postSyms c)) := by
    intro m
    have e : recsFrom c m 1 c.n = recsFrom c m 1 (lv.1 - 1) ++
        (recSyms c m lv.1 ++ recsFrom c m (lv.1 + 1) (c.n - lv.1)) := by
      have := recsFrom_add c m 1 (lv.1 - 1) ((c.n - lv.1) + 1)
      rw [show lv.1 - 1 + ((c.n - lv.1) + 1) = c.n by omega,
        show 1 + (lv.1 - 1) = lv.1 by omega, recsFrom_succ] at this
      exact this
    rw [render, e]
    simp only [List.append_assoc, List.cons_append]
  rw [hsplit, hsplit] at h
  have hA : shape (preSyms c mk ++ (Sym.B (decide (mk.bstar = some 0))
      (decide (mk.bdag = some 0)) :: recsFrom c mk 1 (lv.1 - 1))) =
      shape (preSyms c mk' ++ (Sym.B (decide (mk'.bstar = some 0))
      (decide (mk'.bdag = some 0)) :: recsFrom c mk' 1 (lv.1 - 1))) := by
    rw [shape_append, shape_append, shape_preSyms, shape_preSyms, shape_cons, shape_cons,
      shape_recsFrom, shape_recsFrom]
    rfl
  obtain ⟨-, h⟩ := toks_split h hA
  obtain ⟨h, -⟩ := toks_split h (by rw [shape_recSyms, shape_recSyms])
  have hseg := segToks_of_recToks c mk mk' lv.1 h lv.2
  rw [segSyms, segSyms, toks_cons, toks_cons] at hseg
  obtain ⟨hh, hseg⟩ := List.append_inj hseg rfl
  simp only [symToks] at hh
  injection hh with hh _
  injection hh with hlv
  have e1 : decide (mk.live = some (lv.1, lv.2)) = true := by simp [hl]
  have hlv' : mk'.live = some lv := by
    rw [hlv] at e1
    simpa using e1
  refine ⟨hlv', ?_⟩
  rw [ht, decide_eq_true (by simp [hl] : mk.live = some (lv.1, lv.2))] at hseg
  exact (flag_t_of_toks 0 _ hseg (Nat.zero_le _) (by omega)).2

/-- **RenderMarks** (`docs/r5-transport-proof.md` §1.7): equal bit rows of two `stage … 0`
renders, with the first side's LIVE record and T ordinal in range, have the same LIVE position and
T ordinal. -/
theorem render_stage_marks {c c' : Content} {lv lv' : ℕ × Fin 4} {j j' : ℕ}
    (h : bits (render c (stage lv j c.n 0)) = bits (render c' (stage lv' j' c'.n 0)))
    (h1 : 1 ≤ lv.1) (h2 : lv.1 ≤ c.n) (h3 : j < (c.tab lv.1 lv.2).length) :
    lv = lv' ∧ j = j' := by
  have hc := render_fields_injective _ _ _ _ h
  rw [← render_congr hc] at h
  have hst : ∀ (l : ℕ × Fin 4) (i m : ℕ), stage l i m 0 =
      ⟨none, some 0, none, some l, some 0, some i⟩ := by
    intro l i m
    simp [stage, cursorMarks]
  obtain ⟨hl, ht⟩ := live_t_of_bits h (by rw [hst]) (by rw [hst]) h1 h2 h3
  rw [hst] at hl ht
  exact ⟨(Option.some.inj hl).symm, (Option.some.inj ht).symm⟩

end Tile.Construction.Transport.RenderFields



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

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Passes.Out.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

end Tile.Construction.Passes.Out.PrefixEffect

namespace Tile.Construction.Passes.Out.PrefixEffect.SameMachine

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

variable {D D' : Data}

end Tile.Construction.Passes.Out.PrefixEffect.SameMachine

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

theorem activeRun_append (D : Data) :
    ∀ (l₁ l₂ : List Bool) (s : Nat), ActiveRun D s (l₁ ++ l₂) ↔
      ActiveRun D s l₁ ∧ ActiveRun D (D.tableScan s (lift l₁)).1 l₂
  | [], l₂, s => by simp [ActiveRun, Data.tableScan]
  | b :: l₁, l₂, s => by
    simp only [List.cons_append, ActiveRun, lift_cons, Data.tableScan,
      activeRun_append D l₁ l₂, and_assoc]

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Generic

end Tile.Construction.Passes.Out.PrefixEffect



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

-- source: Tile.Construction.Passes.Out.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.Word

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData OutExit WordVersion SourcePiece)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem outTable_fact (side : Fin 4) (odd : Bool) : OutPrefixEffectFact (outTable side odd) := by
  fin_cases side <;> cases odd
  exacts [Tile.Construction.Passes.Out.PrefixEffectBF.fact_0e,
      Tile.Construction.Passes.Out.PrefixEffectBF.fact_0o,
      Tile.Construction.Passes.Out.PrefixEffectBF.fact_1e,
    Tile.Construction.Passes.Out.PrefixEffectBF.fact_1o,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_2e,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_2o,
    Tile.Construction.Passes.Out.PrefixEffectBF.fact_3e,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_3o]

theorem outTable_start (side : Fin 4) (odd : Bool) : (outTable side odd).outStart = 1 := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_machine (side : Fin 4) (odd : Bool) :
    SameMachine (cbpData side odd) (outTable side odd).base.data := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

/-- The deterministic scan of a carried word is active from `H.out`. -/
theorem word_active (side : Fin 4) (odd : Bool) (c : Content) (hc : Framed c) (mk : Marks)
    (hs : mk.sstar = none) :
    ActiveRun (outTable side odd).base.data 1 (true :: bits (render c mk)) := by
  have h := (outTable_fact side odd).word_active c hc mk hs
  rw [outTable_start] at h
  exact h

end Tile.Construction.Passes.Out.Word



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

-- source: Tile.Construction.Select.ExitTake
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

open Tile.Construction.Take.PrimeRecognition (evenCode)

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

end Tile.Construction.Select.ExitTake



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

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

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

-- source: Tile.Construction.Progress.ColoredOneStep
section

set_option autoImplicit false

namespace Tile.Construction.Progress.ColoredOneStep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Progress.FiniteEnvelope Tile.Construction.Platform.Semantics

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

section Generic

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem newSites_finite (S : System d Label) {A B : S.State} (h : S.FiniteProduces A B) :
    (NewSites A.1 B.1).Finite := by
  change Relation.ReflTransGen S.OneStep A B at h
  induction h with
  | refl => exact Set.finite_empty.subset (fun p hp => hp.1 hp.2)
  | @tail M B _ hstep ih =>
    obtain ⟨q,tile,-,-,hB⟩ := hstep
    refine (ih.insert q).subset ?_
    intro p ⟨hp,hA⟩
    by_cases hpq : p = q
    · exact Or.inl hpq
    · right
      refine ⟨?_,hA⟩
      rw [hB,Configuration.place_of_ne _ _ hpq] at hp
      exact hp

theorem omega_base_le (S : System d Label) {G : S.State} (run : S.OmegaSequence G) :
    ∀ n, Configuration.IsSubconfiguration G.1 (run.state n).1
  | 0 => by rw [run.start]; exact Configuration.isSubconfiguration_refl _
  | n+1 => (omega_base_le S run n).trans ((run.step n).isSubconfiguration S)

theorem omega_newSites (S : System d Label) {G : S.State} (run : S.OmegaSequence G) :
    ∀ n, (NewSites G.1 (run.state n).1).Finite ∧ (NewSites G.1 (run.state n).1).ncard = n
  | 0 => by
    have h : NewSites G.1 (run.state 0).1 = ∅ := by
      ext p
      simp only [NewSites, run.start, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro h1 h2
      exact h1 h2
    rw [h]
    exact ⟨Set.finite_empty,Set.ncard_empty _⟩
  | n+1 => by
    obtain ⟨hfin,hcard⟩ := omega_newSites S run n
    obtain ⟨q,tile,-,hfree,hB⟩ := run.step n
    have hGq : G.1 q = none := by
      rcases hg : G.1 q with _ | τ
      · rfl
      · have := omega_base_le S run n q τ hg
        rw [hfree] at this
        cases this
    have heq : NewSites G.1 (run.state (n+1)).1 = insert q (NewSites G.1 (run.state n).1) := by
      ext p
      simp only [NewSites, Set.mem_setOf_eq, Set.mem_insert_iff]
      by_cases hpq : p = q
      · subst hpq
        simp only [hB,Configuration.place_same,ne_eq,reduceCtorEq,not_false_eq_true,true_and,
          true_or,hGq]
      · rw [hB,Configuration.place_of_ne _ _ hpq]
        simp only [hpq,false_or]
    have hnot : q ∉ NewSites G.1 (run.state n).1 := fun h => h.1 hfree
    rw [heq]
    exact ⟨hfin.insert q,by rw [Set.ncard_insert_of_notMem hnot hfin,hcard]⟩

/-- **Lemma A.** A production `G ⇒ C` with `C ⇒ Z` and a finite `G ⇒ Z` is finite. -/
theorem finiteProduces_of_between (S : System d Label) {G C Z : S.State}
    (hGC : S.Produces G C) (hCZ : S.Produces C Z) (hGZ : S.FiniteProduces G Z) :
    S.FiniteProduces G C := by
  rcases hGC with h | ⟨run,hrun⟩
  · exact h
  · exfalso
    have hZfin := newSites_finite S hGZ
    have hCZ' := hCZ.isSubconfiguration S
    have hle : ∀ n, n ≤ (NewSites G.1 Z.1).ncard := by
      intro n
      obtain ⟨-,hcard⟩ := omega_newSites S run n
      rw [← hcard]
      apply Set.ncard_le_ncard _ hZfin
      intro p ⟨hp,hG⟩
      refine ⟨?_,hG⟩
      rcases hs : (run.state n).1 p with _ | τ
      · exact (hp hs).elim
      · have hC : C.1 p = some τ := by
          rw [← hrun,System.OmegaSequence.limitState_val]
          exact run.stage_le_limitRaw S n p τ hs
        rw [hCZ' p τ hC]
        exact Option.some_ne_none τ
    have := hle ((NewSites G.1 Z.1).ncard+1)
    omega

theorem parentAt_mono (S : System d Label) {X Y : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration X Y)
    {script : List (Position d × TileType d (GluePort Label))} {i : Fin script.length}
    (h : Tile.Construction.Progress.FirstMissing.ParentAt S X script i) :
        Tile.Construction.Progress.FirstMissing.ParentAt S Y script i := by
  obtain ⟨e,nb,hb,hsrc⟩ := h
  refine ⟨e,nb,hb,?_⟩
  rcases hsrc with h | h
  · exact Or.inl h
  · exact Or.inr (hsub _ _ h)

theorem countP_lt {α : Type*} (p q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, q a = true → p a = true) →
      (∃ a ∈ l, p a = true ∧ q a = false) → l.countP q < l.countP p
  | [], _, ⟨a,ha,_⟩ => absurd ha List.not_mem_nil
  | b :: l, himp, ⟨a,ha,hpa,hqa⟩ => by
    have himp' : ∀ x ∈ l, q x = true → p x = true :=
      fun x hx => himp x (List.mem_cons_of_mem _ hx)
    have hle : l.countP q ≤ l.countP p := List.countP_mono_left himp'
    rw [List.countP_cons,List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [hpa,hqa]
      simp only [if_true,Bool.false_eq_true,if_false]
      omega
    · have ih := countP_lt p q l himp' ⟨a,ha',hpa,hqa⟩
      by_cases hqb : q b = true
      · rw [hqb,himp b List.mem_cons_self hqb]
        simp only [if_true]
        omega
      · simp only [hqb,Bool.false_eq_true,if_false]
        split <;> omega

/-- **Lemma B.** A compatible, site-consistent script of installed tiles whose
entries have parents (earlier in the script or present) is realized by a finite
production that places every entry and changes only script sites. -/
theorem realize_script (S : System d Label) (X : S.State)
    (script : List (Position d × TileType d (GluePort Label)))
    (stock : ∀ a ∈ script, a.2 ∈ S.tileSet)
    (parent : ∀ i : Fin script.length, Tile.Construction.Progress.FirstMissing.ParentAt S X.1 script
        i)
    (compatible : Tile.Construction.Progress.FirstMissing.Compatible X.1 script)
    (consistent : SiteConsistent script) :
    ∃ Z : S.State, S.FiniteProduces X Z ∧ Configuration.IsSubconfiguration X.1 Z.1 ∧
      (∀ a ∈ script, Z.1 a.1 = some a.2) ∧ (∀ p, Z.1 p ≠ X.1 p → ∃ a ∈ script, a.1 = p) := by
  classical
  let miss : S.State → Nat := fun Y => script.countP fun a => decide (Y.1 a.1 ≠ some a.2)
  suffices H : ∀ (k : Nat) (Y : S.State), miss Y ≤ k →
      (∀ i : Fin script.length, Tile.Construction.Progress.FirstMissing.ParentAt S Y.1 script i) →
      Tile.Construction.Progress.FirstMissing.Compatible Y.1 script →
      ∃ Z : S.State, S.FiniteProduces Y Z ∧ Configuration.IsSubconfiguration Y.1 Z.1 ∧
        (∀ a ∈ script, Z.1 a.1 = some a.2) ∧ (∀ p, Z.1 p ≠ Y.1 p → ∃ a ∈ script, a.1 = p) from
    H _ X le_rfl parent compatible
  intro k
  induction k with
  | zero =>
    intro Y hk hpar hcomp
    refine ⟨Y,Relation.ReflTransGen.refl,Configuration.isSubconfiguration_refl _,?_,
      fun p h => (h rfl).elim⟩
    intro a ha
    have h0 : miss Y = 0 := Nat.le_zero.mp hk
    have := List.countP_eq_zero.mp h0 a ha
    simpa using this
  | succ k ih =>
    intro Y hk hpar hcomp
    by_cases hmiss : ∃ a ∈ script, Y.1 a.1 ≠ some a.2
    · obtain ⟨a,ha,hvac,hcan⟩ :=
        Tile.Construction.Progress.FirstMissing.first_missing_canAttach S Y script stock hpar hcomp
            hmiss
      let Y' := S.attachState Y a.1 a.2 hcan
      have hY' : Y'.1 = Y.1.place a.1 a.2 := S.attachState_val Y a.1 a.2 hcan
      have hstep : S.OneStep Y Y' := S.canAttach_oneStep Y a.1 a.2 hcan
      have hsub : Configuration.IsSubconfiguration Y.1 Y'.1 := hstep.isSubconfiguration S
      have hcomp' : Tile.Construction.Progress.FirstMissing.Compatible Y'.1 script := by
        intro b hb
        by_cases hba : b.1 = a.1
        · right
          rw [hY',hba,Configuration.place_same,consistent a ha b hb hba.symm]
        · rw [hY',Configuration.place_of_ne _ _ hba]
          exact hcomp b hb
      have hlt : miss Y' < miss Y := by
        apply countP_lt
        · intro b _ hb
          simp only [decide_eq_true_eq] at hb ⊢
          intro hYb
          exact hb (hsub _ _ hYb)
        · refine ⟨a,ha,?_,?_⟩
          · simp only [decide_eq_true_eq]
            rw [hvac]
            simp
          · simp only [decide_eq_false_iff_not, not_not]
            rw [hY',Configuration.place_same]
      obtain ⟨Z,hYZ,hsubZ,hall,hchg⟩ := ih Y' (by omega)
        (fun i => parentAt_mono S hsub (hpar i)) hcomp'
      refine ⟨Z,Relation.ReflTransGen.head hstep hYZ,hsub.trans hsubZ,hall,?_⟩
      intro p hp
      by_cases hp' : Z.1 p = Y'.1 p
      · refine ⟨a,ha,?_⟩
        by_contra hne
        apply hp
        rw [hp',hY',Configuration.place_of_ne _ _ (Ne.symm hne)]
      · exact hchg p hp'
    · simp only [not_exists, not_and, not_not] at hmiss
      exact ⟨Y,Relation.ReflTransGen.refl,Configuration.isSubconfiguration_refl _,hmiss,
        fun p h => (h rfl).elim⟩

end Generic

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **Lemma C.** If `Z ⊇ G` changes only cells of `B(x) ∪ B(y)`, `x` is decoded,
`x ≠ y`, and `Z` decodes `y` to `t`, then `Z` represents `ρ(G).place y t`. -/
theorem represented_after_script {G Z : RawAssembly 3 (GluePort String)}
    {alpha : RawAssembly 2 (GluePort code.Label)} {x y : Position 2}
    {u t : TileType 2 (GluePort code.Label)}
    (hdecG : (representation code hcode hseed).represented
        Tile.Construction.Encoding.GridLayout.slice G = alpha)
    (hxy : x ≠ y) (hx : alpha x = some u)
    (hsub : Configuration.IsSubconfiguration G Z)
    (hnew : ∀ p, Z p ≠ G p → InCube code x p ∨ InCube code y p)
    (hy : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        Z y = some t) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice Z =
        alpha.place y t := by
  funext q
  by_cases hqy : q = y
  · subst hqy
    rw [Configuration.place_same]
    exact hy
  rw [Configuration.place_of_ne _ _ hqy]
  by_cases hqx : q = x
  · subst hqx
    have hG : (representation code hcode hseed).represented
        Tile.Construction.Encoding.GridLayout.slice G q = some u := by
      rw [hdecG]; exact hx
    rw [Blocks.Representation.represented_mono _ _ hsub q u hG,hx]
  · rw [← hdecG,Blocks.Representation.represented_apply,Blocks.Representation.represented_apply]
    congr 1
    apply Blocks.extract_eq_of_eq_on_cells
    intro p hp
    have hblock := (Blocks.mem_cells_iff _ _ _).mp hp
    by_contra hne
    have hinj := Tile.Construction.Encoding.GridLayout.slice.project_embed.injective
    rcases hnew p hne with h | h
    · exact hqx (hinj (hblock.symm.trans h))
    · exact hqy (hinj (hblock.symm.trans h))

/-- §1.4: `Step` from the finite lift and HSE. -/
theorem colored_one_step_of (lift : FiniteDecodeLift code hcode hseed)
    (hse : CertifiedSteps.HSE (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed)) :
    CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) := by
  intro source alpha beta hprod hstep certificate
  obtain ⟨Z,hfin,hdec⟩ := lift hprod hstep certificate
  obtain ⟨core⟩ := hse hprod certificate (Or.inl (Relation.ReflTransGen.single hstep))
    (Or.inl hfin) hdec
  exact ⟨⟨core.core,core.coreCertificate,
    finiteProduces_of_between _ core.before core.after hfin,core.preserves⟩⟩

/-- §2.4: the finite lift from the colored script, at temperature one. -/
theorem finiteDecodeLift_of (h1 : code.temperature = 1)
    (hcol : ColoredScript code hcode hseed) : FiniteDecodeLift code hcode hseed := by
  intro source alpha beta _hprod hstep cert
  obtain ⟨y,t,ht,hfree,hbeta⟩ := hstep
  have hstr : (code.system hcode).temperature ≤
      attachmentStrength (code.system hcode).glue.interactionLaw alpha.1 y t := by
    apply (stable_place_iff_attachmentStrength alpha.2.2.2 alpha.2.2.1.nonempty hfree).mp
    rw [← hbeta]
    exact beta.2.2.2
  have hen : EnabledAt 1 (code.system hcode).glue.interactionLaw alpha.1 y t := by
    refine ⟨hfree,?_⟩
    rw [CanonicalTargetCode.system_temperature,h1] at hstr
    exact hstr
  obtain ⟨-,e,hside⟩ := (enabledAt_one_iff _ _ _ _).mp hen
  unfold SupportingSide contribution at hside
  rcases hxval : alpha.1 (Position.translate e.step y) with _ | u
  · rw [hxval] at hside
    exact (Nat.lt_irrefl 0 hside).elim
  rw [hxval] at hside
  obtain ⟨script,hstock,hpar,hcomp,hcons,hin,hdecy⟩ :=
    hcol source alpha cert y e u t hfree hxval ht hside
  have hstock' : ∀ a ∈ script, a.2 ∈ (simulator code hcode hseed).tileSet := by
    intro a ha
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact hstock a ha
  obtain ⟨Z,hfin,hsub,hall,hchg⟩ :=
    realize_script (simulator code hcode hseed) source script hstock' hpar hcomp hcons
  refine ⟨Z,hfin,?_⟩
  have hxy : Position.translate e.step y ≠ y := by
    intro h
    rw [h] at hxval
    rw [hfree] at hxval
    cases hxval
  rw [hbeta]
  apply represented_after_script cert.decode_eq hxy hxval hsub
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := hchg p hp
    exact hin a ha
  · exact hdecy Z.1 hsub hall

/-- **The ledger field `colored_one_step`**
(`Tile.Construction.Platform.PointwiseUniversalReduction.lean` lines 130–145) from its single
residual `ColoredScript`. -/
theorem colored_one_step_field
    (hcolored : ∀ (certificate :
        Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ColoredScript code hcode hseed) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      RelativeExtension code hcode hseed →
      CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) →
      CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) := by
  intro certificate valid hprefix hheader hkeys hclosures hresidue hlft htrv code hcode h1 hseed
    _ hse
  exact colored_one_step_of
    (finiteDecodeLift_of h1
      (hcolored certificate valid hprefix hheader hkeys hclosures hresidue hlft htrv
        code hcode h1 hseed)) hse

end

end Tile.Construction.Progress.ColoredOneStep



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

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior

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

-- source: Tile.Construction.Select.Output
section

set_option autoImplicit false

namespace Tile.Construction.Select.Output

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.ExitTake

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord (Sym SState selectStep scanO)

open Tile.Construction.Passes.Out.CarriedWord (flagSyms segSyms recSyms recsFrom render preSyms postSyms segsOf selInMarks)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **RootCanon.** A dispatch root whose word is the live exit output of SELECT on the seed-counter
input `rowWord dig (seedCB n) (seedProbe n) p s` renders like `codeContent dig (seedCB n)
(seedProbe n)`, has LIVE `(p, s)`, and its chosen record is the exit's T ordinal. -/
theorem rootContent_of_output (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s)
    (hρ : ρ.word.bits = exit.output) :
    Tile.Construction.Transport.RenderFields.RenderedEq ρ.content
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) ∧
      ρ.live = (p, s) ∧
      exit.output = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
              (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) ρ.chosen.val code.tiles.length
            0)) := by
  have hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) :=
    Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  obtain ⟨j, hj, hout⟩ := select_exit_output code hcode exit hodd dig _ _ p s hp hfr hw
  have h := ρ.word_eq
  rw [hρ, hout] at h
  have h' := List.cons.inj h |>.2
  have hc := Tile.Construction.Transport.RenderFields.render_fields_injective _ _ _ _ h'
  obtain ⟨hlv, hjc⟩ := Tile.Construction.Transport.RenderFields.render_stage_marks h' hp.1 hp.2 hj
  refine ⟨hc.symm, hlv.symm, ?_⟩
  rw [hout, hjc]

end Tile.Construction.Select.Output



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

-- source: Tile.Construction.Intake.DeliveryScript
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Progress.FiniteEnvelope Tile.Construction.Platform.Semantics

open Tile.Construction.Progress.ColoredOneStep Tile.Construction.Progress.CaseNoHead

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

section Generic

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end Generic

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- M3: the whole list is a colored script. -/
theorem coloredScript_of_delivery (h : DeliveryScript code hcode hseed) :
    ColoredScript code hcode hseed := by
  intro G alpha cert y e u t hy hx ht hbond
  obtain ⟨w⟩ := h G alpha cert y e u t hy hx ht hbond
  refine ⟨(w.pre ++ [headEntry code.tiles.length y w.side]) ++ w.rest,w.stock,w.parent,
    w.compatible,w.consistent,?_,w.decodes⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact w.pre_cube a ha
    · rw [List.mem_singleton.mp ha]
      exact Or.inr w.head_cube
  · exact Or.inr (w.rest_cube a ha)

/-- The ledger field `colored_one_step` from the shared `DeliveryScript`. -/
theorem colored_one_step_of_delivery
    (hdelivery : ∀ (certificate :
        Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      DeliveryScript code hcode hseed) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      RelativeExtension code hcode hseed →
      CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) →
      CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) :=
  colored_one_step_field fun certificate valid hprefix hheader hkeys hclosures hresidue hlft htrv
    code hcode h1 hseed =>
      coloredScript_of_delivery
        (hdelivery certificate valid hprefix hheader hkeys hclosures hresidue hlft htrv
          code hcode h1 hseed)

end

end Tile.Construction.Intake.DeliveryScript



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

theorem outputPath_unique {D : Tile.Construction.Select.Select.Data} (hW : D.WF) :
    ∀ {s : Nat} {input out : List Bool} {t : Nat}, OutputPath D s input out t →
      ∀ {out' : List Bool} {t' : Nat}, OutputPath D s input out' t' → out = out' → t = t' := by
  intro s input out t h
  induction h with
  | nil s => intro out' t' h' _; cases h'; rfl
  | cons s b bs out t r hr hs hb hk h ih =>
    intro out' t' h' hout
    cases h' with
    | cons _ _ _ out₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst heq
      exact ih h₂ (List.cons.inj hout).2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem cbpData_even {side : Fin 4} {odd : Bool} (h : odd = false) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd =
        Tile.Construction.Family.Select.evenData side := by
  rw [h]; rfl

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

/-- A proper ancestor is strictly earlier. -/
theorem rank_lt_of_anc_ne {a b : history.NonseedOccurrence} (h : Anc raw a b) (hne : a ≠ b) :
    history.rank a < history.rank b := by
  rcases h.cases_tail with heq | ⟨c, hac, hcb⟩
  · exact absurd heq.symm hne
  · exact lt_of_le_of_lt (anc_rank_le hac) (parentOf_rank_lt hcb)

end

end Tile.Construction.Transport.SenderCommit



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

theorem canonical_n {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) :
    ρ.content.n = code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.1

theorem canonical_cb {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode
    ρ) :
    ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.2.2.1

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

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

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

-- source: Tile.Construction.Labels.SenderOutputs
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SenderOutputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.SourceAncestry Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Transport.SenderPrime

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

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`outgoing_O`** (output (iv)): every registered outgoing occurrence carries the root-indexed
chain invariant of the root of a registered dispatch ancestor. -/
theorem outgoing_O (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hreg : (ancestry.registration child).source = .outgoing x) :
    ∃ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
        (φ : history.NonseedOccurrence)
      (φd : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
      (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ child ∧
      history.rank φ < history.rank child ∧ F.O ρ bay x := by
  have hinv := inv_all F ancestry child
  rw [hreg] at hinv
  obtain ⟨ρ, bay, φ, φd, hφ, hroot, hanc, hO⟩ := hinv
  refine ⟨ρ, bay, φ, φd, hφ, hroot, hanc, ?_, hO⟩
  apply rank_lt_of_anc_ne hanc
  intro h
  rw [h, hreg] at hφ
  cases hφ

end

end Tile.Construction.Labels.SenderOutputs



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

/-- Keep the actual registered dispatch witness when extracting an outgoing
chain root. An arbitrary root satisfying O_at is not substituted for it. -/
theorem registered_outgoing_dispatch (child : history.NonseedOccurrence)
    (x : Occurrence) (hreg : (ancestry.registration child).source=.outgoing x) :
    ∃ (src : history.NonseedOccurrence) (dispatch : Dispatch.Occurrence) (bay : Fin 3),
      (ancestry.registration src).source=.dispatch dispatch ∧
      Tile.Construction.Invariant.SourceAncestry.Anc raw src child ∧
          history.rank src<history.rank child ∧
      Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed dispatch.source.root bay
          x := by
  obtain ⟨ρ,bay,src,dispatch,hsrc,hroot,hanc,hlt,hO⟩ :=
      Tile.Construction.Labels.SenderOutputs.outgoing_O
    (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed) ancestry child x hreg
  obtain ⟨b,hbay,hO,hout⟩ := hO
  refine ⟨src,dispatch,b,hsrc,hanc,hlt,?_⟩
  rw [hroot]
  exact hO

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

open Tile.Construction.Labels.ForeignIntakeCoupling in
#print axioms registered_outgoing_dispatch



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

-- source: Tile.Construction.Dispatch.OriginalDispatchProgram
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.OriginalDispatchProgram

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

/-- The existing authenticated SELECT and receiver-claim ancestry fixes the
actual original physical dispatch program at the prospective sender. -/
theorem registered_prospective_original_program
    (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence)
    (d : Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source = .dispatch d)
    (howner : d.source.root.word.sender = sel.root.word.sender) :
    d.source.root.word.bits = sel.root.word.bits ∧
    d.source.root.side = sel.root.side ∧
    d.source.root.parity = sel.root.parity ∧
    d.source.root.frame = sel.root.frame := by
  let ρ : Dispatch.Root := d.source.root

  -- The *registered* root retains a real selected station, last return,
  -- same-word binding, and full root-output equality.
  have hbind :
      SelectedRootBinding cert.ancestry.registration src ρ :=
    cert.ancestry.selected_root src d hreg
  obtain ⟨chosenOcc, terminalOcc, aRole, aFinal, lastChoice,
      hselected, hselectedEarlier, hterminalEarlier,
      hselectReg, hreturnReg, htakeA,
      hroleFinal, htakePrefixA, houtputA, hextra, hlast,
      hroleSender, hroleSide, hrest⟩ := hbind
  rcases hrest with
    ⟨hroleParity, hroleFrame, hfinalSide, hfinalParity, hfinalFrame⟩

  -- The registered SELECT role and the observed prospective TAKE each
  -- descend from an actual C'/D' and a registered claim in this history.
  obtain ⟨cdA, ctxA, idxA, hancA, hcdA, hwordA, hsideA,
      hoddA, hframeA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry
      chosenOcc aRole (some ρ.selected) hselectReg
  obtain ⟨claimA, hclaimAncA, hclaimA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry
      cdA ctxA (.cd idxA) hcdA trivial

  obtain ⟨cdP, ctxP, idxP, hancP, hcdP, hwordP, hsideP,
      hoddP, hframeP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry
      sel.take sel.role sel.choice sel.take_reg
  obtain ⟨claimP, hclaimAncP, hclaimP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry
      cdP ctxP (.cd idxP) hcdP trivial

  have hsenderA : ctxA.receiver = ρ.word.sender := by
    calc
      ctxA.receiver = ctxA.selectWord.sender := rfl
      _ = aRole.word.sender :=
        (congrArg WordVersion.sender hwordA).symm
      _ = ρ.word.sender := hroleSender

  have hsenderP : ctxP.receiver = sel.root.word.sender := by
    calc
      ctxP.receiver = ctxP.selectWord.sender := rfl
      _ = sel.role.word.sender :=
        (congrArg WordVersion.sender hwordP).symm
      _ = sel.context.receiver := by
        rw [sel.word_eq]
        rfl
      _ = x := sel.receiver_eq
      _ = sel.root.word.sender := sel.root_sender.symm

  have hctx : ctxA = ctxP :=
    Tile.Construction.Intake.ProspectiveWordCoupling.claim_context_unique_any
      cert.ancestry hclaimA hclaimP
      (hsenderA.trans (howner.trans hsenderP.symm))

  -- The original input, before SELECT writes any marks, is now fixed.
  have hactualInputWord : aFinal.word = sel.role.word := by
    calc
      aFinal.word = aRole.word := hroleFinal.symm
      _ = ctxA.selectWord := hwordA
      _ = ctxP.selectWord :=
        congrArg ReceiverContext.selectWord hctx
      _ = sel.role.word := hwordP.symm
  have hactualInput :
      aFinal.word.bits =
        Tile.Construction.Select.Payload.rowWord code hcode sel.dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
          sel.p sel.s := by
    rw [hactualInputWord]
    exact sel.input

  have hactualEven : aFinal.odd = false := by
    calc
      aFinal.odd = ρ.parity := hfinalParity
      _ = aRole.odd := hroleParity.symm
      _ = false := hoddA

  -- Physical frame/side/parity are those of the unique receiver context.
  have hside : ρ.side = sel.root.side := by
    calc
      ρ.side = aRole.side := hroleSide.symm
      _ = ctxA.selectSide := hsideA
      _ = ctxP.selectSide :=
        congrArg ReceiverContext.selectSide hctx
      _ = sel.role.side := hsideP.symm
      _ = sel.root.side := sel.root_side.symm

  have hparity : ρ.parity = sel.root.parity := by
    calc
      ρ.parity = aRole.odd := hroleParity.symm
      _ = false := hoddA
      _ = sel.role.odd := sel.even.symm
      _ = sel.root.parity := sel.root_parity.symm

  have hframe : ρ.frame = sel.root.frame := by
    calc
      ρ.frame = aRole.frame := hroleFrame.symm
      _ = ctxA.selectFrame hcode hseed := hframeA
      _ = ctxP.selectFrame hcode hseed :=
        congrArg (fun c : ReceiverContext code =>
          c.selectFrame hcode hseed) hctx
      _ = sel.role.frame := hframeP.symm
      _ = sel.root.frame := sel.root_frame.symm

  -- Existing source-side decoded-value theorem for the prospective TAKE.
  obtain ⟨hpP, hdecP⟩ :=
    Tile.Construction.Intake.ProspectiveWordCoupling.prospective_chosen_decoded cert sel

  -- Existing sender invariant at this *same actual* registered occurrence.
  have hinv :=
    Tile.Construction.Transport.SenderPrime.inv_all
      (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
      cert.ancestry src
  rw [hreg] at hinv
  change Tile.Construction.Transport.SenderPrime.DispatchInv cert.raw src ρ at hinv
  obtain ⟨hanchoredA, hcanonicalA, a, ha, hchosenNumber,
      b, hb, w, hbacked⟩ := hinv
  have hdecA := w.represented_eq
  rw [cert.decode_eq, hb, howner, sel.root_sender] at hdecA
  have hrecEq :
      Tile.Construction.Select.CarriedWordSelection.recTile code a ha =
        Tile.Construction.Select.CarriedWordSelection.recTile code
          (sel.root.chosen.val + 1) hpP :=
    Option.some.inj (hdecA.symm.trans hdecP)
  have hrecord :
      a = sel.root.chosen.val + 1 :=
    Tile.Construction.Labels.ForeignIntakeCoupling.recTile_injective
      (hcode := hcode) a (sel.root.chosen.val + 1)
      ha hpP hrecEq
  have hchosen :
      ρ.chosen.val = sel.root.chosen.val := by
    omega

  -- The root-content/output consumer preserves the ORIGINAL codeContent
  -- (including the digits, seed counters and probe) and the chosen mark.
  -- No final wFin or spent word appears anywhere in these expressions.
  let full (j : Nat) : List Bool :=
    true :: Tile.Construction.Select.SiteIndex.bits
      (Tile.Construction.Passes.Out.CarriedWord.render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode sel.dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Passes.Out.CarriedWord.stage (sel.p, sel.s) j code.tiles.length 0))

  have hfullA : aFinal.exit.output = full ρ.chosen.val :=
    (Tile.Construction.Select.Output.rootContent_of_output
      code hcode ρ aFinal.exit hactualEven
      sel.dig sel.p sel.s sel.hp hactualInput houtputA).2.2

  have hfullP : sel.exit.output = full sel.root.chosen.val :=
    (Tile.Construction.Select.Output.rootContent_of_output
      code hcode sel.root sel.exit sel.even
      sel.dig sel.p sel.s sel.hp sel.input sel.root_word).2.2

  have hbits : ρ.word.bits = sel.root.word.bits := by
    calc
      ρ.word.bits = aFinal.exit.output := houtputA
      _ = full ρ.chosen.val := hfullA
      _ = full sel.root.chosen.val := congrArg full hchosen
      _ = sel.exit.output := hfullP.symm
      _ = sel.root.word.bits := sel.root_word.symm

  exact ⟨hbits, hside, hparity, hframe⟩

end

end Tile.Construction.Dispatch.OriginalDispatchProgram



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

/-- An `At` context of the OUT leg is pass `0` of leg `0`. -/
theorem at_out {ctx : RunContext} (hA : At n ρ bay s idx i ctx f) (hseg : segAt bay idx = .out) :
    idx = 0 ∧ i = 0 := by
  have hcl := hA.2.2.2.2
  rw [hseg] at hcl
  exact ⟨(Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hA.1 hseg).1, hcl.1⟩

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

/-- TRAVEL: the route key of an `At` pass is live (W4). -/
theorem trv_live (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {j : ℕ}
    (hidx : idx < len bay)
    (hseg : segAt bay idx = .trv j) (hiV : i ≤ stageVal n (chainId bay) j) :
    ∃ key, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState
      (.travel (modeAt (stageVal n (chainId bay) j) i)) (wTrv n ρ bay j i)) = some (.live key) := by
  obtain ⟨hj, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg
  have hcb' : (cK ρ bay).cb = Tile.Construction.Seed.MacroSeedWord.seedCB n := by rw [cK_cb, hcb]
  rcases Nat.lt_or_ge i (stageVal n (chainId bay) j) with hq | hq
  · exact ⟨_, (Tile.Construction.Travel.Word.travel_step (cK ρ bay) (mk0 ρ bay) n (chainId bay) j i
      hj hq).2⟩
  · obtain rfl : i = stageVal n (chainId bay) j := le_antisymm hiV hq
    obtain ⟨-, hnext⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv n bay hidx hseg
    rcases hnext with ⟨hj1, hpk⟩ | ⟨hjl, -, pk, hpk, htdn, -⟩
    · rcases hpk with ⟨hpk, -⟩ | ⟨hpk, -⟩ | ⟨hpk, -⟩ <;>
        exact ⟨_, (Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n (chainId bay)
            j hj1 _
          hpk rfl).2⟩
    · exact ⟨_, (Tile.Construction.Travel.Word.travel_last (cK ρ bay) (mk0 ρ bay) n (chainId bay) j
        hcb' hjl pk
        hpk htdn).2⟩

/-- DELAY: the last piece of a bounded generation hands off to an outgoing context. -/
theorem delayEnd_last (run : DelayRun) (hstop : Tile.Construction.Passes.Delay.Generation.Stoppable
    run.original.bits)
    (hG : run.generation ≤ Tile.Construction.Passes.Delay.Generation.lastGeneration
        run.original.bits) (f : NativeFrame) :
    ∃ P, (delayEnd run).getLast? = some P ∧ ∃ ctx' f', P.handoff f = some (.outgoing ctx' f') := by
  have hkey := Tile.Construction.Passes.Delay.Generation.run_key_eq run
  rcases Nat.lt_or_eq_of_le hG with hlt | heq
  · obtain ⟨ph, hk | ⟨b, f0, hk⟩⟩ :=
      (Tile.Construction.Passes.Delay.Word.stage_stop _ hstop.1 hstop.2).1 _ hlt
    · rw [← hkey] at hk
      unfold delayEnd
      split
      next ph' h' => exact ⟨_, rfl, _, _, rfl⟩
      next ph' b' f' fin h' => rw [hk] at h'; cases h'
      next h' => rw [hk] at h'; cases h'
    · rw [← hkey] at hk
      have hc : Tile.Construction.Passes.Delay.West.continuing run.key = true := by rw [hk]; rfl
      unfold delayEnd
      split
      next ph' h' => rw [hk] at h'; cases h'
      next ph' b' f' fin h' =>
        rw [dif_pos hc]
        exact ⟨_, rfl, _, _, rfl⟩
      next h' => rw [hk] at h'; cases h'
  · have hk := Tile.Construction.Passes.Delay.Generation.key_last run hstop heq
    have hc : ¬ Tile.Construction.Passes.Delay.West.continuing run.key = true := by
      rw [hk]; simp [Tile.Construction.Passes.Delay.West.continuing]
    unfold delayEnd
    split
    next ph' h' => rw [hk] at h'; cases h'
    next ph' b' f' fin h' =>
      rw [dif_neg hc]
      refine ⟨.delayNew run ⟨ph', b', f', fin, h'⟩, rfl, ?_⟩
      simp only [SourcePiece.handoff]
      split
      next => exact ⟨_, _, rfl⟩
      next hne => exact (hne _ _ _ hk).elim
    next h' => rw [hk] at h'; cases h'

theorem travelReceiver_outgoing (w : WordVersion) (p :
    Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (frame : NativeFrame) :
    ∃ ctx' f', travelReceiver w p key frame = .outgoing ctx' f' := by
  unfold travelReceiver
  split <;> exact ⟨_, _, rfl⟩

/-- **The last piece of an `At` pass**: its handoff is outgoing, or it is `tdnRoute 11`. -/
theorem pass_last (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {ctx : RunContext}
    (hA : At n ρ bay s idx i ctx f) (hout : segAt bay idx = .out → OutLive ctx) :
    ∃ P, (passPieces ctx).getLast? = some P ∧
      ((∃ ctx' f', P.handoff f = some (.outgoing ctx' f')) ∨
        (segAt bay idx = .tdn ∧ tdnOff bay + i = 11 ∧
          ∃ w p, P = .tdnRoute w ⟨11, by omega⟩ p)) := by
  have hA' := hA
  obtain ⟨hidx, -, hlen, -, hcl⟩ := hA
  obtain ⟨w, k⟩ := ctx
  cases hseg : segAt bay idx with
  | out =>
      have hex := hout hseg
      rw [hseg] at hcl
      obtain ⟨-, -, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      have hex' := hex _ _ rfl
      refine ⟨.bterm w ρ.side (!ρ.fanParity) (Classical.choice hex'), ?_, Or.inl ⟨_, _, rfl⟩⟩
      simp only [passPieces, outPieces, dif_pos hex', List.getLast?_append, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.some_or]
  | lift =>
      rw [hseg] at hcl
      obtain ⟨-, hcases⟩ := hcl
      rcases hcases with ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩ |
          ⟨rfl, ⟨p, hkind⟩, hbits⟩ <;> simp only at hkind hbits <;> subst hkind
      · have hk := lift1Key (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
        have hex : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
            (Engine.finalState .lift1 w.bits) = some key := by
          rw [hbits]; exact ⟨_, hk⟩
        refine ⟨.lift1 w p hex.choose hex.choose_spec, ?_, Or.inl ⟨_, _, rfl⟩⟩
        simp only [passPieces, liftPieces, dif_pos hex, List.getLast?_singleton]
      · exact ⟨.copy w p 0 false, rfl, Or.inl ⟨_, _, rfl⟩⟩
      · exact ⟨.copy w p 1 false, rfl, Or.inl ⟨_, _, rfl⟩⟩
  | trv j =>
      rw [hseg] at hcl
      obtain ⟨-, hiV, ⟨p, hkind⟩, hbits⟩ := hcl
      simp only at hkind hbits
      subst hkind
      have hlive : ∃ key, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState
          (.travel (modeAt (stageVal n (chainId bay) j) i)) w.bits) = some (.live key) := by
        rw [hbits]; exact trv_live hcb hidx hseg hiV
      refine ⟨.travelRoute w p _ hlive.choose hlive.choose_spec, ?_, Or.inl ?_⟩
      · simp only [passPieces, travelPieces, dif_pos hlive, List.getLast?_append,
          List.getLast?_singleton, Option.some_or]
      · obtain ⟨c', f'', hr⟩ := travelReceiver_outgoing
          (w.write (SourcePiece.travelRoute w p _ hlive.choose hlive.choose_spec).output) p
          hlive.choose (f.shift (Tile.Checker.TreeStock.pos 0 17 0))
        exact ⟨c', f'', by show some (travelReceiver _ _ _ _) = _; rw [hr]⟩
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, -, -, -, -, hw, hG⟩ := hcl
      simp only [RunContext.mk.injEq] at hctx
      obtain ⟨rfl, rfl⟩ := hctx
      have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
        rw [hw]; exact stoppable_of_render _ _
      obtain ⟨P, hP, hh⟩ := delayEnd_last run hstop hG f
      refine ⟨P, ?_, Or.inl hh⟩
      simp only [passPieces, delayPieces, List.getLast?_append, hP, Option.some_or]
  | tdm j =>
      rw [hseg] at hcl
      obtain ⟨-, h3, p, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      refine ⟨.tdmRoute w ⟨i, h3⟩ false p, ?_, Or.inl ?_⟩
      · simp only [passPieces, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      · simp only [SourcePiece.handoff]
        split <;> exact ⟨_, _, rfl⟩
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨-, hoff, p, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      refine ⟨.tdnRoute w ⟨tdnOff bay + i, hoff⟩ p, ?_, ?_⟩
      · simp only [passPieces, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      · by_cases h11 : tdnOff bay + i < 11
        · left
          simp only [SourcePiece.handoff]
          rw [dif_pos h11]
          exact ⟨_, _, rfl⟩
        · right
          refine ⟨rfl, by omega, w, p, ?_⟩
          have : (⟨tdnOff bay + i, hoff⟩ : Fin 12) = ⟨11, by omega⟩ := Fin.ext (by simp only; omega)
          rw [this]

/-- The list sum bounds every entry. -/
theorem getD_le_sum : ∀ (l : List ℕ) (k : ℕ), l.getD k 0 ≤ l.sum
  | [], _ => by simp
  | a :: l, 0 => by simp
  | a :: l, k + 1 => by
      simp only [List.getD_cons_succ, List.sum_cons]
      have := getD_le_sum l k
      omega

/-- Every `At` pass index is below `passBound`. -/
theorem at_lt {ctx : RunContext} (hA : At n ρ bay s idx i ctx f) : i < passBound n := by
  obtain ⟨hidx, -, hlen, -, hcl⟩ := hA
  unfold passBound
  cases hseg : segAt bay idx with
  | out => rw [hseg] at hcl; rw [hcl.1]; omega
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  | trv j =>
      rw [hseg] at hcl
      have hiV := hcl.2.1
      have : stageVal n (chainId bay) j ≤ (Tile.Construction.Seed.MacroSeedWord.seedCounters
          n).sum :=
        getD_le_sum _ _
      omega
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, -, -, hg, -, -, hG⟩ := hcl
      have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
        rw [hctx] at hlen
        change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
            run.generation).length = _ at hlen
        rwa [Tile.Construction.Passes.Delay.Word.stageRow_length] at hlen
      have : Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits =
          Tile.Construction.Passes.Delay.Transducer.phasePass
              (Tile.Construction.Model.Scale.wordLengthR5 n - 1) := by
        unfold Tile.Construction.Passes.Delay.Generation.lastGeneration; rw [holen]
      omega
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, -⟩ := hcl; omega
  | tdn => rw [hseg] at hcl; obtain ⟨-, h3, -⟩ := hcl; omega

theorem armFrom_go (k : ℕ) {ctx ctx' : RunContext} {f f' : NativeFrame} {P : SourcePiece}
    (hP : (passPieces ctx).getLast? = some P) (hh : P.handoff f = some (.outgoing ctx' f')) :
    armFrom (k + 1) ctx f = (passPieces ctx).map (fun P => (P, f)) ++ armFrom k ctx' f' := by
  have hnext : passNext ctx f = some (.outgoing ctx' f') := by
    unfold passNext; rw [hP]; exact hh
  rw [armFrom, hnext]

end Pass

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **The OUT entry**: the arm's first pass is pass `0` of leg `0` of the bay's chain. -/
theorem out_at {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef) :
    ∃ s, ρ.frame.turn.val = s % 4 ∧
      At code.tiles.length ρ bay s 0 0 (outCtx ρ bay fork) (ρ.bayFrame bay) := by
  obtain ⟨s, hs⟩ := Tile.Construction.Passes.Out.OutgoingFrames.bayFrame_eq ha hc bay
  have hturn : ρ.frame.turn.val = s % 4 := by
    have := congrArg (fun f : NativeFrame => f.turn.val) hs
    simp only [legFrame, Tile.Construction.Passes.Out.OutgoingFrames.bayLeg, Nat.zero_add] at this
    exact this
  refine ⟨s, hturn, ?_⟩
  refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, rfl, ?_, ?_, ?_⟩
  · show (ρ.bayWord bay fork).bits.length = _
    rw [bayWord_length, Tile.Construction.Dispatch.Cube.anchored_length ha,
        Tile.Construction.Model.PayloadScale.r5C_add_two]
  · rw [phi_zero]; simp [runBit, oddB, outCtx]
  · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero]
    refine ⟨rfl, ?_, rfl, Tile.Construction.Transport.BayWord.bayWord_bits ρ bay _⟩
    rw [hs]
    unfold fr; rw [legAt_zero]; rfl

end Root

end Tile.Construction.Arm.Passes



end

end

-- source: Tile.Construction.Dispatch.RootPhysicalFields
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.RootPhysicalFields

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

theorem original_bits_recover (a b : Root)
    (hw : a.word.bits = b.word.bits) :
    Tile.Construction.Transport.RenderFields.RenderedEq a.content b.content ∧
      a.live = b.live ∧ a.chosen.val = b.chosen.val := by
  have hbits :
      Tile.Construction.Select.SiteIndex.bits
          (Tile.Construction.Passes.Out.CarriedWord.render a.content
            (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n 0)) =
      Tile.Construction.Select.SiteIndex.bits
          (Tile.Construction.Passes.Out.CarriedWord.render b.content
            (Tile.Construction.Passes.Out.CarriedWord.stage b.live b.chosen.val b.content.n 0)) :=
    (List.cons.inj (a.word_eq.symm.trans (hw.trans b.word_eq))).2
  have hcontent : Tile.Construction.Transport.RenderFields.RenderedEq a.content b.content :=
    Tile.Construction.Transport.RenderFields.render_fields_injective _ _ _ _ hbits
  have hlen :
      (a.content.tab a.live.1 a.live.2).length = a.content.n :=
    a.wellFormed a.live.1 a.live.2 a.firstLive a.lastLive
  have hchosen :
      a.chosen.val < (a.content.tab a.live.1 a.live.2).length := by
    rw [hlen]
    exact a.chosen.isLt
  obtain ⟨hlive, hj⟩ :=
    Tile.Construction.Transport.RenderFields.render_stage_marks hbits
      a.firstLive a.lastLive hchosen
  exact ⟨hcontent, hlive, hj⟩

/-- The reusable main theorem. Only four fields of the original Root
    are hypotheses. All other equalities are source consequences. -/
theorem physicalProgramEq_of_original
    (a b : Root)
    (hw : a.word.bits = b.word.bits)
    (hs : a.side = b.side)
    (hp : a.parity = b.parity)
    (hf : a.frame = b.frame) :
    PhysicalProgramEq a b := by
  obtain ⟨hc, hl, hj⟩ := original_bits_recover a b hw
  have hn : a.content.n = b.content.n := hc.1

  have hraw : ∀ k : Nat, a.rawPhaseWord k = b.rawPhaseWord k := by
    intro k
    have hr :
        Tile.Construction.Passes.Out.CarriedWord.render a.content
            (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n k) =
        Tile.Construction.Passes.Out.CarriedWord.render b.content
            (Tile.Construction.Passes.Out.CarriedWord.stage b.live b.chosen.val b.content.n k) := by
      calc
        _ = Tile.Construction.Passes.Out.CarriedWord.render b.content
            (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n k) :=
          Tile.Construction.Transport.RenderFields.render_congr hc _
        _ = _ := by rw [hl, hj, hn]
    change
      true :: Tile.Construction.Select.SiteIndex.bits
        (Tile.Construction.Passes.Out.CarriedWord.render a.content
          (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n k)) =
      true :: Tile.Construction.Select.SiteIndex.bits
        (Tile.Construction.Passes.Out.CarriedWord.render b.content
          (Tile.Construction.Passes.Out.CarriedWord.stage b.live b.chosen.val b.content.n k))
    exact congrArg (fun x => true :: Tile.Construction.Select.SiteIndex.bits x) hr

  have hff : a.fupFirstFrame = b.fupFirstFrame := by
    simp only [Root.fupFirstFrame, hf, hn]
  have hfp : a.fupFirstParity = b.fupFirstParity := by
    simp only [Root.fupFirstParity, hp, hn]
  have hfanBits : a.fanWord.bits = b.fanWord.bits := by
    change a.rawPhaseWord (a.content.n + 1) =
      b.rawPhaseWord (b.content.n + 1)
    rw [hn]
    exact hraw _
  have hfanFrame : a.fanFrame = b.fanFrame := by
    simp only [Root.fanFrame, hff]

  refine {
    contentRendered := hc
    live := hl
    chosenVal := hj
    count := hn
    rawPhase := hraw
    phaseWordBits := ?_
    phaseStart := ?_
    phaseKey := ?_
    phaseFrame := ?_
    phaseParity := ?_
    fupWordBits := ?_
    fupFirstFrame := hff
    fupFrame := ?_
    fupFirstParity := hfp
    fupParity := ?_
    fanWordBits := hfanBits
    fanFrame := hfanFrame
    fanParity := ?_
    fanStateAt := ?_
    fanFinalState := ?_
    bayWordBits := ?_
    bayFrame := ?_
  }
  · intro k
    change a.rawPhaseWord k = b.rawPhaseWord k
    exact hraw k
  · intro k
    have hargs : (a.side,a.parity,a.chosen.val) = (b.side,b.parity,b.chosen.val) :=
      Prod.ext hs (Prod.ext hp hj)
    exact congrArg (fun q : Fin 4 × Bool × Nat =>
      ((Tile.Construction.Align.Chain.phaseT q.1 q.2.1 k).phaseStart q.2.2 k).val) hargs
  · intro k
    simp only [Root.phaseKey, hj, hn]
  · intro k
    simp only [Root.phaseFrame, hf]
  · intro k
    simp only [Root.phaseParity, hp]
  · intro k
    change a.rawPhaseWord (a.content.n + 1) =
      b.rawPhaseWord (b.content.n + 1)
    rw [hn]
    exact hraw _
  · intro k
    change a.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 k.val) =
      b.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 k.val)
    rw [hff]
  · intro k
    simp only [Root.fupParity, hfp]
  · simp only [Root.fanParity, hfp]
  · intro k
    simp only [Root.fanStateAt, hfanBits]
  · simp only [Root.fanFinalState, hfanBits]
  · intro bay fa fb
    change
      ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
          Tile.Construction.Passes.Fan.StructuralWord.fanInit
        a.fanWord.bits).1.map (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay)) =
      ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
          Tile.Construction.Passes.Fan.StructuralWord.fanInit
        b.fanWord.bits).1.map (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay))
    rw [hfanBits]
  · intro bay
    change a.fanFrame.shift
        (Tile.Checker.TreeStock.pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay)) =
      b.fanFrame.shift
        (Tile.Checker.TreeStock.pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay))
    rw [hfanFrame]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

theorem registered_prospective_physical_program
    (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence)
    (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source = .dispatch d)
    (howner : d.source.root.word.sender = sel.root.word.sender) :
    PhysicalProgramEq d.source.root sel.root := by
  obtain ⟨hw, hs, hp, hf⟩ :=
    Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program
      cert sel src d hreg howner
  exact physicalProgramEq_of_original _ _ hw hs hp hf

end Tile.Construction.Dispatch.RootPhysicalFields



end

-- source: Tile.Construction.Select.ReturnSamePath
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnSamePath

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Invariant.ParentPresent

open Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section History

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- A registered SELECT return descends from a registered final station with the same
word, side, parity, frame, exit column and written prefix. -/
theorem return_station_frame (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole) (choice : EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      ∃ (fin : history.NonseedOccurrence) (r : SelectStationRole) (c : Option EntryRef),
        (ancestry.registration fin).source = .selectStation r c ∧
        r.word = role.word ∧ r.side = role.side ∧ r.odd = role.odd ∧ r.frame = role.frame ∧
        r.column.val = role.exit.column.val ∧
        r.trace.writtenPrefix = role.exit.trace.writtenPrefix := by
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
    | selectReset before _ _ edge =>
        obtain ⟨hw, hs, ho, hf, hcol, -, -, hwp, -⟩ := edge
        exact ⟨parent, before, _, hps, hw, hs, ho, hf, hcol, hwp⟩
    | selectReturn before _ _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hcol, -, -, -, hwp, -⟩ := edge
        obtain ⟨fin, r, c, hreg, hw', hs', ho', hf', hcol', hwp'⟩ :=
          ih _ hlt parent rfl before choice hps
        exact ⟨fin, r, c, hreg, hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf,
          hcol'.trans hcol, hwp'.trans hwp⟩

end History

/-- Two exits of one word/side/parity with the same final row and key have the same
extra and keyed-return moves. -/
theorem exit_moves_eq {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (e₁ e₂ : CbpExit word side odd start) (hcol : e₁.column.val = e₂.column.val)
    (hrow : e₁.trace.row = e₂.trace.row) (hkey : e₁.key = e₂.key) :
    e₁.extraMoves = e₂.extraMoves ∧ e₁.returnMoves = e₂.returnMoves := by
  unfold CbpExit.extraMoves CbpExit.returnMoves
  rw [hcol, hrow, hkey]
  exact ⟨rfl, rfl⟩

theorem keyId_injective : Function.Injective keyId := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [keyId] at h)

/-- Two exits of an even SELECT word with the same output have the same final row and key. -/
theorem exit_row_key_eq {word : WordVersion} {side : Fin 4} {odd : Bool}
    (hodd : odd = false) (e₁ e₂ : CbpExit word side odd 3) (hout : e₁.output = e₂.output) :
    e₁.column.val = e₂.column.val ∧ e₁.trace.row = e₂.trace.row ∧ e₁.key = e₂.key := by
  have hW : (cbpData side odd).WF := by
    rw [Tile.Construction.Return.Take.cbpData_even hodd]; exact
        Tile.Construction.Select.ExitTake.evenData_wf side
  have hc1 := e₁.final
  have hc2 := e₂.final
  have hcol : e₁.column.val = e₂.column.val := by omega
  have hcolF : e₁.column = e₂.column := Fin.ext hcol
  have hl1 := Tile.Construction.Select.Tail.prefix_length e₁
  have hl2 := Tile.Construction.Select.Tail.prefix_length e₂
  have hsplit := List.append_inj hout (by rw [hl1, hl2])
  have hwp : e₁.trace.writtenPrefix = e₂.trace.writtenPrefix := hsplit.1
  have hbp : e₁.trace.row.bp = e₂.trace.row.bp := List.singleton_inj.mp hsplit.2
  have hp2 : OutputPath (cbpData side odd) 3 (word.bits.take e₁.column.val)
      e₂.trace.writtenPrefix e₂.trace.state := by
    have h := e₂.trace.path
    rw [← hcol] at h
    exact h
  have hst : e₁.trace.state = e₂.trace.state :=
    Tile.Construction.Return.Take.outputPath_unique hW e₁.trace.path hp2 hwp
  have hb : e₁.trace.row.b = e₂.trace.row.b := by
    rw [e₁.trace.read_eq, e₂.trace.read_eq]
    simp only [hcolF]
  have hrow : e₂.trace.row = e₁.trace.row :=
    Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop e₁.trace.row e₂.trace.row
      e₁.trace.row_mem e₂.trace.row_mem
      (by rw [e₁.trace.source_eq, e₂.trace.source_eq, hst]) hb.symm hbp.symm
  refine ⟨hcol, hrow.symm, keyId_injective ?_⟩
  have k1 := e₁.live
  have k2 := e₂.live
  rw [hrow] at k2
  exact k2.symm.trans k1 |>.symm

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **Same-path identity for SELECT returns.** Every registered SELECT return of the
selection's sender is a move of the selection's SELECT continuation. -/
theorem return_mem_selectContinuation (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {rr : SelectReturnRole} {ch : EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectReturn rr ch)
    (hsender : rr.word.sender = x) :
    (rr.position, rr.tile) ∈ Tile.Construction.Intake.DeliveryMoves.selectContinuation sel := by
  -- the same receiver context, hence the same word, side, parity and frame
  obtain ⟨fin, rf, cf, hfin, hwf, hsf, hof, hff, -, -⟩ :=
    return_station_frame cert.ancestry o rr ch hreg
  obtain ⟨cdA, ctxA, idxA, -, hcdA, hwordA, hsideA, hoddA, hframeA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry fin rf cf hfin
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
      _ = rf.word.sender := (congrArg WordVersion.sender hwordA).symm
      _ = rr.word.sender := by rw [hwf]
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
  have hword : rr.word = sel.role.word := hwf.symm.trans (hwordA.trans hwordP.symm)
  have hside : rr.side = sel.role.side := hsf.symm.trans (hsideA.trans hsideP.symm)
  have hodd : rr.odd = false := hof.symm.trans hoddA
  have hframe : rr.frame = sel.role.frame := hff.symm.trans (hframeA.trans hframeP.symm)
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
      rr.word.bits sel.p sel.s := by rw [hword]; exact hEncP
  -- the TAKE passed by the return is the selection's TAKE
  obtain ⟨a, sr, c, hsr, htk, hsro, hsrw, hpreA⟩ :=
    return_take_prefix cert.ancestry o rr ch hreg hodd _ sel.p sel.s hEncA
  obtain ⟨hsrrole, -⟩ := Tile.Construction.Select.TakeUnique.take_role_eq cert sel hsr htk hsro
    (by rw [hsrw]; exact hsender)
  subst hsrrole
  -- transport the return to the selection's word, side and parity
  obtain ⟨w, sd, od, fr, fe, ex, extra, idx⟩ := rr
  simp only at hword hside hodd hframe hsrw hpreA ⊢
  subst hword
  subst hside
  have hodd' : od = sel.role.odd := hodd.trans sel.even.symm
  subst hodd'
  subst hframe
  have hout : ex.output = sel.exit.output :=
    Tile.Construction.Select.SameTakeOutput.same_take_exit_output_unique code hcode sel.role
        sel.even sel.is_take
      _ sel.p sel.s hEncP ex sel.exit hpreA sel.exit_prefix
  obtain ⟨hcol, hrow, hkey⟩ := exit_row_key_eq sel.even ex sel.exit hout
  obtain ⟨hextra, hreturn⟩ := exit_moves_eq ex sel.exit hcol hrow hkey
  -- the move is a placed extra or keyed-return move of `sel.exit`
  have hmem : (SelectReturnRole.mk sel.role.word sel.role.side sel.role.odd sel.role.frame fe ex
        extra idx).localMove ∈ (if extra then sel.exit.extraMoves else sel.exit.returnMoves) := by
    unfold SelectReturnRole.localMove SelectReturnRole.moves
    rw [← hextra, ← hreturn]
    exact List.get_mem _ _
  unfold Tile.Construction.Intake.DeliveryMoves.selectContinuation
  simp only [List.mem_append]
  have hplace : (SelectReturnRole.mk sel.role.word sel.role.side sel.role.odd sel.role.frame fe ex
        extra idx).position = sel.role.frame.place
        (SelectReturnRole.mk sel.role.word sel.role.side sel.role.odd sel.role.frame fe ex
          extra idx).localMove.1 := rfl
  rw [hplace]
  cases extra with
  | true =>
      left; right
      exact List.mem_map.mpr ⟨_, by simpa using hmem, rfl⟩
  | false =>
      right
      exact List.mem_map.mpr ⟨_, by simpa using hmem, rfl⟩

/-- The same membership in the whole delivery prefix. -/
theorem return_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {rr : SelectReturnRole} {ch : EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectReturn rr ch)
    (hsender : rr.word.sender = x) :
    (rr.position, rr.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre
      Tile.Construction.Intake.DeliveryMoves.delivery
  exact List.mem_append_left _ (List.mem_append_left _
    (return_mem_selectContinuation cert sel hreg hsender))

end

end Tile.Construction.Select.ReturnSamePath



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- Elbowing changes the shapes, while the installed machine's options remain
functional in their written bit. No geometry checker for elbowed data is needed. -/
theorem cbp_optsFun (side : Fin 4) (odd : Bool) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).OptsFun := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false => exact (Tile.Construction.Passes.Cbp.StationLinks.even_wf side).optsFun_prop
  | true => exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).optsFun_prop

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

end Travel

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Passes.Out.OutgoingSamePath
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingSamePath

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver OutExit OutColumn EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Arm.Passes

theorem fr_mod {n : ℕ} {ρ : Root} {bay : Fin 3} {s s' : ℕ} (h : s % 4 = s' % 4) (idx i : ℕ) :
    fr n ρ bay s idx i = fr n ρ bay s' idx i := by
  unfold fr legFrame
  congr 1
  · funext k
    simp only [Tile.Construction.Chain.RetentionHome.place, Tile.Construction.Model.Scale.rot, h]
  · ext
    simp only
    omega

theorem clause_s {n : ℕ} {ρ : Root} {bay : Fin 3} {s s' idx i : ℕ} {ctx : RunContext}
    {f : NativeFrame} (h : s % 4 = s' % 4) :
    ∀ g, Clause n ρ bay s idx i ctx f g → Clause n ρ bay s' idx i ctx f g := by
  intro g hc
  cases g <;> simp only [Clause] at hc ⊢ <;> simpa only [fr_mod h] using hc

theorem at_s {n : ℕ} {ρ : Root} {bay : Fin 3} {s s' idx i : ℕ} {ctx : RunContext}
    {f : NativeFrame} (h : s % 4 = s' % 4) (hA : At n ρ bay s idx i ctx f) :
    At n ρ bay s' idx i ctx f :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, clause_s h _ hA.2.2.2.2⟩

/-- `At` fixes the frame (DELAY: entry frame and generation). -/
theorem at_frame_eq {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ}
    {ctx : RunContext} {f : NativeFrame} (hA : At n ρ bay s idx i ctx f) :
    f = fr n ρ bay s idx i := by
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out => rw [hseg] at hcl; exact hcl.2.1
  | lift => rw [hseg] at hcl; exact hcl.1
  | trv j => rw [hseg] at hcl; exact hcl.1
  | tdm j => rw [hseg] at hcl; exact hcl.1
  | tdn => rw [hseg] at hcl; exact hcl.1
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run, hctx, hf, hF, hg, -, -, -⟩ := hcl
    obtain ⟨-, hdz, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_leg n bay hidx hseg
    have hF0 : run.entryFrame = legFrame n
        (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s (legAt n bay idx)
            0 := by
      rw [hF]; unfold fr; simp
    rw [hf, Tile.Construction.Passes.Out.OutgoingFrames.delay_frame n run hF0 hdz, hg]
    rfl

theorem rot_injective (s : ℕ) : Function.Injective
    (fun u : Tile.Construction.Model.Scale.Pt => Tile.Construction.Model.Scale.rot u s) := by
  intro u v he
  have hv := congrArg Tile.Construction.Chain.RetentionHome.vec he
  simp only at hv
  rw [Tile.Construction.Passes.Out.OutgoingFrames.vec_rot,
      Tile.Construction.Passes.Out.OutgoingFrames.vec_rot] at hv
  have hw := QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow (s % 4)) hv
  have hp := congrArg Tile.Construction.Passes.Out.OutgoingFrames.ptOf hw
  rcases u with ⟨ux, uy, uz⟩
  rcases v with ⟨vx, vy, vz⟩
  simpa [Tile.Construction.Passes.Out.OutgoingFrames.ptOf,
      Tile.Construction.Chain.RetentionHome.vec] using hp

/-- **The frame determines the pass** of a leg. -/
theorem fr_inj {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx a b : ℕ}
    (he : fr n ρ bay s idx a = fr n ρ bay s idx b) : a = b := by
  have h1 := congrArg NativeFrame.origin he
  simp only [fr, legFrame] at h1
  have h2 : ∀ k, Tile.Construction.Chain.RetentionHome.vec
      (Tile.Construction.Model.Scale.rot ((legAt n bay idx).place (a : ℤ) (0, 0, 0)) s) k =
      Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Model.Scale.rot
          ((legAt n bay idx).place (b : ℤ) (0, 0, 0)) s) k := by
    intro k
    have := congrFun h1 k
    simp only [Tile.Construction.Chain.RetentionHome.place] at this
    simpa using this
  have h3 : Tile.Construction.Model.Scale.rot ((legAt n bay idx).place (a : ℤ) (0, 0, 0)) s =
      Tile.Construction.Model.Scale.rot ((legAt n bay idx).place (b : ℤ) (0, 0, 0)) s := by
    have hp := congrArg Tile.Construction.Passes.Out.OutgoingFrames.ptOf (funext h2)
    generalize Tile.Construction.Model.Scale.rot ((legAt n bay idx).place (a : ℤ) (0, 0, 0)) s =
        p at hp
    generalize Tile.Construction.Model.Scale.rot ((legAt n bay idx).place (b : ℤ) (0, 0, 0)) s =
        q at hp
    rcases p with ⟨px, py, pz⟩
    rcases q with ⟨qx, qy, qz⟩
    simpa [Tile.Construction.Passes.Out.OutgoingFrames.ptOf,
        Tile.Construction.Chain.RetentionHome.vec] using hp
  have h4 := rot_injective s h3
  simp only [Tile.Construction.Chain.RetentionHome.Leg.place] at h4
  simp only [Prod.mk.injEq, add_right_inj] at h4
  have h5 := rot_injective _ (Prod.ext h4.1 (Prod.ext h4.2.1 h4.2.2))
  simp only [Prod.mk.injEq, add_zero, add_right_inj] at h5
  have h6 := h5.2.1
  omega

section Iter

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s : ℕ}

/-- The pass index of a standard leg is at most its last pass. -/
theorem at_le_hi {idx i : ℕ} {ctx : RunContext} {f : NativeFrame}
    (hA : At n ρ bay s idx i ctx f) (hd : ∀ j, segAt bay idx ≠ .dly j) :
    (i : ℤ) ≤ (legAt n bay idx).hi := by
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg).2.1, hcl.1]; simp
  | lift =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg).2.1]
    rcases hcl.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  | trv j =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg).2.1]
    exact_mod_cast hcl.2.1
  | dly j => exact absurd hseg (hd j)
  | tdm j =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hidx hseg).1]
    obtain ⟨-, h3, -⟩ := hcl
    omega
  | tdn =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hidx hseg).2.1]
    obtain ⟨-, h3, -⟩ := hcl
    omega

theorem travelReceiver_frame (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (fr0 : NativeFrame) {c : RunContext}
        {f' : NativeFrame}
    (h : travelReceiver w p key fr0 = .outgoing c f') : f' = fr0 := by
  unfold travelReceiver at h
  split at h <;> simp only [HandoffTarget.outgoing.injEq] at h <;> exact h.2.symm

/-- On a standard leg every outgoing handoff advances the frame by the leg step. -/
theorem handoff_frame {idx i : ℕ} {P : SourcePiece} {f f' : NativeFrame} {ctx' : RunContext}
    (hA : At n ρ bay s idx i P.context f) (hd : ∀ j, segAt bay idx ≠ .dly j)
    (h : P.handoff f = some (.outgoing ctx' f')) :
    f' = f.shift (Tile.Checker.TreeStock.pos 0 17 (legAt n bay idx).dz) := by
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  cases P with
  | bterm w side odd ex =>
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    have hseg : segAt bay idx = .out := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    rw [← h.2, (Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg).2.2]
  | lift1 w p key live =>
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    have hseg : segAt bay idx = .lift := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    rw [← h.2, (Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg).2.2]
  | copy w p pass mode =>
    have hseg : segAt bay idx = .lift := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg).2.2]
    simp only [SourcePiece.handoff] at h
    split_ifs at h <;> simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h <;>
      exact h.2.symm
  | travelRoute w p mode key live =>
    have hseg : ∃ j, segAt bay idx = .trv j := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    obtain ⟨j, hseg⟩ := hseg
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg).2.2]
    simp only [SourcePiece.handoff, Option.some.injEq] at h
    exact travelReceiver_frame _ _ _ _ h
  | tdmRoute w pass mode p =>
    have hseg : ∃ j, segAt bay idx = .tdm j := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    obtain ⟨j, hseg⟩ := hseg
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hidx hseg).2]
    simp only [SourcePiece.handoff] at h
    split_ifs at h <;> simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h <;>
      exact h.2.symm
  | tdnRoute w pass p =>
    have hseg : segAt bay idx = .tdn := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hidx hseg).2.2]
    simp only [SourcePiece.handoff] at h
    split_ifs at h
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      exact h.2.symm
    · simp at h
  | delayIdle run ph key =>
    exfalso
    cases hs : segAt bay idx with
    | dly j => exact hd j hs
    | _ => rw [hs] at hcl; simp_all [Clause, SourcePiece.context]
  | delayTail run dep cont =>
    exfalso
    cases hs : segAt bay idx with
    | dly j => exact hd j hs
    | _ => rw [hs] at hcl; simp_all [Clause, SourcePiece.context]
  | delayNew run dep =>
    exfalso
    cases hs : segAt bay idx with
    | dly j => exact hd j hs
    | _ => rw [hs] at hcl; simp_all [Clause, SourcePiece.context]
  | _ => simp [SourcePiece.handoff] at h

/-- **No skip**: a handoff to the next leg leaves the current leg at its last pass. -/
theorem no_skip {idx i i' : ℕ} {P : SourcePiece} {f f1 f' : NativeFrame} {ctx1 ctx' : RunContext}
    (hA : At n ρ bay s idx i P.context f) (h : P.handoff f = some (.outgoing ctx1 f1))
    (hB : At n ρ bay s (idx + 1) 0 ctx1 f1) (hC : At n ρ bay s idx i' ctx' f') : i' ≤ i := by
  by_cases hd : ∀ j, segAt bay idx ≠ .dly j
  · have hf1 := handoff_frame hA hd h
    have hf := at_frame_eq hA
    have hf1' := at_frame_eq hB
    have hhi := at_le_hi hA hd
    have hhi' := at_le_hi hC hd
    have hm : (legAt n bay idx).hi = (((legAt n bay idx).hi.toNat : ℕ) : ℤ) := by omega
    have hseam := seam' n ρ bay s hB.1 hd hm rfl
    rw [fr_succ n ρ bay s idx _ rfl] at hseam
    have hstep := fr_succ n ρ bay s idx i (rfl : (legAt n bay idx).dz = _)
    rw [← hf, ← hf1, hf1', ← hseam] at hstep
    have := fr_inj hstep
    omega
  · push Not at hd
    obtain ⟨j, hseg⟩ := hd
    have hcl := hA.2.2.2.2
    rw [hseg] at hcl
    obtain ⟨run, hctx, -, -, hg, -, hw, hG⟩ := hcl
    have hcl' := hC.2.2.2.2
    rw [hseg] at hcl'
    obtain ⟨run', -, -, -, hg', -, hw', hG'⟩ := hcl'
    obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_dly bay hA.1 hseg
    have hcl1 := hB.2.2.2.2
    rw [hsegn] at hcl1
    obtain ⟨-, -, ⟨p1, hk1⟩, -⟩ := hcl1
    have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
      rw [hw]; exact stoppable_of_render _ _
    have hlast : Tile.Construction.Passes.Delay.Generation.lastGeneration run'.original.bits =
        Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits := by
            rw [hw, hw']
    cases P with
    | delayIdle run0 ph key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk1
      simp at hk1
    | delayTail run0 dep cont =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk1
      simp at hk1
    | delayNew run0 dep =>
      have hr : run0 = run := by
        simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
        exact hctx.2
      subst hr
      simp only [SourcePiece.handoff] at h
      split at h
      next phase b f0 hk =>
        by_contra hlt
        push Not at hlt
        have hgl : run0.generation < Tile.Construction.Passes.Delay.Generation.lastGeneration
            run0.original.bits := by
          rw [hg]; rw [hlast] at hG'; omega
        obtain ⟨ph, hk' | ⟨b', f', hk'⟩⟩ :=
          (Tile.Construction.Passes.Delay.Word.stage_stop _ hstop.1 hstop.2).1 _ hgl
        · rw [← Tile.Construction.Passes.Delay.Generation.run_key_eq, hk] at hk'; cases hk'
        · rw [← Tile.Construction.Passes.Delay.Generation.run_key_eq, hk] at hk'; cases hk'
      next => simp at h
    | _ => simp [SourcePiece.context] at hctx <;> simp [SourcePiece.handoff] at h

theorem rank_lt_of_lt {B idx idx' i i' : ℕ} (h : idx < idx') (hi : i < B) :
    idx * B + i < idx' * B + i' := by
  have : (idx + 1) * B ≤ idx' * B := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this
  omega

theorem rank_le_imp {B idx idx' i i' : ℕ} (h : idx * B + i ≤ idx' * B + i') (hi' : i' < B) :
    idx ≤ idx' := by
  by_contra hc
  push Not at hc
  have := rank_lt_of_lt (i' := i) hc hi'
  omega

/-- **The iteration visits every `At` pass** at or after its start (at the same frame). -/
theorem visit (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) :
    ∀ (k : ℕ) {idx i : ℕ} {ctx : RunContext} {f : NativeFrame},
      At n ρ bay s idx i ctx f → (segAt bay idx = .out → OutLive ctx) →
      (len bay - idx) * passBound n - i ≤ k →
      ∀ {idx' i' : ℕ} {ctx' : RunContext} {f' : NativeFrame},
        At n ρ bay s idx' i' ctx' f' → idx * passBound n + i ≤ idx' * passBound n + i' →
        ∃ ctx'', At n ρ bay s idx' i' ctx'' f' ∧ (segAt bay idx' = .out → OutLive ctx'') ∧
          ∀ P ∈ passPieces ctx'', (P, f') ∈ armFrom k ctx f := by
  intro k
  induction k with
  | zero =>
      intro idx i ctx f hA _ hk
      exfalso
      have hi := at_lt hA
      have hidx := hA.1
      have h1 : passBound n ≤ (len bay - idx) * passBound n :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  | succ k ih =>
      intro idx i ctx f hA hout hk idx' i' ctx' f' hT hle
      have hi := at_lt hA
      have hi' := at_lt hT
      have hidx' := rank_le_imp hle hi'
      by_cases heq : idx = idx' ∧ i = i'
      · obtain ⟨rfl, rfl⟩ := heq
        have hff : f' = f := (at_frame_eq hT).trans (at_frame_eq hA).symm
        subst hff
        refine ⟨ctx, hA, hout, fun P hP => ?_⟩
        simp only [armFrom]
        exact List.mem_append_left _ (List.mem_map_of_mem hP)
      · have hcase : idx < idx' ∨ (idx = idx' ∧ i < i') := by
          rcases Nat.lt_or_eq_of_le hidx' with h | h
          · exact Or.inl h
          · subst h
            right; refine ⟨rfl, ?_⟩
            have : i ≠ i' := fun h => heq ⟨rfl, h⟩
            omega
        obtain ⟨P, hP, hlast⟩ := pass_last hcb hA hout
        have hPc := pass_context ctx (fun run hk => at_delay hA run hk) P (List.mem_of_getLast? hP)
        have hAP : At n ρ bay s idx i P.context f := by rw [hPc]; exact hA
        rcases hlast with ⟨ctx1, f1, hh⟩ | ⟨hsegt, h11, w, p, rfl⟩
        · obtain ⟨idx1, i1, hadv, hA1⟩ := adv_at hcb hAP hh
          have hout1 : segAt bay idx1 = .out → OutLive ctx1 := by
            intro hs
            obtain ⟨h0, h0'⟩ := at_out hA1 hs
            exfalso
            rcases hadv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · omega
            · omega
          have hidx := hA.1
          have hk' : (len bay - idx1) * passBound n - i1 ≤ k := by
            rcases hadv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
              generalize (len bay - idx) * passBound n = M at hk ⊢
              omega
            · rw [h1, h2]
              have hm : (len bay - (idx + 1)) * passBound n + passBound n =
                  (len bay - idx) * passBound n := by
                rw [← Nat.succ_mul]; congr 1; omega
              generalize (len bay - (idx + 1)) * passBound n = M' at hm ⊢
              generalize (len bay - idx) * passBound n = M at hm hk
              omega
          have hle1 : idx1 * passBound n + i1 ≤ idx' * passBound n + i' := by
            have hi1 := at_lt hA1
            rcases hadv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hcase with h | ⟨rfl, h⟩
              · exact le_of_lt (rank_lt_of_lt h hi1)
              · omega
            · rcases hcase with h | ⟨rfl, h⟩
              · have : (idx + 1) * passBound n ≤ idx' * passBound n := Nat.mul_le_mul_right _ h
                omega
              · exact absurd (no_skip hAP hh hA1 hT) (by omega)
          obtain ⟨ctx'', h1, h2, h3⟩ := ih hA1 hout1 hk' hT hle1
          refine ⟨ctx'', h1, h2, fun Q hQ => ?_⟩
          rw [armFrom_go k hP hh]
          exact List.mem_append_right _ (h3 Q hQ)
        · exfalso
          have hl := (Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hA.1 hsegt).1
          have hidx'l := hT.1
          rcases hcase with h | ⟨rfl, h⟩
          · omega
          · have hcl := hT.2.2.2.2
            rw [hsegt] at hcl
            obtain ⟨-, h3, -⟩ := hcl
            omega

end Iter

/-- **OUT rows are determined** by the word and column on an active word (the installed OUT
tables are deterministic on the active closure, `OutPrefixEffectFact`). -/
theorem out_row_eq {side : Fin 4} {odd : Bool} {W W' : List Bool} (hW : W = W')
    (hact : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
        (Tile.Construction.Passes.Out.Word.outTable side odd).base.data 1 W)
    {c : Fin W.length} {c' : Fin W'.length} (hc : c.val = c'.val)
    (t : OutColumn side odd W c) (t' : OutColumn side odd W' c') : t.row = t'.row := by
  subst hW
  obtain rfl : c = c' := Fin.ext hc
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side odd
  have hps := (Tile.Construction.Passes.Out.Word.outTable_fact side odd).path_scan
  have hrd := (Tile.Construction.Passes.Out.Word.outTable_fact side odd).row_det
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at hps hrd
  have p1 := M.outputPath t.path
  have p2 := M.outputPath t'.path
  have h1 := hps _ _ _ p1
  have h2 := hps _ _ _ p2
  have hst : t.state = t'.state := (Prod.mk.inj (h1.symm.trans h2)).1
  have hsplit : W = W.take c.val ++ (W[c.val]'c.isLt :: W.drop (c.val + 1)) := by
    rw [← List.drop_eq_getElem_cons c.isLt, List.take_append_drop]
  have hact' := hact
  rw [hsplit, Tile.Construction.Passes.Out.PrefixEffect.activeRun_append, h1] at hact'
  have hk := hact'.2.1
  have hr1 := hrd _ _ _ p1 hk t.row (M.rows_eq ▸ t.row_mem) t.source_eq
  have hr2 := hrd _ _ _ p2 (hst ▸ hk) t'.row (M.rows_eq ▸ t'.row_mem) t'.source_eq
  have hb : t'.row.b = t.row.b := t'.read_eq.trans t.read_eq.symm
  rw [hb, ← hst] at hr2
  have hbp := (Prod.mk.inj (hr1.trans hr2.symm)).1
  exact (Tile.Construction.Select.Select.Data.row_eq_of_opts _
      (Tile.Construction.Arm.Parents.cbp_optsFun side odd)
    t.row t'.row t.row_mem t'.row_mem (by rw [t.source_eq, t'.source_eq, hst]) hb
    hbp.symm).symm

theorem parity_eq {p q : Tile.Construction.Passes.Delay.Control.Parity} (h : p.toBool = q.toBool) :
    p = q := by
  cases p <;> cases q <;> first | rfl | (simp [Tile.Construction.Passes.Delay.Control.Parity.toBool]
                                          at h)

/-- A non-DELAY piece is a piece (with the same moves) of every context with the same kind and
bits; OUT needs an exit of the target word and an active OUT scan. -/
theorem std_piece_mem {P : SourcePiece} {w w' : WordVersion} {k : RunKind}
    (hP : P.context = ⟨w, k⟩) (hbw : w.bits = w'.bits) (hk : ∀ run, k ≠ .delay run)
    (hout : ∀ side odd, k = .out side odd →
      Nonempty (OutExit w' side odd) ∧
        Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
            (Tile.Construction.Passes.Out.Word.outTable side odd).base.data 1 w.bits)
    (j : Fin 4) : ∀ m ∈ P.moves j, ∃ Q ∈ passPieces ⟨w', k⟩, m ∈ Q.moves j := by
  classical
  obtain ⟨snd, anc, job, ver, bits⟩ := w
  obtain ⟨snd', anc', job', ver', bits'⟩ := w'
  simp only at hbw
  subst hbw
  intro m hm
  cases P with
  | outStation w0 side odd c trace =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨⟨ex⟩, hact⟩ := hout side odd rfl
    have hne : Nonempty (OutExit ⟨snd', anc', job', ver', bits⟩ side odd) := ⟨ex⟩
    refine ⟨.outStation ⟨snd', anc', job', ver', bits⟩ side odd c
      (outTrace (Classical.choice hne) c), ?_, ?_⟩
    · show _ ∈ outPieces _ side odd
      unfold outPieces
      rw [dif_pos hne]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
    · have hrow := out_row_eq (W := bits) rfl hact (c := c) (c' := c) rfl trace
        (outTrace (Classical.choice hne) c)
      simp only [SourcePiece.moves] at hm ⊢
      rw [← hrow]
      exact hm
  | outExtra w0 side odd ex0 =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨⟨ex⟩, -⟩ := hout side odd rfl
    have hne : Nonempty (OutExit ⟨snd', anc', job', ver', bits⟩ side odd) := ⟨ex⟩
    refine ⟨.outExtra ⟨snd', anc', job', ver', bits⟩ side odd (Classical.choice hne), ?_, ?_⟩
    · show _ ∈ outPieces _ side odd
      unfold outPieces
      rw [dif_pos hne]
      exact List.mem_append_right _ (List.mem_cons_self)
    · simp only [SourcePiece.moves] at hm ⊢
      rw [ex0.live] at hm
      rw [(Classical.choice hne).live]
      exact hm
  | bterm w0 side odd ex0 =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨⟨ex⟩, -⟩ := hout side odd rfl
    have hne : Nonempty (OutExit ⟨snd', anc', job', ver', bits⟩ side odd) := ⟨ex⟩
    refine ⟨.bterm ⟨snd', anc', job', ver', bits⟩ side odd (Classical.choice hne), ?_, hm⟩
    show _ ∈ outPieces _ side odd
    unfold outPieces
    rw [dif_pos hne]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | lift1 w0 p key live =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    have h : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 (⟨snd', anc', job', ver', bits⟩ : WordVersion).bits) = some key :=
      ⟨key, live⟩
    have hkey : h.choose = key := Option.some.inj (h.choose_spec.symm.trans live)
    refine ⟨.lift1 ⟨snd', anc', job', ver', bits⟩ p h.choose h.choose_spec, ?_, ?_⟩
    · show _ ∈ liftPieces _ p
      unfold liftPieces
      rw [dif_pos h]
      exact List.mem_singleton_self _
    · simp only [SourcePiece.moves] at hm ⊢
      rw [hkey]
      exact hm
  | copy w0 p pass mode =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    exact ⟨.copy ⟨snd', anc', job', ver', bits⟩ p pass mode, List.mem_singleton_self _, hm⟩
  | travelStation w0 p mode c =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    refine ⟨.travelStation ⟨snd', anc', job', ver', bits⟩ p mode c, ?_, hm⟩
    show _ ∈ travelPieces _ p mode
    unfold travelPieces
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
  | travelRoute w0 p mode key live =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    have h : ∃ key, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode)
        (⟨snd', anc', job', ver', bits⟩ : WordVersion).bits) = some (.live key) := ⟨key, live⟩
    have hkey : h.choose = key := by
      have := h.choose_spec.symm.trans live
      simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] at this
      exact this
    refine ⟨.travelRoute ⟨snd', anc', job', ver', bits⟩ p mode h.choose h.choose_spec, ?_, ?_⟩
    · show _ ∈ travelPieces _ p mode
      unfold travelPieces
      rw [dif_pos h]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · simp only [SourcePiece.moves] at hm ⊢
      rw [hkey]
      exact hm
  | tdmStation w0 pass mode p c =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    refine ⟨.tdmStation ⟨snd', anc', job', ver', bits⟩ pass mode p c, ?_, hm⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
  | tdmRoute w0 pass mode p =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    exact ⟨.tdmRoute ⟨snd', anc', job', ver', bits⟩ pass mode p,
      List.mem_append_right _ (List.mem_singleton_self _), hm⟩
  | tdnStation w0 pass p c =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    refine ⟨.tdnStation ⟨snd', anc', job', ver', bits⟩ pass p c, ?_, hm⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
  | tdnRoute w0 pass p =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    exact ⟨.tdnRoute ⟨snd', anc', job', ver', bits⟩ pass p,
      List.mem_append_right _ (List.mem_singleton_self _), hm⟩
  | delayStation run c =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    exact absurd hP.2.symm (hk run)
  | delayIdle run ph key =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    exact absurd hP.2.symm (hk run)
  | delayNew run dep =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    exact absurd hP.2.symm (hk run)
  | delayTail run dep cont =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    exact absurd hP.2.symm (hk run)

/-- A DELAY piece is a piece (same moves) of every run with the same original bits, mode,
entry parity and generation. -/
theorem delay_piece_mem {P : SourcePiece} {run run' : DelayRun}
    (hP : P.context = ⟨run.word, .delay run⟩) (hb : run.original.bits = run'.original.bits)
    (hmo : run.mode = run'.mode) (hpar : run.entryParity = run'.entryParity)
    (hg : run.generation = run'.generation) (j : Fin 4) :
    ∀ m ∈ P.moves j, ∃ Q ∈ passPieces ⟨run'.word, .delay run'⟩, m ∈ Q.moves j := by
  obtain ⟨⟨snd, anc, job, ver, bits⟩, F, md, ep, g⟩ := run
  obtain ⟨⟨snd', anc', job', ver', bits'⟩, F', md', ep', g'⟩ := run'
  simp only at hb hmo hpar hg
  subst hb hmo hpar hg
  intro m hm
  cases P with
  | delayStation run0 c =>
    simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hP
    obtain ⟨-, rfl⟩ := hP
    refine ⟨.delayStation ⟨⟨snd', anc', job', ver', bits⟩, F', md, ep, g⟩ c, ?_, hm⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
  | delayIdle run0 ph key =>
    simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hP
    obtain ⟨-, rfl⟩ := hP
    refine ⟨.delayIdle ⟨⟨snd', anc', job', ver', bits⟩, F', md, ep, g⟩ ph key, ?_, hm⟩
    apply List.mem_append_right
    unfold delayEnd
    split
    next ph' h' =>
      have := key.symm.trans h'
      simp only [Tile.Construction.Passes.Delay.Control.DKey.idle.injEq] at this
      subst this
      exact List.mem_singleton_self _
    next ph' b' f' fin h' => have := key.symm.trans h'; cases this
    next h' => have := key.symm.trans h'; cases this
  | delayNew run0 dep =>
    simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hP
    obtain ⟨-, rfl⟩ := hP
    obtain ⟨ph, b, f0, fin, hk⟩ := dep
    refine ⟨.delayNew ⟨⟨snd', anc', job', ver', bits⟩, F', md, ep, g⟩ ⟨ph, b, f0, fin, hk⟩, ?_, hm⟩
    apply List.mem_append_right
    unfold delayEnd
    split
    next ph' h' => have := hk.symm.trans h'; cases this
    next ph' b' f' fin' h' =>
      have := hk.symm.trans h'
      simp only [Tile.Construction.Passes.Delay.Control.DKey.deposit.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      exact List.mem_cons_self
    next h' => have := hk.symm.trans h'; cases this
  | delayTail run0 dep cont =>
    simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hP
    obtain ⟨-, rfl⟩ := hP
    obtain ⟨ph, b, f0, fin, hk⟩ := dep
    refine ⟨.delayTail ⟨⟨snd', anc', job', ver', bits⟩, F', md, ep, g⟩ ⟨ph, b, f0, fin, hk⟩ cont,
      ?_, hm⟩
    apply List.mem_append_right
    unfold delayEnd
    split
    next ph' h' => have := hk.symm.trans h'; cases this
    next ph' b' f' fin' h' =>
      have := hk.symm.trans h'
      simp only [Tile.Construction.Passes.Delay.Control.DKey.deposit.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      apply List.mem_cons_of_mem
      split_ifs with hc
      · exact List.mem_singleton_self _
      · exact absurd cont hc
    next h' => have := hk.symm.trans h'; cases this
  | _ => simp [SourcePiece.context] at hP

section Main

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s : ℕ}

/-- Under `At`, a context of a standard leg is not a DELAY context. -/
theorem at_not_delay {idx i : ℕ} {ctx : RunContext} {f : NativeFrame}
    (hA : At n ρ bay s idx i ctx f) (hd : ∀ j, segAt bay idx ≠ .dly j) :
    ∀ run, ctx.kind ≠ .delay run := by
  intro run hr
  have hcl := hA.2.2.2.2
  cases hs : segAt bay idx with
  | out => rw [hs] at hcl; rw [hcl.2.2.1] at hr; cases hr
  | lift =>
    rw [hs] at hcl
    rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
      rw [hp] at hr <;> cases hr
  | trv j => rw [hs] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp] at hr; cases hr
  | dly j => exact hd j hs
  | tdm j => rw [hs] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hr; cases hr
  | tdn => rw [hs] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hr; cases hr

/-- Under `At`, an OUT context is the OUT pass of the root on the word `wOut`. -/
theorem at_out_kind {idx i : ℕ} {ctx : RunContext} {f : NativeFrame}
    (hA : At n ρ bay s idx i ctx f) {side : Fin 4} {odd : Bool} (hk : ctx.kind = .out side odd) :
    segAt bay idx = .out ∧ side = ρ.side ∧ odd = !ρ.fanParity ∧ ctx.word.bits = wOut ρ bay := by
  have hcl := hA.2.2.2.2
  cases hs : segAt bay idx with
  | out =>
    rw [hs] at hcl
    rw [hcl.2.2.1] at hk
    simp only [RunKind.out.injEq] at hk
    exact ⟨rfl, hk.1.symm, hk.2.symm, hcl.2.2.2⟩
  | lift =>
    rw [hs] at hcl
    rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
      rw [hp] at hk <;> cases hk
  | trv j => rw [hs] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp] at hk; cases hk
  | dly j =>
    rw [hs] at hcl; obtain ⟨run, hctx, -⟩ := hcl; rw [hctx] at hk; cases hk
  | tdm j => rw [hs] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdn => rw [hs] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk

/-- Two `At` contexts of one standard pass have the same kind and bits. -/
theorem std_kind_eq {idx i : ℕ} {ctx ctx' : RunContext} {f f' : NativeFrame}
    (hA : At n ρ bay s idx i ctx f) (hB : At n ρ bay s idx i ctx' f')
    (hd : ∀ j, segAt bay idx ≠ .dly j) :
    ctx.kind = ctx'.kind ∧ ctx.word.bits = ctx'.word.bits := by
  obtain ⟨-, -, -, hbit, hcl⟩ := hA
  obtain ⟨-, -, -, hbit', hcl'⟩ := hB
  have hφ := hbit.trans hbit'.symm
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl hcl'
    exact ⟨hcl.2.2.1.trans hcl'.2.2.1.symm, hcl.2.2.2.trans hcl'.2.2.2.symm⟩
  | lift =>
    rw [hseg] at hcl hcl'
    obtain ⟨-, hc⟩ := hcl
    obtain ⟨-, hc'⟩ := hcl'
    rcases hc with ⟨rfl, ⟨p, hk⟩, hb⟩ | ⟨rfl, ⟨p, hk⟩, hb⟩ | ⟨rfl, ⟨p, hk⟩, hb⟩ <;>
    rcases hc' with ⟨hi, ⟨p', hk'⟩, hb'⟩ | ⟨hi, ⟨p', hk'⟩, hb'⟩ | ⟨hi, ⟨p', hk'⟩, hb'⟩ <;>
    first
      | omega
      | (rw [hk, hk'] at hφ ⊢
         simp only [runBit] at hφ
         rw [parity_eq hφ]
         exact ⟨rfl, hb.trans hb'.symm⟩)
  | trv j =>
    rw [hseg] at hcl hcl'
    obtain ⟨-, -, ⟨p, hk⟩, hb⟩ := hcl
    obtain ⟨-, -, ⟨p', hk'⟩, hb'⟩ := hcl'
    rw [hk, hk'] at hφ ⊢
    simp only [runBit] at hφ
    rw [parity_eq hφ]
    exact ⟨rfl, hb.trans hb'.symm⟩
  | dly j => exact absurd hseg (hd j)
  | tdm j =>
    rw [hseg] at hcl hcl'
    obtain ⟨-, h3, p, hk, hb⟩ := hcl
    obtain ⟨-, h3', p', hk', hb'⟩ := hcl'
    rw [hk, hk'] at hφ ⊢
    simp only [runBit] at hφ
    subst hφ
    exact ⟨rfl, hb.trans hb'.symm⟩
  | tdn =>
    rw [hseg] at hcl hcl'
    obtain ⟨-, h3, p, hk, hb⟩ := hcl
    obtain ⟨-, h3', p', hk', hb'⟩ := hcl'
    rw [hk, hk'] at hφ ⊢
    simp only [runBit] at hφ
    subst hφ
    exact ⟨rfl, hb.trans hb'.symm⟩

/-- **Every piece of an `At` pass is a piece of every other `At` context of the same pass**
(same frame), up to identical moves. -/
theorem piece_mem_pass {idx i : ℕ} {P : SourcePiece} {ctx' : RunContext} {f : NativeFrame}
    (hA : At n ρ bay s idx i P.context f) (hB : At n ρ bay s idx i ctx' f)
    (hlive : segAt bay idx = .out → OutLive ctx') :
    ∀ m ∈ P.moves f.turn, ∃ Q ∈ passPieces ctx', m ∈ Q.moves f.turn := by
  by_cases hd : ∀ j, segAt bay idx ≠ .dly j
  · obtain ⟨hk, hb⟩ := std_kind_eq hA hB hd
    obtain ⟨w', k'⟩ := ctx'
    simp only at hk hb
    refine std_piece_mem (w := P.context.word) (k := k') ?_ hb ?_ ?_ f.turn
    · rw [← hk]
    · intro run hr
      exact at_not_delay hA hd run (hk.trans hr)
    · intro side odd hko
      obtain ⟨hs, hside, hodd, hbits⟩ := at_out_kind hA (hk.trans hko)
      refine ⟨hlive hs side odd hko, ?_⟩
      rw [hbits, hside, hodd]
      exact Tile.Construction.Passes.Out.Word.word_active _ _ (cK ρ bay) ρ.framed _
          (by unfold Tile.Construction.Passes.Out.CarriedWord.stage; split <;> rfl)
  · push Not at hd
    obtain ⟨j, hseg⟩ := hd
    obtain ⟨-, -, -, hbit, hcl⟩ := hA
    obtain ⟨-, -, -, hbit', hcl'⟩ := hB
    rw [hseg] at hcl hcl'
    obtain ⟨run, hctx, -, -, hg, hm, hw, -⟩ := hcl
    obtain ⟨run', hctx', -, -, hg', hm', hw', -⟩ := hcl'
    rw [hctx] at hbit
    rw [hctx'] at hbit' ⊢
    simp only [runBit] at hbit hbit'
    exact delay_piece_mem hctx (hw.trans hw'.symm) (hm.trans hm'.symm)
      (parity_eq (hbit.trans hbit'.symm)) (hg.trans hg'.symm) f.turn

/-- **Every `At` occurrence of the chain is a move of the iteration** started at its OUT entry,
with enough fuel. -/
theorem outgoing_mem_armFrom (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {ctx0 : RunContext}
    {f0 : NativeFrame} (hA0 : At n ρ bay s 0 0 ctx0 f0) (hlive : OutLive ctx0) (k : ℕ)
    (hk : len bay * passBound n ≤ k) (z : Occurrence) {idx i : ℕ}
    (hz : At n ρ bay s idx i z.source.context z.frame) :
    (z.position, z.tile) ∈
      (armFrom k ctx0 f0).flatMap (fun x => Tile.Construction.Intake.DeliveryMoves.placed x.2
          (x.1.moves x.2.turn)) := by
  obtain ⟨ctx'', hB, hlv, hmem⟩ := visit hcb k hA0 (fun _ => hlive) (by simpa using hk) hz
    (by simp)
  obtain ⟨Q, hQ, hm⟩ := piece_mem_pass hz hB hlv z.localMove
    (by unfold Occurrence.localMove; exact List.getElem_mem _)
  refine List.mem_flatMap.mpr ⟨(Q, z.frame), hmem Q hQ, ?_⟩
  exact List.mem_map.mpr ⟨z.localMove, hm, rfl⟩

end Main

section Registered

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **Same-path identity on the chosen bay** (AMB-P item C, membership form). An outgoing
occurrence `z` of the selection's sender `x` with `O[ρ,bay]` for a registered dispatch root `ρ`
lies in the prescribed delivery prefix `pre sel bay fork`, if the bay has an OUT exit. -/
theorem outgoing_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence)
        (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hsrc : (cert.ancestry.registration src).source = .dispatch d)
    (z : Occurrence) (bay : Fin 3) (hO : O_at code hcode hseed d.source.root bay z)
    (hown : z.owner = x) (fork : EntryRef)
    (hex : Nonempty (OutExit (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity))) :
    (z.position, z.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  obtain ⟨ha, hc, sz, hsz, idx, i, hz⟩ := hO
  have howner : d.source.root.word.sender = sel.root.word.sender := by
    rw [sel.root_sender, ← hown]
    exact hz.2.1.symm
  have hPE := Tile.Construction.Dispatch.RootPhysicalFields.registered_prospective_physical_program
      cert sel src d
    hsrc howner
  have hside :=
      (Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program
      cert sel
    src d hsrc howner).2.1
  obtain ⟨s, hs, hA0⟩ := out_at ha hc bay fork
  have hz' := at_s (hsz.symm.trans hs) hz
  have hA1 : At code.tiles.length d.source.root bay s 0 0 (outCtx sel.root bay fork)
      (sel.root.bayFrame bay) := by
    obtain ⟨h0, -, h2, h3, h4⟩ := hA0
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · show (sel.root.bayWord bay fork).sender = d.source.root.word.sender
      exact howner.symm
    · show (sel.root.bayWord bay fork).bits.length = _
      rw [← hPE.bayWordBits bay fork fork]
      exact h2
    · show (!sel.root.fanParity) = _
      rw [← hPE.fanParity]
      exact h3
    · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero] at h4 ⊢
      simp only [Clause] at h4 ⊢
      obtain ⟨h40, h41, -, h43⟩ := h4
      refine ⟨h40, ?_, ?_, ?_⟩
      · rw [← hPE.bayFrame bay]; exact h41
      · show RunKind.out sel.root.side (!sel.root.fanParity) =
          RunKind.out d.source.root.side (!d.source.root.fanParity)
        rw [hside, hPE.fanParity]
      · show (sel.root.bayWord bay fork).bits = _
        rw [← hPE.bayWordBits bay fork fork]
        exact h43
  have hlive : OutLive (outCtx sel.root bay fork) := by
    intro side odd hk
    simp only [outCtx, RunKind.out.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact hex
  have hn : sel.root.content.n = code.tiles.length := canonical_n sel.canonical
  have hmem := outgoing_mem_armFrom (canonical_cb hc) hA1 hlive (armFuel sel.root.content.n bay)
    (by unfold armFuel; simp [hn]) z hz'
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre
  exact List.mem_append_right _ hmem

/-- `outgoing_mem_pre` with the binders of the registered old occurrence `o`: its source is an
outgoing occurrence of owner `x`, with a registered dispatch `d` whose root carries it on `bay`
(`Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch`, case `b = bay`). -/
theorem registered_outgoing_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (o : cert.history.NonseedOccurrence) (z : Occurrence)
    (hreg : (cert.ancestry.registration o).source = .outgoing z)
    (hown : (cert.ancestry.registration o).source.owner = x)
    (src : cert.history.NonseedOccurrence)
        (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hsrc : (cert.ancestry.registration src).source = .dispatch d)
    (bay : Fin 3) (hO : O_at code hcode hseed d.source.root bay z) (fork : EntryRef)
    (hex : Nonempty (OutExit (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity))) :
    (cert.ancestry.registration o).source.move ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre
        sel bay fork := by
  rw [hreg] at hown ⊢
  exact outgoing_mem_pre cert sel src d hsrc z bay hO hown fork hex

end Registered

end Tile.Construction.Passes.Out.OutgoingSamePath

open Tile.Construction.Passes.Out.OutgoingSamePath in
#print axioms visit

open Tile.Construction.Passes.Out.OutgoingSamePath in
#print axioms piece_mem_pass

open Tile.Construction.Passes.Out.OutgoingSamePath in
#print axioms outgoing_mem_armFrom

open Tile.Construction.Passes.Out.OutgoingSamePath in
#print axioms outgoing_mem_pre

open Tile.Construction.Passes.Out.OutgoingSamePath in
#print axioms registered_outgoing_mem_pre



end

end

-- source: Tile.Construction.Intake.PreCompatible
section

set_option autoImplicit false

namespace Tile.Construction.Intake.PreCompatible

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

/-- Every old owner-x atom at a prefix site is a full original prefix move.
The actual target bond supplies the chosen bay's OUT exit internally. -/
theorem own_on_pre {G : (simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2)
    (hy : alpha.1 y = none) (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hbond : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e)
    (fork : EntryRef) (a : Tile.Construction.Intake.DeliveryLinks.Move)
    (ha : a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)
        (o : cert.history.NonseedOccurrence)
    (hown : (cert.ancestry.registration o).source.owner = sel.root.word.sender)
    (hpos : (cert.history.placement o).position = a.1) :
    ((cert.history.placement o).position, (cert.history.placement o).tile) ∈
      Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  have hx : (cert.ancestry.registration o).source.owner = Position.translate e.step y :=
    hown.trans sel.root_sender
  have hn := (cert.ancestry.registration o).node_eq
  cases hreg : (cert.ancestry.registration o).source with
  | receiver c r =>
      exact False.elim (Tile.Construction.Intake.OwnReceiverPreApart.receiver_pre_apart cert sel bay
          fork
        a ha o c r hreg hown hpos)
  | selectStation r choice =>
      exact Tile.Construction.Select.StationOnPre.selectStation_mem_pre cert sel bay fork hreg hx a
          ha hpos
  | selectReturn r choice =>
      have hs : r.word.sender = Position.translate e.step y := by rw [hreg] at hx; exact hx
      rw [hreg] at hn
      change (r.position,r.tile) = _ at hn
      rw [← hn]
      exact Tile.Construction.Select.ReturnSamePath.return_mem_pre cert sel bay fork hreg hs
  | dispatch d =>
      have hs : d.owner = Position.translate e.step y := by rw [hreg] at hx; exact hx
      rw [hreg] at hn
      change (d.position,d.tile) = _ at hn
      rw [← hn]
      exact Tile.Construction.Dispatch.OffTrunkArm.dispatch_site_mem cert sel bay fork hreg hs a ha
        ((congrArg Prod.fst hn).trans hpos).symm
  | outgoing z =>
      obtain ⟨src,d,b,hsrc,-,-,hO⟩ :=
        Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch cert.ancestry o
            z hreg
      by_cases hb : b = bay
      · subst b
        have hex := Tile.Construction.Intake.ProductiveOut.outExit_of_bond y e sel bay hface fork t
            ht hbond
        have hm := Tile.Construction.Passes.Out.OutgoingSamePath.registered_outgoing_mem_pre cert
            sel o z hreg hx
          src d hsrc bay hO fork hex
        rwa [(cert.ancestry.registration o).node_eq] at hm
      · exact False.elim (Tile.Construction.Intake.OwnOutgoingPreApart.outgoing_pre_apart cert sel
          bay fork
          a ha o z hreg hown src d b hsrc hO hb hpos)

/-- Exact bond-carrying PreCompatible, with the scoped intrinsic consistency
input as its sole remaining premise. No ownership or writer fact is assumed. -/
theorem preCompatible_of
    (hsite : ∀ {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
      (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
      alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
      (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
          (Position.translate e.step y) u)
      (bay : Fin 3), Tile.Construction.Model.ServiceInstallLayout.destination
          (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y →
      ∀ fork : EntryRef, Tile.Construction.Progress.ColoredOneStep.SiteConsistent
          (Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)) :
    Tile.Construction.Intake.DeliveryScriptLocal.PreCompatible code hcode hseed := by
  intro G alpha cert y hy e u sel bay hface t ht hbond fork a ha
  cases hG : G.1 a.1 with
  | none => exact Or.inl rfl
  | some occupied =>
    obtain ⟨o,hpos,htile,howner⟩ :=
      Tile.Construction.Tower.PreSeedForeignApart.occupant_own cert y hy e sel bay hface fork a ha
          hG
    have hmem := own_on_pre cert y hy e sel bay hface t ht hbond fork a ha o howner hpos
    have heq := hsite cert y hy e sel bay hface fork _ hmem a ha hpos
    right
    rw [← htile]
    exact congrArg some heq

end

end Tile.Construction.Intake.PreCompatible



end

-- source: Tile.Construction.Intake.NonseedDelivery
section

set_option autoImplicit false

namespace Tile.Construction.Intake.NonseedDelivery

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Intake.DeliveryScript Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide)

open Tile.Construction.Intake.DeliveryPrefixStock (pre)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
    Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- The exact colored-one-step field, with only the original scoped prefix
consistency input left. The complete receiver and ambient prefix are produced. -/
theorem colored_one_step_of_pre_site
    (hsite : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
      (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
      alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
      (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
          (Position.translate e.step y) u)
      (bay : Fin 3), destination (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y →
      ∀ fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef,
        Tile.Construction.Progress.ColoredOneStep.SiteConsistent (pre sel bay fork)) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      RelativeExtension code hcode hseed →
      Tile.Construction.Platform.Semantics.CertifiedSteps.HSE (LineageCertificate code hcode hseed)
          (@LineageEmb code hcode hseed) →
      Tile.Construction.Platform.Semantics.CertifiedSteps.Step (LineageCertificate code hcode hseed)
          (@LineageEmb code hcode hseed) := by
  apply Tile.Construction.Intake.DeliveryScript.colored_one_step_of_delivery
  intro _certificate _valid _hprefix _hheader _hkeys _hclosures _hresidue _hlft _htrv
    code hcode h1 hseed
  exact deliveryScript_of_prefix
    (Tile.Construction.Intake.PreCompatible.preCompatible_of (hsite code hcode h1 hseed))
    (hsite code hcode h1 hseed)

end

end Tile.Construction.Intake.NonseedDelivery



end

-- source: Tile.Construction.Platform.PointwiseUniversalReduction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.PointwiseUniversalReduction

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Platform.Semantics

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Stage 8 colored one-step lift, now produced from the complete original prefix
and receiver. The former ledger conclusion is unchanged. -/
theorem colored_one_step_proof :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      RelativeExtension code hcode hseed →
      CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) →
      CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) :=
  Tile.Construction.Intake.NonseedDelivery.colored_one_step_of_pre_site
    (by
      intro code hcode _h1 hseed G alpha cert y _hy e u sel bay _hface fork
      exact Tile.Construction.Arm.WholeArmConsistent.pre_siteConsistent sel bay fork)

end

end Tile.Construction.Platform.PointwiseUniversalReduction



end

section
universe u
open Tile in
open Tile.Construction in
open Tile.Construction.Platform in
open Tile.Construction.Platform.PointwiseUniversalReduction in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.DecoderWitness in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Platform.Semantics in
theorem solution :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      RelativeExtension code hcode hseed →
      CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) →
      CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) :=
  @Tile.Construction.Platform.PointwiseUniversalReduction.colored_one_step_proof
end
