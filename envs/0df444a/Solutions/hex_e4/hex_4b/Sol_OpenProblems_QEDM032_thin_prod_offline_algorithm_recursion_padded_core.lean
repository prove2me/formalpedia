-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_padded_core
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-03T22:59:30.505581+00:00
-- url     : https://prove2.me/submissions/cb0cff62-697c-4633-b8ca-4b885a65e823
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
import Definitions.hex_82.hex_13.Def_QED_M032_Banded
import Definitions.hex_55.hex_2e.Def_QED_M032_Setup
import Theorems.hex_81.hex_ac.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_padded_core_setup
import Theorems.hex_46.hex_3b.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_padded_core_recursion

/-!
# QED-M032: the arithmetic core from its setup phase and its recursion phase

This file proves `thin_prod_offline_algorithm_recursion_padded_core` from two children:

* `thin_prod_offline_algorithm_recursion_padded_core_setup` supplies a halt-free program that
  reads the banded layout and appends the encodings of two re-indexing maps with at least
  `goodSetCount` good sets, within `setupOps`;
* `thin_prod_offline_algorithm_recursion_padded_core_recursion` supplies a well-formed program
  that, started on that data, computes the band encodings, runs the pruned five-term recursion
  and outputs the requested entries, within `4 * leafOps + encodingOps + setupOps`.

The parent concatenates the two programs, relocates the jumps of the second past the first, and
adds the budgets.  The word-size transfer needs one extra observation: the setup encoding is the
banded layout followed by `L²` words, and `L² ≤ 2^S · |bandedEnc x|` for the fixed constant
`S = qedSlack c`, so the logarithm of the input length grows by at most `S + 1`.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-! ## Relocation and well-formedness -/

lemma relocProg_length (off : ℕ) (prog : List WRInstr) :
    (relocProg off prog).length = prog.length := by
  simp [relocProg]

lemma relocProg_getElem? (off : ℕ) (prog : List WRInstr) (i : ℕ) :
    (relocProg off prog)[i]? = (prog[i]?).map (shiftIns off) := by
  simp [relocProg]

lemma relocProg_getElem?_some (off : ℕ) (prog : List WRInstr) {i : ℕ} {ins : WRInstr}
    (h : prog[i]? = some ins) :
    (relocProg off prog)[i]? = some (shiftIns off ins) := by
  rw [relocProg_getElem?, h]
  rfl

lemma shiftIns_jumpTarget (off : ℕ) (ins : WRInstr) (t : ℕ)
    (h : wrJumpTarget ins = some t) :
    wrJumpTarget (shiftIns off ins) = some (t + off) := by
  cases ins <;> simp_all [wrJumpTarget, shiftIns]

lemma shiftIns_eq_halt_iff (off : ℕ) (ins : WRInstr) :
    shiftIns off ins = .halt ↔ ins = .halt := by
  cases ins <;> simp [shiftIns]

/-- The `halt` instruction is at the last index of a well-formed program. -/
lemma wf_last (prog : List WRInstr) (hWF : WFProg prog) :
    prog[prog.length - 1]? = some .halt := by
  have h := hWF.2
  simpa [List.getLast?_eq_getElem?] using h

lemma wf_length_pos {prog : List WRInstr} (hWF : WFProg prog) : 0 < prog.length := by
  cases prog with
  | nil => simp [WFProg] at hWF
  | cons a l => simp

lemma getElem?_some_lt {prog : List WRInstr} {i : ℕ} {ins : WRInstr}
    (h : prog[i]? = some ins) : i < prog.length := by
  by_contra hge
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

/-- In a well-formed program, the successor of a non-`halt` instruction stays inside. -/
lemma wf_succ_lt (prog : List WRInstr) (hWF : WFProg prog) {i : ℕ} {ins : WRInstr}
    (hi : prog[i]? = some ins) (hne : ins ≠ .halt) :
    i + 1 < prog.length := by
  have hi' := getElem?_some_lt hi
  by_contra h
  have hlen : i + 1 = prog.length := by omega
  have hlast := wf_last prog hWF
  rw [← hlen] at hlast
  simp only [Nat.add_sub_cancel] at hlast
  rw [hi] at hlast
  simp only [Option.some.injEq] at hlast
  exact hne hlast

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma placed_getElem? (A B P : List WRInstr) (pre : ℕ) (hA : A.length = pre)
    {i : ℕ} (hi : i < P.length) {ins : WRInstr} (hins : P[i]? = some ins) :
    (A ++ (relocProg pre P ++ B))[pre + i]? = some (shiftIns pre ins) := by
  rw [List.getElem?_append_right (by simp only [hA]; omega)]
  rw [show pre + i - A.length = i by simp only [hA]; omega]
  rw [List.getElem?_append_left (by simp only [relocProg_length]; omega)]
  exact relocProg_getElem?_some pre P hins

lemma placed_step_nonhalt (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (hWF : WFProg P) (s : WRCfg) (hpc : s.pc < P.length) {ins : WRInstr}
    (hins : P[s.pc]? = some ins) (hne : ins ≠ .halt) :
    wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }
      = { wrStep P w (fun _ => 0) s with pc := pre + (wrStep P w (fun _ => 0) s).pc } := by
  have hplaced := placed_getElem? A B P pre hA hpc hins
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only at hpc hins hplaced ⊢
  cases ins with
  | const d c => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | load d a => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | store a r => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | add d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | sub d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | mul d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | div d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | band d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | bor d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | bxor d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | shl d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | shr d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | rand d => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | halt => exact absurd rfl hne
  | jmp t =>
    have ht : t < P.length := hWF.1 pc (.jmp t) t hins rfl
    simp only [wrStep, hins, hplaced, shiftIns]
    congr 1
    omega
  | jz a t =>
    have ht : t < P.length := hWF.1 pc (.jz a t) t hins rfl
    simp only [wrStep, hins, hplaced, shiftIns]
    split <;> simp <;> omega
  | jlt a b t =>
    have ht : t < P.length := hWF.1 pc (.jlt a b t) t hins rfl
    simp only [wrStep, hins, hplaced, shiftIns]
    split <;> simp <;> omega

lemma placed_step_halt (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (s : WRCfg) (hpc : s.pc < P.length)
    (hins : P[s.pc]? = some .halt) :
    WRHalted (A ++ (relocProg pre P ++ B))
        (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }) ∧
      (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }).reg
        = (wrStep P w (fun _ => 0) s).reg ∧
      (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }).mem
        = (wrStep P w (fun _ => 0) s).mem ∧
      (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }).rc
        = (wrStep P w (fun _ => 0) s).rc := by
  have hplaced := placed_getElem? A B P pre hA hpc hins
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only at hpc hins hplaced ⊢
  simp only [wrStep, hins, hplaced, shiftIns]
  refine ⟨?_, trivial, trivial, trivial⟩
  unfold WRHalted
  simp

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma wf_step_pc_le (P : List WRInstr) (hWF : WFProg P) (w : ℕ) (s : WRCfg)
    (hs : s.pc ≤ P.length) :
    (wrStep P w (fun _ => 0) s).pc ≤ P.length := by
  by_cases hlt : s.pc < P.length
  · obtain ⟨ins, hins⟩ : ∃ ins, P[s.pc]? = some ins := by
      cases h : P[s.pc]? with
      | none =>
        exfalso
        have := List.getElem?_eq_none_iff.mp h
        omega
      | some ins => exact ⟨ins, rfl⟩
    cases ins with
    | const d c =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | load d a =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | store a r =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | add d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | sub d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | mul d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | div d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | band d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | bor d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | bxor d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | shl d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | shr d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | rand d =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | halt =>
      simp [wrStep, hins]
    | jmp t =>
      have ht : t < P.length := hWF.1 s.pc (.jmp t) t hins rfl
      simp [wrStep, hins]; omega
    | jz a t =>
      have ht : t < P.length := hWF.1 s.pc (.jz a t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins (by simp : (WRInstr.jz a t) ≠ .halt)
      simp only [wrStep, hins]
      split <;> omega
    | jlt a b t =>
      have ht : t < P.length := hWF.1 s.pc (.jlt a b t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins (by simp : (WRInstr.jlt a b t) ≠ .halt)
      simp only [wrStep, hins]
      split <;> omega
  · have hnone : P[s.pc]? = none := List.getElem?_eq_none (by omega)
    simp [wrStep, hnone]
    omega

lemma wf_iterate_pc_le (P : List WRInstr) (hWF : WFProg P) (w : ℕ) (s : WRCfg)
    (hs : s.pc ≤ P.length) (t : ℕ) :
    ((wrStep P w (fun _ => 0))^[t] s).pc ≤ P.length := by
  induction t generalizing s with
  | zero => simpa using hs
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (wf_step_pc_le P hWF w s hs)

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma wf_step_eq_length_iff (P : List WRInstr) (hWF : WFProg P) (w : ℕ) (s : WRCfg)
    {ins : WRInstr} (hins : P[s.pc]? = some ins) :
    (wrStep P w (fun _ => 0) s).pc = P.length ↔ ins = .halt := by
  constructor
  · intro h
    by_contra hne
    cases ins with
    | const d c =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | load d a =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | store a r =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | add d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | sub d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | mul d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | div d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | band d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | bor d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | bxor d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | shl d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | shr d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | rand d =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | jmp t =>
      have ht : t < P.length := hWF.1 s.pc (.jmp t) t hins rfl
      simp [wrStep, hins] at h; omega
    | jz a t =>
      have ht : t < P.length := hWF.1 s.pc (.jz a t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins hne
      simp only [wrStep, hins] at h
      split at h <;> omega
    | jlt a b t =>
      have ht : t < P.length := hWF.1 s.pc (.jlt a b t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins hne
      simp only [wrStep, hins] at h
      split at h <;> omega
    | halt => exact absurd rfl hne
  · intro h
    subst h
    simp [wrStep, hins]

lemma wrStep_halted (prog : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg)
    (hs : WRHalted prog s) : wrStep prog w tape s = s := by
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only [wrStep, WRHalted] at hs ⊢
  rw [List.getElem?_eq_none hs]

lemma iterate_halted {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg}
    (hs : WRHalted prog s) (t : ℕ) :
    (wrStep prog w tape)^[t] s = s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, wrStep_halted _ _ _ _ hs]

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

/-- Simulation invariant for a program placed after a prefix. -/
def SimInv (A B P : List WRInstr) (pre w t : ℕ) (s : WRCfg) : Prop :=
  let c := (wrStep P w (fun _ => 0))^[t] s
  let d := (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0))^[t] { s with pc := pre + s.pc }
  c.pc ≤ P.length ∧
    (c.pc < P.length → d = { c with pc := pre + c.pc }) ∧
    (c.pc = P.length →
      WRHalted (A ++ (relocProg pre P ++ B)) d ∧
        d.reg = c.reg ∧ d.mem = c.mem ∧ d.rc = c.rc)

lemma simInv_induction (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (hWF : WFProg P) :
    ∀ (t : ℕ) (s : WRCfg), s.pc < P.length → SimInv A B P pre w t s := by
  intro t
  induction t with
  | zero =>
    intro s hs
    unfold SimInv
    dsimp only
    simp only [Function.iterate_zero_apply]
    refine ⟨by omega, ?_, ?_⟩
    · simp
    · intro h; omega
  | succ t ih =>
    intro s hs
    obtain ⟨ins, hins⟩ : ∃ ins, P[s.pc]? = some ins := by
      cases h : P[s.pc]? with
      | none =>
        exfalso
        have := List.getElem?_eq_none_iff.mp h
        omega
      | some ins => exact ⟨ins, rfl⟩
    by_cases hhalt : ins = .halt
    · subst hhalt
      have hc1 : (wrStep P w (fun _ => 0) s).pc = P.length := by
        simp [wrStep, hins]
      have hd1 := placed_step_halt A B P pre w hA s hs hins
      unfold SimInv
      dsimp only
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hc1halt : WRHalted P (wrStep P w (fun _ => 0) s) := by
        unfold WRHalted; omega
      rw [iterate_halted hc1halt t, iterate_halted hd1.1 t]
      refine ⟨by omega, ?_, ?_⟩
      · intro h; omega
      · intro h
        exact ⟨hd1.1, hd1.2.1, hd1.2.2.1, hd1.2.2.2⟩
    · have hc1lt : (wrStep P w (fun _ => 0) s).pc < P.length := by
        have hle := wf_step_pc_le P hWF w s (by omega)
        have hne : (wrStep P w (fun _ => 0) s).pc ≠ P.length := by
          intro h
          exact hhalt ((wf_step_eq_length_iff P hWF w s hins).mp h)
        omega
      have hd1 := placed_step_nonhalt A B P pre w hA hWF s hs hins hhalt
      unfold SimInv
      dsimp only
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hd1]
      exact ih (wrStep P w (fun _ => 0) s) hc1lt

lemma runsFrom_place (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (hWF : WFProg P) (s : WRCfg) (t : ℕ) (out : List ℕ)
    (hs : s.pc < P.length) (h : RunsFrom P w s t out) :
    RunsFrom (A ++ (relocProg pre P ++ B)) w { s with pc := pre + s.pc } t out := by
  obtain ⟨hhalt, hout⟩ := h
  have hsim := simInv_induction A B P pre w hA hWF t s hs
  unfold SimInv at hsim
  dsimp only at hsim
  obtain ⟨hle, hlt, heq⟩ := hsim
  have hcpc : ((wrStep P w (fun _ => 0))^[t] s).pc = P.length := by
    have := hhalt
    unfold WRHalted at this
    omega
  obtain ⟨hdhalt, hdreg, hdmem, hdrc⟩ := heq hcpc
  refine ⟨hdhalt, ?_⟩
  unfold wrOutput
  rw [hdreg, hdmem]
  exact hout

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032
noncomputable section

/-! ### Output projections -/

lemma wrOutput_length (s : WRCfg) : (wrOutput s).length = s.reg 0 := by
  simp [wrOutput]

lemma wrOutput_getD (s : WRCfg) {a : ℕ} (ha : a < (wrOutput s).length) :
    s.mem a = (wrOutput s).getD a 0 := by
  have hlen : a < s.reg 0 := by rwa [wrOutput_length] at ha
  unfold wrOutput at ha ⊢
  rw [List.getD_eq_getElem _ _ ha, List.getElem_map, List.getElem_range]

/-! ### Running a halt-free prefix -/

lemma wrStep_append_left {Q rest : List WRInstr} {w : ℕ} {s : WRCfg}
    (h : s.pc < Q.length) (hno : ∀ ins, Q[s.pc]? = some ins → ins ≠ .halt) :
    wrStep (Q ++ rest) w (fun _ => 0) s = wrStep Q w (fun _ => 0) s := by
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only at h ⊢
  have hget : (Q ++ rest)[pc]? = Q[pc]? := List.getElem?_append_left h
  cases hq : Q[pc]? with
  | none => simp [wrStep, hget, hq]
  | some ins =>
      have hne := hno ins hq
      cases ins <;> simp_all [wrStep, hget, hq]

lemma runs_append_of_lt {Q rest : List WRInstr} {w : ℕ} {s : WRCfg}
    (hno : ∀ (i : ℕ) (ins : WRInstr), Q[i]? = some ins → ins ≠ .halt) :
    ∀ t, (∀ j, j < t → ((wrStep Q w (fun _ => 0))^[j] s).pc < Q.length) →
      (wrStep (Q ++ rest) w (fun _ => 0))^[t] s = (wrStep Q w (fun _ => 0))^[t] s
  | 0, _ => rfl
  | t + 1, h => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [runs_append_of_lt hno t (fun j hj => h j (by omega))]
      have hpc := h t (by omega)
      have hins : ∃ ins, Q[((wrStep Q w (fun _ => 0))^[t] s).pc]? = some ins := by
        cases hq : Q[((wrStep Q w (fun _ => 0))^[t] s).pc]? with
        | none =>
            exfalso
            have := List.getElem?_eq_none_iff.mp hq
            omega
        | some ins => exact ⟨ins, rfl⟩
      obtain ⟨ins, hins⟩ := hins
      exact wrStep_append_left hpc (fun ins' h' => hno _ ins' h')

/-! ### The composite program -/

lemma wrJumpTarget_shiftIns (off : ℕ) (ins : WRInstr) :
    wrJumpTarget (shiftIns off ins) = (wrJumpTarget ins).map (fun t => t + off) := by
  cases ins <;> simp [wrJumpTarget, shiftIns]

lemma wfProg_append_reloc {Q P : List WRInstr} (hQ : WFProgNoHalt Q) (hP : WFProg P) :
    WFProg (Q ++ relocProg Q.length P) := by
  constructor
  · intro i ins t hi ht
    by_cases hlt : i < Q.length
    · have hins : Q[i]? = some ins := by
        rw [← List.getElem?_append_left hlt]
        exact hi
      have := hQ.1 i ins t hins ht
      simp only [List.length_append, relocProg_length]
      omega
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [relocProg_getElem?, Option.map_eq_some_iff] at hi
      obtain ⟨ins', hins', rfl⟩ := hi
      rw [wrJumpTarget_shiftIns, Option.map_eq_some_iff] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      have := hP.1 _ ins' t' hins' ht'
      simp only [List.length_append, relocProg_length]
      omega
  · rw [List.getLast?_append]
    have hlast : (relocProg Q.length P).getLast? = some .halt := by
      rw [show relocProg Q.length P = P.map (shiftIns Q.length) from rfl]
      rw [List.getLast?_map, hP.2]
      rfl
    rw [hlast]
    simp

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032
noncomputable section

lemma wrBudget_add {C1 C2 T1 T2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) :
    wrBudget C1 T1 + wrBudget C2 T2 ≤ wrBudget (C1 + C2 + 1) (T1 + T2) := by
  unfold wrBudget
  have h1 : (Nat.floor (C1 * T1 + C1) : ℝ) ≤ C1 * T1 + C1 := Nat.floor_le (by positivity)
  have h2 : (Nat.floor (C2 * T2 + C2) : ℝ) ≤ C2 * T2 + C2 := Nat.floor_le (by positivity)
  have h3 : ((Nat.floor ((C1 + C2 + 1) * (T1 + T2) + (C1 + C2 + 1)) : ℕ) : ℝ) ≥
      (C1 + C2 + 1) * (T1 + T2) + (C1 + C2 + 1) - 1 := by
    have := Nat.sub_one_lt_floor ((C1 + C2 + 1) * (T1 + T2) + (C1 + C2 + 1))
    linarith
  have hmain : ((Nat.floor (C1 * T1 + C1) + Nat.floor (C2 * T2 + C2) : ℕ) : ℝ) ≤
      ((Nat.floor ((C1 + C2 + 1) * (T1 + T2) + (C1 + C2 + 1)) : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hmain

/-- A halted run stays within any larger budget. -/
lemma RunsFrom.mono {prog : List WRInstr} {w : ℕ} {s : WRCfg} {t₁ t₂ : ℕ}
    {out : List ℕ} (h : RunsFrom prog w s t₁ out) (ht : t₁ ≤ t₂) :
    RunsFrom prog w s t₂ out := by
  obtain ⟨hhalt, hout⟩ := h
  have hstep : ∀ k, (wrStep prog w (fun _ => 0))^[k]
      ((wrStep prog w (fun _ => 0))^[t₁] s)
      = (wrStep prog w (fun _ => 0))^[t₁] s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, wrStep_halted prog w (fun _ => 0) _ hhalt]
  have hEq : (wrStep prog w (fun _ => 0))^[t₂] s
      = (wrStep prog w (fun _ => 0))^[t₁] s := by
    conv_lhs => rw [← Nat.sub_add_cancel ht]
    rw [Function.iterate_add_apply, hstep]
  constructor
  · rw [hEq]; exact hhalt
  · rw [hEq]; exact hout

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032
noncomputable section

/-! ### The logarithm of the setup length -/

/-- `qedSlack c` is a fixed natural that dominates the square of the ceiling of `c`. -/
def qedSlack (c : ℝ) : ℕ := max 4 (2 * Nat.ceil c)

lemma four_le_qedSlack (c : ℝ) : 4 ≤ qedSlack c := le_max_left _ _

lemma ceil_le_two_pow_qedSlack (c : ℝ) : (Nat.ceil c) ^ 2 ≤ 2 ^ (qedSlack c) := by
  have h1 : Nat.ceil c ≤ 2 ^ Nat.ceil c := by
    have h := Nat.lt_two_pow_self (n := Nat.ceil c)
    omega
  have h2 : (Nat.ceil c) ^ 2 ≤ (2 ^ Nat.ceil c) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (2 ^ Nat.ceil c) ^ 2 = 2 ^ (2 * Nat.ceil c) := by
    rw [← pow_mul]
    congr 1
    omega
  have h4 : 2 ^ (2 * Nat.ceil c) ≤ 2 ^ (qedSlack c) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  calc (Nat.ceil c) ^ 2 ≤ (2 ^ Nat.ceil c) ^ 2 := h2
    _ = 2 ^ (2 * Nat.ceil c) := h3
    _ ≤ 2 ^ (qedSlack c) := h4

lemma levelCount_le_ceil_mul (c : ℝ) (hc : 0 ≤ c) (D : ℕ) :
    levelCount c D ≤ Nat.ceil c * (padLevel D + 1) := by
  unfold levelCount
  apply Nat.ceil_le.mpr
  have h1 : c * (padLevel D : ℝ) ≤ c * ((padLevel D : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (padLevel D)]
  have h2 : c * ((padLevel D : ℝ) + 1) ≤ (Nat.ceil c : ℝ) * ((padLevel D : ℝ) + 1) := by
    have hc' : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have hm : (0 : ℝ) ≤ (padLevel D : ℝ) + 1 := by positivity
    nlinarith
  have h3 : ((Nat.ceil c * (padLevel D + 1) : ℕ) : ℝ) =
      (Nat.ceil c : ℝ) * ((padLevel D : ℝ) + 1) := by push_cast; ring
  linarith

lemma padLevel_sq_le_four_pow (m : ℕ) (hm : 1 ≤ m) : (m + 1) ^ 2 ≤ 4 ^ m := by
  have h1 : m + 1 ≤ 2 ^ m := by
    have h := Nat.lt_two_pow_self (n := m)
    omega
  have h2 : (m + 1) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (2 ^ m) ^ 2 = 4 ^ m := by
    rw [← pow_mul, show m * 2 = 2 * m by omega, pow_mul]
    norm_num
  rw [h3] at h2
  exact h2

lemma levelCount_sq_le_slack_mul_padDim (c : ℝ) (hc : 1 < c) (D : ℕ) :
    (levelCount c D) ^ 2 ≤ 2 ^ (qedSlack c) * padDim D := by
  have hL := levelCount_le_ceil_mul c (by linarith : (0:ℝ) ≤ c) D
  have hm : 1 ≤ padLevel D := by
    unfold padLevel
    split <;> omega
  have hsq := padLevel_sq_le_four_pow (padLevel D) hm
  have hc2 := ceil_le_two_pow_qedSlack c
  calc (levelCount c D) ^ 2 ≤ (Nat.ceil c * (padLevel D + 1)) ^ 2 :=
        Nat.pow_le_pow_left hL 2
    _ = (Nat.ceil c) ^ 2 * (padLevel D + 1) ^ 2 := by ring
    _ ≤ 2 ^ (qedSlack c) * 4 ^ (padLevel D) := Nat.mul_le_mul hc2 hsq
    _ = 2 ^ (qedSlack c) * padDim D := by rw [padDim]

/-- A small power-of-two inequality. -/
lemma two_pow_add_two_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ k + 2 ≤ 2 ^ (k + 1) := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [pow_succ]
  have h3 : 2 ^ k * 2 = 2 ^ k + 2 ^ k := by ring
  rw [h3]
  exact Nat.add_le_add_left h2 _

/-- The logarithm of a product with a fixed power of two. -/
lemma log_two_pow_mul (k m : ℕ) (hm : m ≠ 0) :
    Nat.log 2 (2 ^ k * m) = Nat.log 2 m + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    rw [show 2 ^ k * 2 * m = (2 ^ k * m) * 2 by ring]
    rw [Nat.log_mul_base (by norm_num) (by positivity)]
    rw [ih]
    ring

/-- A padded instance has a positive number of rows. -/
lemma padInst_N_pos {ε : ℝ} {K : ℕ} (x : PadInst ε K) (hε : 0 < ε) : 1 ≤ x.N := by
  rcases Nat.eq_zero_or_pos x.N with h0 | hpos
  · exfalso
    have hle : (x.D : ℝ) ≤ 4 * (x.N : ℝ) ^ ε := x.hD.2
    rw [h0] at hle
    simp only [Nat.cast_zero, Real.zero_rpow (ne_of_gt hε)] at hle
    have h1 : (1 : ℝ) ≤ (x.D : ℝ) := by exact_mod_cast x.hD.1
    linarith
  · exact hpos

/-- The encoding of the instance has at least `D` words. -/
lemma padInst_D_le_enc_length {ε : ℝ} {K : ℕ} (x : PadInst ε K) (hε : 0 < ε) :
    x.D ≤ (bandedEnc x).length := by
  have hN : 1 ≤ x.N := padInst_N_pos x hε
  rw [bandedEnc_length, PadInst.enc]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range, wrPairs_length]
  have hD1 : 1 ≤ x.D := x.hD.1
  have hND : x.D ≤ x.N * x.D := Nat.le_mul_of_pos_left _ hN
  omega

end
end OpenProblems.QEDM032

open OpenProblems.QEDM032

theorem solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProg A.prog ∧
      ∀ (x : PadInst ε K) (w : ℕ) (s : WRCfg),
        ReadyInput A.wc w (bandedEnc x) s →
        ∃ out : List ℕ,
          RunsFrom A.prog w s
            (wrBudget C (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
              2 * setupOps c x.N x.D x.pairs.length)) out ∧
          (PadProd ε K).Correct x out := by
  intro K
  obtain ⟨A1, C1, hC1, hWF1, h1⟩ :=
    thin_prod_offline_algorithm_recursion_padded_core_setup ε c y γ hε hc hy0 hy1 hf hb hγ
      hγg hγε K
  obtain ⟨A2, C2, hC2, hWF2, h2⟩ :=
    thin_prod_offline_algorithm_recursion_padded_core_recursion ε c y γ hε hc hy0 hy1 hf hb
      hγ hγg hγε K
  refine ⟨⟨A1.prog ++ relocProg A1.prog.length A2.prog,
      max A1.wc ((qedSlack c + 4) * A2.wc + (qedSlack c + 3))⟩,
    C1 + C2 + 1, by positivity, wfProg_append_reloc hWF1 hWF2, ?_⟩
  intro x w s hs
  have hs1 : ReadyInput A1.wc w (bandedEnc x) s := by
    obtain ⟨hL, hpc, hreg, hmem, hfit⟩ := hs
    refine ⟨?_, hpc, hreg, hmem, hfit⟩
    have hle : A1.wc + 1 ≤ max A1.wc ((qedSlack c + 4) * A2.wc + (qedSlack c + 3)) + 1 := by
      omega
    exact le_trans (Nat.mul_le_mul_right _ hle) hL
  obtain ⟨t, e, ht, hthrough, hsetup, hfit1⟩ := h1 x w s hs1
  set s1 : WRCfg := (wrStep A1.prog w (fun _ => 0))^[t] s with hs1def
  have hpc1 : s1.pc = A1.prog.length := hthrough.1
  have hout1' : wrOutput s1 = e := hthrough.2.2
  have hlen1 : s1.reg 0 = e.length := by
    rw [← hout1', wrOutput_length]
  -- the length and logarithm bounds
  set E : ℕ := (bandedEnc x).length with hEdef
  set S : ℕ := qedSlack c with hSdef
  set K : ℕ := S + 2 with hKdef
  have hlenE : e.length ≤ E + (levelCount c x.D) ^ 2 := QEDIsSetup.length_le hc hsetup
  have hpadDim_le : padDim x.D ≤ 2 * E := by
    have h1 : padDim x.D ≤ 4 * x.D := padDim_le_four_mul x.D x.hD.1
    have hN : 1 ≤ x.N := padInst_N_pos x hε
    have hE : E = 3 + x.N * x.D + x.D * x.N + 2 * x.pairs.length := by
      rw [hEdef, bandedEnc_length, PadInst.enc]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, wrPairs_length]
    rw [hE]
    nlinarith
  have hLsq : (levelCount c x.D) ^ 2 ≤ 2 ^ K * E := by
    have h1 := levelCount_sq_le_slack_mul_padDim c hc x.D
    have h2 : 2 ^ S * padDim x.D ≤ 2 ^ S * (2 * E) := Nat.mul_le_mul_left _ hpadDim_le
    have h3 : 2 ^ S * (2 * E) = 2 ^ (S + 1) * E := by
      rw [pow_succ]
      ring
    have h4 : 2 ^ (S + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (levelCount c x.D) ^ 2 ≤ 2 ^ S * padDim x.D := h1
      _ ≤ 2 ^ S * (2 * E) := h2
      _ = 2 ^ (S + 1) * E := h3
      _ ≤ 2 ^ K * E := Nat.mul_le_mul_right _ h4
  have hlen2 : e.length + 1 ≤ 2 ^ (K + 1) * (E + 1) := by
    have h2K : 2 ≤ 2 ^ K := by
      have h1 : 1 ≤ K := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) h1
    have hstep1 : e.length + 1 ≤ E + 2 ^ K * E + 1 := by omega
    have hstep2 : E + 2 ^ K * E + 1 ≤ (2 ^ K + 2) * (E + 1) := by
      have h2 : (0 : ℕ) ≤ 2 ^ K := Nat.zero_le _
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have hstep3 : 2 ^ K + 2 ≤ 2 ^ (K + 1) := two_pow_add_two_le (by omega : 1 ≤ K)
    have hstep4 : (2 ^ K + 2) * (E + 1) ≤ 2 ^ (K + 1) * (E + 1) :=
      Nat.mul_le_mul_right _ hstep3
    omega
  have hlog : Nat.log 2 (e.length + 1) ≤ Nat.log 2 (E + 1) + (K + 1) := by
    have hmono : Nat.log 2 (e.length + 1) ≤ Nat.log 2 (2 ^ (K + 1) * (E + 1)) :=
      Nat.log_mono_right hlen2
    have hEq : Nat.log 2 (2 ^ (K + 1) * (E + 1)) = Nat.log 2 (E + 1) + (K + 1) :=
      log_two_pow_mul (K + 1) (E + 1) (by omega)
    rw [hEq] at hmono
    exact hmono
  have hready : ReadyInput A2.wc w e { s1 with pc := 0 } := by
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · -- word size
      have hL : (max A1.wc ((K + 2) * A2.wc + (K + 1)) + 1) *
          (Nat.log 2 (E + 1) + 1) ≤ w := by
        simpa [E, K, S] using hs.1
      have hwc : (K + 2) * (A2.wc + 1) ≤
          max A1.wc ((K + 2) * A2.wc + (K + 1)) + 1 := by
        have h1 : (K + 2) * (A2.wc + 1) = (K + 2) * A2.wc + (K + 2) := by ring
        have h2 : (K + 2) * A2.wc + (K + 2) ≤ (K + 2) * A2.wc + (K + 1) + 1 := by omega
        have h3 : (K + 2) * A2.wc + (K + 1) ≤
            max A1.wc ((K + 2) * A2.wc + (K + 1)) := le_max_right _ _
        omega
      have hstep : (A2.wc + 1) * (Nat.log 2 (e.length + 1) + 1) ≤
          (K + 2) * (A2.wc + 1) * (Nat.log 2 (E + 1) + 1) := by
        have h1 : Nat.log 2 (e.length + 1) + 1 ≤ Nat.log 2 (E + 1) + (K + 2) := by omega
        have h2 : (A2.wc + 1) * (Nat.log 2 (e.length + 1) + 1) ≤
            (A2.wc + 1) * (Nat.log 2 (E + 1) + (K + 2)) :=
          Nat.mul_le_mul_left _ h1
        have h3 : Nat.log 2 (E + 1) + (K + 2) ≤
            (K + 2) * (Nat.log 2 (E + 1) + 1) := by
          have h4 : (K + 2) * (Nat.log 2 (E + 1) + 1) =
              (K + 2) * Nat.log 2 (E + 1) + (K + 2) := by ring
          rw [h4]
          have h5 : Nat.log 2 (E + 1) ≤ (K + 2) * Nat.log 2 (E + 1) := by
            calc Nat.log 2 (E + 1) = 1 * Nat.log 2 (E + 1) := by ring
              _ ≤ (K + 2) * Nat.log 2 (E + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        have h4 := Nat.mul_le_mul_left (A2.wc + 1) h3
        calc (A2.wc + 1) * (Nat.log 2 (e.length + 1) + 1)
            ≤ (A2.wc + 1) * (Nat.log 2 (E + 1) + (K + 2)) := h2
          _ ≤ (A2.wc + 1) * ((K + 2) * (Nat.log 2 (E + 1) + 1)) := h4
          _ = (K + 2) * (A2.wc + 1) * (Nat.log 2 (E + 1) + 1) := by ring
      calc (A2.wc + 1) * (Nat.log 2 (e.length + 1) + 1)
          ≤ (K + 2) * (A2.wc + 1) * (Nat.log 2 (E + 1) + 1) := hstep
        _ ≤ (max A1.wc ((K + 2) * A2.wc + (K + 1)) + 1) *
              (Nat.log 2 (E + 1) + 1) := Nat.mul_le_mul_right _ hwc
        _ ≤ w := hL
    · -- register 0 holds the length
      show s1.reg 0 = e.length
      rw [hlen1]
    · -- the input is in memory
      intro a ha
      show s1.mem a = e.getD a 0
      have ha' : a < (wrOutput s1).length := by
        rw [hout1']; exact ha
      have h := wrOutput_getD s1 ha'
      rwa [hout1'] at h
    · -- the input words fit
      intro a ha
      show s1.mem a < 2 ^ w
      have ha' : a < (wrOutput s1).length := by
        rw [hout1']; exact ha
      have hmem : s1.mem a = e.getD a 0 := by
        have h := wrOutput_getD s1 ha'
        rwa [hout1'] at h
      rw [hmem]
      rw [List.getD_eq_getElem _ _ ha]
      exact hfit1 _ (List.getElem_mem ha)
  obtain ⟨out2, hrun2, hcorr2⟩ := h2 x w e { s1 with pc := 0 } hsetup hready
  have hplace := runsFrom_place A1.prog [] A2.prog A1.prog.length w (by rfl) hWF2
    { s1 with pc := 0 }
    (wrBudget C2 (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
      setupOps c x.N x.D x.pairs.length)) out2
    (by simpa using wf_length_pos hWF2) hrun2
  have hplace' : RunsFrom (A1.prog ++ relocProg A1.prog.length A2.prog) w s1
      (wrBudget C2 (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
        setupOps c x.N x.D x.pairs.length)) out2 := by
    have hstart : ({ { s1 with pc := 0 } with pc := A1.prog.length + 0 } : WRCfg) = s1 := by
      rw [Nat.add_zero]
      rw [← hpc1]
    rw [hstart] at hplace
    simpa using hplace
  have hno : ∀ (i : ℕ) (ins : WRInstr), A1.prog[i]? = some ins → ins ≠ .halt := hWF1.2
  have hcomp : (wrStep (A1.prog ++ relocProg A1.prog.length A2.prog) w (fun _ => 0))^[t]
      s = s1 := by
    rw [runs_append_of_lt hno t (fun j hj => hthrough.2.1 j hj)]
  have hT1 : 0 ≤ setupOps c x.N x.D x.pairs.length := by
    unfold setupOps
    positivity
  have hT2 : 0 ≤ 4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
      setupOps c x.N x.D x.pairs.length := by
    unfold leafOps encodingOps setupOps
    positivity
  have hbudget : t + wrBudget C2 (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
      setupOps c x.N x.D x.pairs.length) ≤
      wrBudget (C1 + C2 + 1) (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
        2 * setupOps c x.N x.D x.pairs.length) := by
    have hb := wrBudget_add (le_of_lt hC1) (le_of_lt hC2) hT1 hT2
    have hsum : setupOps c x.N x.D x.pairs.length +
        (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
          setupOps c x.N x.D x.pairs.length) =
        4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
          2 * setupOps c x.N x.D x.pairs.length := by ring
    rw [← hsum]
    exact le_trans (Nat.add_le_add_right ht _) hb
  have hrun : RunsFrom (A1.prog ++ relocProg A1.prog.length A2.prog) w s
      (t + wrBudget C2 (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
        setupOps c x.N x.D x.pairs.length)) out2 := by
    constructor
    · have heq : (wrStep (A1.prog ++ relocProg A1.prog.length A2.prog) w (fun _ => 0))^[t +
          wrBudget C2 (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
            setupOps c x.N x.D x.pairs.length)] s =
          (wrStep (A1.prog ++ relocProg A1.prog.length A2.prog) w (fun _ => 0))^[
            wrBudget C2 (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
              setupOps c x.N x.D x.pairs.length)] s1 := by
        rw [Nat.add_comm t, Function.iterate_add_apply, hcomp]
      rw [heq]
      exact hplace'.1
    · have heq : (wrStep (A1.prog ++ relocProg A1.prog.length A2.prog) w (fun _ => 0))^[t +
          wrBudget C2 (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
            setupOps c x.N x.D x.pairs.length)] s =
          (wrStep (A1.prog ++ relocProg A1.prog.length A2.prog) w (fun _ => 0))^[
            wrBudget C2 (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
              setupOps c x.N x.D x.pairs.length)] s1 := by
        rw [Nat.add_comm t, Function.iterate_add_apply, hcomp]
      rw [heq]
      exact hplace'.2
  exact ⟨out2, RunsFrom.mono hrun hbudget, hcorr2⟩
