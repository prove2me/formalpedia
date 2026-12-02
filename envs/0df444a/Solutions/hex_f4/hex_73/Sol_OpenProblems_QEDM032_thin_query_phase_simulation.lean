-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_query_phase_simulation
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-02T02:23:03.641561+00:00
-- url     : https://prove2.me/submissions/6f986db3-41a3-4be9-9834-b5c7d3d1f928

import Mathlib
import Definitions.hex_5a.hex_ac.Def_QED_M032_DS

/-!
QED-M032: program-level simulation of the online data structure by a batch program.

If a word-RAM program `A` solves the online thin-query problem (preprocessing on the full
encoding, then one phase per requested pair), and `A` is memory-safe above
`B = 4 * input.length + 100`, then there is a single batch program `A'` which, on the full
encoding, reproduces all the per-query outputs in one run.  Its running time is bounded by the
sum of the preprocessing and query times plus `O(input length + number of pairs)`: the program
keeps the pair list and the collected answers above `B`, where the simulated program provably
neither reads nor writes (reads above `B` are replaced by zero, which is exactly the value the
data structure sees in the pristine run; writes above `B` are excluded by `MemSafe`).

This is the combinatorial core of the passage from the data-structure form (Majdoddin,
arXiv:2610.17420, Theorem 24) to the prescribed-entries form (Theorem 25).
-/

namespace OpenProblems.QEDM032

noncomputable section

set_option maxHeartbeats 1000000


/-! ### Register bookkeeping -/

/-- All register indices mentioned by an instruction. -/
def instrRegs : WRInstr → List ℕ
  | .const d _ => [d]
  | .load d a => [d, a]
  | .store a s => [a, s]
  | .add d a b => [d, a, b]
  | .sub d a b => [d, a, b]
  | .mul d a b => [d, a, b]
  | .div d a b => [d, a, b]
  | .band d a b => [d, a, b]
  | .bor d a b => [d, a, b]
  | .bxor d a b => [d, a, b]
  | .shl d a b => [d, a, b]
  | .shr d a b => [d, a, b]
  | .jmp _ => []
  | .jz a _ => [a]
  | .jlt a b _ => [a, b]
  | .rand d => [d]
  | .halt => []

/-- Largest register index mentioned by a program. -/
def maxReg (P : List WRInstr) : ℕ := (P.flatMap instrRegs).foldr max 0

lemma le_maxReg {P : List WRInstr} {ins : WRInstr} (hins : ins ∈ P) {r : ℕ}
    (hr : r ∈ instrRegs ins) : r ≤ maxReg P := by
  unfold maxReg
  exact List.le_max_of_le' 0 (List.mem_flatMap.mpr ⟨ins, hins, hr⟩) (le_refl r)

/-- Register update at a different index. -/
lemma upd_reg {s : WRCfg} {d v r : ℕ} (h : r ≠ d) :
    ({ s with pc := s.pc + 1, reg := Function.update s.reg d v }).reg r = s.reg r :=
  Function.update_of_ne h v s.reg

/-- A single step does not change registers whose index is not mentioned. -/
lemma wrStep_reg_of_not_mem {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg}
    {r : ℕ} (h : ∀ ins ∈ prog, r ∉ instrRegs ins) :
    (wrStep prog w tape s).reg r = s.reg r := by
  unfold wrStep
  split
  · rfl
  · next ins hins =>
    have hr : r ∉ instrRegs ins := h ins (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩)
    cases ins <;> simp_all [instrRegs]

/-- Running a program leaves registers beyond `maxReg` unchanged. -/
lemma iterate_reg_of_gt_maxReg {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg}
    {r : ℕ} (hr : maxReg prog < r) (t : ℕ) :
    ((wrStep prog w tape)^[t] s).reg r = s.reg r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',
      wrStep_reg_of_not_mem (s := (wrStep prog w tape)^[t] s) (fun ins hins hmem => by
        have := le_maxReg hins hmem; omega)]
    exact ih

/-- `wrStep` does not change memory at a cell when the instruction executed is not a store to it. -/
lemma wrStep_mem_of_ne {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {a : ℕ}
    (h : ∀ (av sv : ℕ), prog[s.pc]? = some (.store av sv) → s.reg av ≠ a) :
    (wrStep prog w tape s).mem a = s.mem a := by
  unfold wrStep
  split
  · rfl
  · next ins hins =>
    cases ins with
    | store av sv =>
      simp only [Function.update]
      split
      · next heq => exact absurd heq.symm (h av sv hins)
      · rfl
    | «const» d c => rfl
    | load d av => rfl
    | add d av bv => rfl
    | sub d av bv => rfl
    | mul d av bv => rfl
    | div d av bv => rfl
    | band d av bv => rfl
    | bor d av bv => rfl
    | bxor d av bv => rfl
    | shl d av bv => rfl
    | shr d av bv => rfl
    | jmp t => rfl
    | jz av t => rfl
    | jlt av bv t => rfl
    | rand d => rfl
    | halt => rfl

/-- A halted configuration is a fixed point. -/
lemma wrStep_halted (prog : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg)
    (hs : WRHalted prog s) : wrStep prog w tape s = s := by
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only [wrStep, WRHalted] at hs ⊢
  rw [List.getElem?_eq_none hs]

/-! ### The expanded program

We expand each instruction of the simulated program to a block of four instructions, so that the
address of original instruction `i` is `4 * i`.  Loads are guarded so that addresses `>= B` read
as zero, and stores to addresses `>= B` are skipped. -/

/-- End of the expanded program (start of the driver). -/
def endL (P : List WRInstr) (pre : ℕ) : ℕ := pre + 4 * P.length

/-- Target of a jump: shifted into the expanded program, or the phase-end label. -/
def jtgt (P : List WRInstr) (pre t : ℕ) : ℕ :=
  if t < P.length then pre + 4 * t else endL P pre

/-- Expansion of one instruction to a block of four. -/
def expandIns (P : List WRInstr) (rB pre i : ℕ) : WRInstr → List WRInstr
  | .load d a =>
      [.jlt a rB (pre + 4 * i + 3), .const d 0, .jmp (pre + 4 * (i + 1)), .load d a]
  | .store a sv =>
      [.jlt a rB (pre + 4 * i + 2), .jmp (pre + 4 * (i + 1)), .store a sv,
        .jmp (pre + 4 * (i + 1))]
  | .jmp t => [.jmp (jtgt P pre t), .jmp (pre + 4 * (i + 1)), .jmp (pre + 4 * (i + 1)),
      .jmp (pre + 4 * (i + 1))]
  | .jz a t => [.jz a (jtgt P pre t), .jmp (pre + 4 * (i + 1)), .jmp (pre + 4 * (i + 1)),
      .jmp (pre + 4 * (i + 1))]
  | .jlt a b t => [.jlt a b (jtgt P pre t), .jmp (pre + 4 * (i + 1)), .jmp (pre + 4 * (i + 1)),
      .jmp (pre + 4 * (i + 1))]
  | .halt => [.jmp (endL P pre), .jmp (pre + 4 * (i + 1)), .jmp (pre + 4 * (i + 1)),
      .jmp (pre + 4 * (i + 1))]
  | ins => [ins, .jmp (pre + 4 * (i + 1)), .jmp (pre + 4 * (i + 1)), .jmp (pre + 4 * (i + 1))]

/-- Expansion of a suffix of the program, starting at original index `i0`. -/
def expandFrom (P : List WRInstr) (rB pre : ℕ) : List WRInstr → ℕ → List WRInstr
  | [], _ => []
  | ins :: rest, i => expandIns P rB pre i ins ++ expandFrom P rB pre rest (i + 1)

/-- The expanded program. -/
def expand (P : List WRInstr) (rB pre : ℕ) : List WRInstr := expandFrom P rB pre P 0

@[simp] lemma expandIns_length (P : List WRInstr) (rB pre i : ℕ) (ins : WRInstr) :
    (expandIns P rB pre i ins).length = 4 := by
  cases ins <;> simp [expandIns]

@[simp] lemma expandFrom_length (P : List WRInstr) (rB pre : ℕ) :
    ∀ (rest : List WRInstr) (i : ℕ), (expandFrom P rB pre rest i).length = 4 * rest.length
  | [], _ => rfl
  | ins :: rest, i => by
      rw [expandFrom, List.length_append, expandIns_length,
        expandFrom_length P rB pre rest (i + 1)]
      have h1 : (ins :: rest).length = rest.length + 1 := rfl
      rw [h1]; ring

lemma expand_length (P : List WRInstr) (rB pre : ℕ) :
    (expand P rB pre).length = 4 * P.length :=
  expandFrom_length P rB pre P 0

/-- Indexing the expanded program: the block for original instruction `i` sits at `4 * i`. -/
lemma expandFrom_getElem? (P : List WRInstr) (rB pre : ℕ) :
    ∀ (rest : List WRInstr) (i0 i j : ℕ) (ins : WRInstr),
      rest[i]? = some ins → j < 4 →
      (expandFrom P rB pre rest i0)[4 * i + j]? = (expandIns P rB pre (i0 + i) ins)[j]?
  | [], _, _, _, _, h, _ => by simp at h
  | a :: rest, i0, i, j, ins, h, hj => by
      rcases i with _ | k
      · -- i = 0
        have hins : a = ins := by simpa using h
        subst hins
        rw [expandFrom, Nat.zero_add]
        rw [List.getElem?_append_left (by rw [expandIns_length]; exact hj)]
        simp
      · -- i = k + 1
        have hk : rest[k]? = some ins := by simpa using h
        have h4 : (expandIns P rB pre i0 a).length = 4 := expandIns_length P rB pre i0 a
        have hsplit : 4 * (k + 1) + j = 4 + (4 * k + j) := by ring
        rw [hsplit, expandFrom]
        rw [List.getElem?_append_right (by simp [h4])]
        rw [show 4 + (4 * k + j) - (expandIns P rB pre i0 a).length = 4 * k + j by
          simp [h4]]
        rw [expandFrom_getElem? P rB pre rest (i0 + 1) k j ins hk hj]
        rw [show i0 + 1 + k = i0 + (k + 1) by omega]

lemma expand_getElem? (P : List WRInstr) (rB pre i j : ℕ) (ins : WRInstr)
    (h : P[i]? = some ins) (hj : j < 4) :
    (expand P rB pre)[4 * i + j]? = (expandIns P rB pre i ins)[j]? := by
  simpa [expand, Nat.zero_add] using expandFrom_getElem? P rB pre P 0 i j ins h hj

/-! ### Registers used by the driver

All of them are strictly beyond `maxReg P`, so the simulated program never touches them. -/

def rB (P : List WRInstr) : ℕ := maxReg P + 1
def rT (P : List WRInstr) : ℕ := maxReg P + 2
def rZ (P : List WRInstr) : ℕ := maxReg P + 3
def rO (P : List WRInstr) : ℕ := maxReg P + 4
def rM0 (P : List WRInstr) : ℕ := maxReg P + 5
def rM (P : List WRInstr) : ℕ := maxReg P + 6
def rAptr (P : List WRInstr) : ℕ := maxReg P + 7
def rSrc (P : List WRInstr) : ℕ := maxReg P + 8
def rDst (P : List WRInstr) : ℕ := maxReg P + 9
def rPtr (P : List WRInstr) : ℕ := maxReg P + 10
def rCnt (P : List WRInstr) : ℕ := maxReg P + 11
def rX (P : List WRInstr) : ℕ := maxReg P + 12
def rY (P : List WRInstr) : ℕ := maxReg P + 13

lemma maxReg_lt_rB (P : List WRInstr) : maxReg P < rB P := by simp [rB]
lemma maxReg_lt_rT (P : List WRInstr) : maxReg P < rT P := by simp [rT]
lemma maxReg_lt_rZ (P : List WRInstr) : maxReg P < rZ P := by simp [rZ]
lemma maxReg_lt_rO (P : List WRInstr) : maxReg P < rO P := by simp [rO]
lemma maxReg_lt_rM0 (P : List WRInstr) : maxReg P < rM0 P := by simp [rM0]
lemma maxReg_lt_rM (P : List WRInstr) : maxReg P < rM P := by simp [rM]
lemma maxReg_lt_rAptr (P : List WRInstr) : maxReg P < rAptr P := by simp [rAptr]
lemma maxReg_lt_rSrc (P : List WRInstr) : maxReg P < rSrc P := by simp [rSrc]
lemma maxReg_lt_rDst (P : List WRInstr) : maxReg P < rDst P := by simp [rDst]
lemma maxReg_lt_rPtr (P : List WRInstr) : maxReg P < rPtr P := by simp [rPtr]
lemma maxReg_lt_rCnt (P : List WRInstr) : maxReg P < rCnt P := by simp [rCnt]
lemma maxReg_lt_rX (P : List WRInstr) : maxReg P < rX P := by simp [rX]
lemma maxReg_lt_rY (P : List WRInstr) : maxReg P < rY P := by simp [rY]

/-- The driver prefix: computes `B = 4 * |input| + 100`, the pair count, the answer pointer and
the source of the pair list, copies the pair list above `B`, and enters the simulated program. -/
def setupProg (P : List WRInstr) : List WRInstr :=
  [ .const (rO P) 0,
    .const (rZ P) 1,
    .const (rT P) 4,
    .mul (rB P) 0 (rT P),
    .const (rT P) 100,
    .add (rB P) (rB P) (rT P),
    .const (rT P) 2,
    .load (rM0 P) (rT P),
    .add (rCnt P) (rM0 P) (rO P),
    .mul (rT P) (rM0 P) (rT P),
    .add (rAptr P) (rT P) (rB P),
    .sub (rSrc P) 0 (rT P),
    .add (rPtr P) (rB P) (rO P),
    .jz (rT P) 20,
    .load (rX P) (rSrc P),
    .store (rPtr P) (rX P),
    .add (rSrc P) (rSrc P) (rZ P),
    .add (rPtr P) (rPtr P) (rZ P),
    .sub (rT P) (rT P) (rZ P),
    .jmp 13,
    .add (rPtr P) (rB P) (rO P),
    .jmp 32] ++ List.replicate 10 (.jmp 32)

@[simp] lemma setupProg_length (P : List WRInstr) : (setupProg P).length = 32 := by
  simp [setupProg]

/-- Start of the expanded program (end of the prefix). -/
def pre : ℕ := 32

/-- The driver loop, placed after the expanded program. -/
def driver (P : List WRInstr) : List WRInstr :=
  let E := pre + 4 * P.length
  let F := E + 19
  [ .const (rT P) 0,
    .load (rY P) (rT P),
    .store (rAptr P) (rY P),
    .const (rT P) 1,
    .add (rAptr P) (rAptr P) (rZ P),
    .jz (rCnt P) F,
    .load (rX P) (rPtr P),
    .const (rT P) 0,
    .store (rT P) (rX P),
    .const (rT P) 1,
    .add (rY P) (rPtr P) (rT P),
    .load (rX P) (rY P),
    .store (rT P) (rX P),
    .const (rT P) 2,
    .add (rPtr P) (rPtr P) (rT P),
    .sub (rCnt P) (rCnt P) (rZ P),
    .const 0 2,
    .jmp 32,
    .jmp F,
    .sub (rSrc P) (rAptr P) (rM0 P),
    .const (rDst P) 0,
    .add (rM P) (rM0 P) (rO P),
    .jz (rM P) (F + 11),
    .load (rX P) (rSrc P),
    .store (rDst P) (rX P),
    .add (rSrc P) (rSrc P) (rZ P),
    .add (rDst P) (rDst P) (rZ P),
    .sub (rM P) (rM P) (rZ P),
    .jmp (F + 3),
    .jmp (F + 3),
    .add 0 (rM0 P) (rO P),
    .halt]

@[simp] lemma driver_length (P : List WRInstr) : (driver P).length = 32 := by
  simp [driver]

/-- The batch program. -/
def batchProg (P : List WRInstr) : List WRInstr := setupProg P ++ expand P (rB P) pre ++ driver P

/-! ### Indexing the batch program -/

example (P : List WRInstr) : (driver P)[0]? = some (.const (rT P) 0) := by simp [driver]
example (P : List WRInstr) : (driver P)[19]? = some (.sub (rSrc P) (rAptr P) (rM0 P)) := by
  simp [driver]
example (P : List WRInstr) : (driver P)[31]? = some .halt := by simp [driver]
example (P : List WRInstr) : (driver P)[5]? = some (.jz (rCnt P) (pre + 4 * P.length + 19)) := by
  simp [driver]

lemma batchProg_setupProg (P : List WRInstr) (i : ℕ) (h : i < 32) :
    (batchProg P)[i]? = (setupProg P)[i]? := by
  have h1 : i < (setupProg P).length := by simp [setupProg_length, h]
  have h2 : i < (setupProg P ++ expand P (rB P) pre).length := by
    simp only [List.length_append, setupProg_length, expand_length]
    omega
  simp only [batchProg]
  rw [List.getElem?_append_left h2, List.getElem?_append_left h1]

lemma batchProg_expand (P : List WRInstr) (i : ℕ) (h : i < 4 * P.length) :
    (batchProg P)[32 + i]? = (expand P (rB P) pre)[i]? := by
  have h1 : 32 + i < (setupProg P ++ expand P (rB P) pre).length := by
    simp only [List.length_append, setupProg_length, expand_length]
    omega
  have h2 : 32 + i - (setupProg P).length = i := by simp [setupProg_length]
  simp only [batchProg]
  rw [List.getElem?_append_left h1, List.getElem?_append_right (by simp [setupProg_length])]
  rw [h2]

lemma batchProg_driver (P : List WRInstr) (i : ℕ) (h : i < 32) :
    (batchProg P)[32 + 4 * P.length + i]? = (driver P)[i]? := by
  have h1 : 32 + 4 * P.length + i - ((setupProg P) ++ expand P (rB P) pre).length = i := by
    simp [setupProg_length, expand_length]
  simp only [batchProg]
  rw [List.getElem?_append_right (by simp only [List.length_append, setupProg_length, expand_length]; omega)]
  rw [h1]

/-! ### The simulation relation -/

/-- A batch configuration representing a pristine configuration `s`: the program counter is moved
into the expanded program, registers beyond `maxReg` carry the driver state `Dreg`, and memory
from `B` on carries the driver data `Dmem`. -/
def shift (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) : WRCfg where
  pc := pre + 4 * min s.pc P.length
  reg := fun r => if r ≤ maxReg P then s.reg r else Dreg r
  mem := fun a => if a < B then s.mem a else Dmem a
  rc := s.rc

lemma shift_pc (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) :
    (shift P B Dmem Dreg s).pc = pre + 4 * min s.pc P.length := rfl
lemma shift_reg (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) (r : ℕ) :
    (shift P B Dmem Dreg s).reg r = if r ≤ maxReg P then s.reg r else Dreg r := rfl
lemma shift_mem (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) (a : ℕ) :
    (shift P B Dmem Dreg s).mem a = if a < B then s.mem a else Dmem a := rfl
lemma shift_rc (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) :
    (shift P B Dmem Dreg s).rc = s.rc := rfl

/-- Updating a register of a conditional register file. -/
lemma update_cond {R d v : ℕ} (hd : d ≤ R) (f g : ℕ → ℕ) :
    Function.update (fun r => if r ≤ R then f r else g r) d v
      = fun r => if r ≤ R then Function.update f d v r else g r := by
  funext r
  by_cases hr : r ≤ R
  · by_cases hrd : r = d
    · subst hrd; simp [Function.update, hr, hd]
    · rw [if_pos hr, Function.update_of_ne hrd, Function.update_of_ne hrd]
      simp [hr]
  · have hrd : r ≠ d := by omega
    rw [if_neg hr, Function.update_of_ne hrd]
    simp [hr]

/-- Storing into a conditional memory. -/
lemma update_mem_cond {B A v : ℕ} (hA : A < B) (f g : ℕ → ℕ) :
    Function.update (fun a => if a < B then f a else g a) A v
      = fun a => if a < B then Function.update f A v a else g a := by
  funext a
  by_cases ha : a < B
  · by_cases har : a = A
    · subst har; simp [Function.update, ha, hA]
    · rw [if_pos ha, Function.update_of_ne har, Function.update_of_ne har]
      simp [ha]
  · have har : a ≠ A := by omega
    rw [if_neg ha, Function.update_of_ne har]
    simp [ha]

/-! ### Commutation lemmas for `shift` -/

lemma shift_pc_step (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) {p : ℕ}
    (hp : p ≤ P.length) :
    { shift P B Dmem Dreg s with pc := pre + 4 * p }
      = shift P B Dmem Dreg { s with pc := p } := by
  rw [WRCfg.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shift, Nat.min_eq_left hp]

lemma shift_reg_step (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) {d v p : ℕ}
    (hd : d ≤ maxReg P) (hp : p ≤ P.length) :
    { shift P B Dmem Dreg s with pc := pre + 4 * p, reg := Function.update (shift P B Dmem Dreg s).reg d v }
      = shift P B Dmem Dreg { s with pc := p, reg := Function.update s.reg d v } := by
  rw [WRCfg.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shift, update_cond hd, Nat.min_eq_left hp]

lemma shift_mem_step (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) {A v p : ℕ}
    (hA : A < B) (hp : p ≤ P.length) :
    { shift P B Dmem Dreg s with pc := pre + 4 * p, mem := Function.update (shift P B Dmem Dreg s).mem A v }
      = shift P B Dmem Dreg { s with pc := p, mem := Function.update s.mem A v } := by
  rw [WRCfg.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shift, update_mem_cond hA, Nat.min_eq_left hp]

lemma shift_rand_step (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) {d v p : ℕ}
    (hd : d ≤ maxReg P) (hp : p ≤ P.length) :
    { shift P B Dmem Dreg s with pc := pre + 4 * p, reg := Function.update (shift P B Dmem Dreg s).reg d v, rc := (shift P B Dmem Dreg s).rc + 1 }
      = shift P B Dmem Dreg { s with pc := p, reg := Function.update s.reg d v, rc := s.rc + 1 } := by
  rw [WRCfg.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shift, update_cond hd, Nat.min_eq_left hp]


/-- Like `shift_mem_step`, for a store whose address is beyond the data area (the store is
invisible to the shifted memory below `B`). -/
lemma shift_mem_step_ge (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) {A v p : ℕ}
    (hA : B ≤ A) (hp : p ≤ P.length) :
    { pc := pre + 4 * p, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc }
      = shift P B Dmem Dreg { s with pc := p, mem := Function.update s.mem A v } := by
  rw [WRCfg.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [shift, Nat.min_eq_left hp]
  · simp [shift]
  · funext x
    by_cases hx : x < B
    · have hne : x ≠ A := by omega
      simp [shift, hx, Function.update_of_ne hne]
    · simp [shift, hx]
  · simp [shift]

/-- Advancing the shifted program counter to a jump target. -/
lemma shift_pc_step' (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (s : WRCfg) (t : ℕ) :
    { shift P B Dmem Dreg s with pc := pre + 4 * min t P.length }
      = shift P B Dmem Dreg { s with pc := t } := rfl

lemma jtgt_eq (P : List WRInstr) (pre t : ℕ) :
    jtgt P pre t = pre + 4 * min t P.length := by
  unfold jtgt endL
  by_cases h : t < P.length
  · simp [h, Nat.min_eq_left (le_of_lt h)]
  · simp [h, Nat.min_eq_right (le_of_not_gt h)]

/-- One step of the simulated program is simulated by at most four steps of the batch program. -/
lemma sim_step (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (w : ℕ)
    (hms : ∀ (s : WRCfg) (t a : ℕ), B ≤ a → ((wrStep P w (fun _ => 0))^[t] s).mem a = s.mem a)
    (hDregB : Dreg (rB P) = B)
    (s : WRCfg) (hpc : s.pc < P.length) (hzero : ∀ a, B ≤ a → s.mem a = 0) :
    ∃ k ≤ 4, (wrStep (batchProg P) w (fun _ => 0))^[k] (shift P B Dmem Dreg s)
        = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
      ∧ (∀ a, B ≤ a → (wrStep P w (fun _ => 0) s).mem a = 0) := by
  obtain ⟨ins, hins⟩ : ∃ ins, P[s.pc]? = some ins := ⟨P[s.pc], List.getElem?_eq_getElem hpc⟩
  have hb : ∀ j, j < 4 → (batchProg P)[32 + 4 * s.pc + j]? = (expandIns P (rB P) pre s.pc ins)[j]? := by
    intro j hj
    rw [show 32 + 4 * s.pc + j = 32 + (4 * s.pc + j) by ring]
    rw [batchProg_expand P (4 * s.pc + j) (by omega)]
    exact expand_getElem? P (rB P) pre s.pc j ins hins hj
  have hb0 : (batchProg P)[32 + 4 * s.pc]? = (expandIns P (rB P) pre s.pc ins)[0]? := by
    simpa using hb 0 (by norm_num)
  have hb1 : (batchProg P)[32 + 4 * s.pc + 1]? = (expandIns P (rB P) pre s.pc ins)[1]? :=
    hb 1 (by norm_num)
  have hb2 : (batchProg P)[32 + 4 * s.pc + 2]? = (expandIns P (rB P) pre s.pc ins)[2]? :=
    hb 2 (by norm_num)
  have hb3 : (batchProg P)[32 + 4 * s.pc + 3]? = (expandIns P (rB P) pre s.pc ins)[3]? :=
    hb 3 (by norm_num)
  have hspc : (shift P B Dmem Dreg s).pc = 32 + 4 * s.pc := by
    simp [shift, pre, Nat.min_eq_left (le_of_lt hpc)]
  have hregB : (shift P B Dmem Dreg s).reg (rB P) = B := by
    simp [shift, Nat.not_le.mpr (maxReg_lt_rB P), hDregB]
  have hregA : ∀ {r : ℕ}, r ≤ maxReg P → (shift P B Dmem Dreg s).reg r = s.reg r := by
    intro r hr; simp [shift, hr]
  have hmemA : ∀ {a : ℕ}, a < B → (shift P B Dmem Dreg s).mem a = s.mem a := by
    intro a ha; simp [shift, ha]
  have hzero' : ∀ a, B ≤ a → (wrStep P w (fun _ => 0) s).mem a = 0 := by
    intro a ha
    simpa using (hms s 1 a ha).trans (hzero a ha)
  cases ins with

  | «const» d c =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (c % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (c % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d (c % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [wrStep, hins]
    exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | add d a b =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hb : b ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a + (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a + (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a + (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [hregA ha, hregA hb]
    simp only [wrStep, hins]
    exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | sub d a b =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hb : b ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a - (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a - (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a - (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [hregA ha, hregA hb]
    simp only [wrStep, hins]
    exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | mul d a b =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hb : b ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a * (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a * (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a * (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [hregA ha, hregA hb]
    simp only [wrStep, hins]
    exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | div d a b =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hb : b ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a / (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a / (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a / (shift P B Dmem Dreg s).reg b) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [hregA ha, hregA hb]
    simp only [wrStep, hins]
    exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | band d a b =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hb : b ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d ((Nat.land ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d ((Nat.land ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d ((Nat.land ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [hregA ha, hregA hb]
    simp only [wrStep, hins]
    exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | bor d a b =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hb : b ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d ((Nat.lor ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d ((Nat.lor ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d ((Nat.lor ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [hregA ha, hregA hb]
    simp only [wrStep, hins]
    exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | bxor d a b =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hb : b ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d ((Nat.xor ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d ((Nat.xor ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d ((Nat.xor ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [hregA ha, hregA hb]
    simp only [wrStep, hins]
    exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | shl d a b =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hb : b ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a * 2 ^ ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a * 2 ^ ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a * 2 ^ ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [hregA ha, hregA hb]
    simp only [wrStep, hins]
    exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | shr d a b =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hb : b ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a / 2 ^ ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a / 2 ^ ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d (((shift P B Dmem Dreg s).reg a / 2 ^ ((shift P B Dmem Dreg s).reg b)) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [hregA ha, hregA hb]
    simp only [wrStep, hins]
    exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | load d a =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    by_cases hlt : s.reg a < B
    · have hguard : (shift P B Dmem Dreg s).reg a < (shift P B Dmem Dreg s).reg (rB P) := by rw [hregB, hregA ha]; exact hlt
      refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
      show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
      have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 3, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hspc, hb0]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hguard] <;> try omega
      have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 3, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d ((shift P B Dmem Dreg s).mem ((shift P B Dmem Dreg s).reg a) % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hb3]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
      rw [h1, h2]
      have hv : (shift P B Dmem Dreg s).mem ((shift P B Dmem Dreg s).reg a) % 2 ^ w = s.mem (s.reg a) % 2 ^ w := by
        rw [hregA ha, hmemA hlt]
      rw [hv]
      simp only [wrStep, hins]
      exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
    · have hge : B ≤ s.reg a := by omega
      have hguard' : ¬ ((shift P B Dmem Dreg s).reg a < (shift P B Dmem Dreg s).reg (rB P)) := by rw [hregB, hregA ha]; exact hlt
      refine ⟨3, by norm_num, ?_, fun a ha => hzero' a ha⟩
      show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s))) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
      have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hspc, hb0]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hguard'] <;> try omega
      have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * s.pc + 2, reg := Function.update (shift P B Dmem Dreg s).reg d 0, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hb1]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
      have h3 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 2, reg := Function.update (shift P B Dmem Dreg s).reg d 0, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d 0, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hb2]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
      rw [h1, h2, h3]
      have hv : (0 : ℕ) = s.mem (s.reg a) % 2 ^ w := by
        rw [hzero (s.reg a) hge, Nat.zero_mod]
      rw [hv]
      simp only [wrStep, hins]
      exact shift_reg_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | store a sv =>
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hsv : sv ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    by_cases hlt : s.reg a < B
    · have hguard : (shift P B Dmem Dreg s).reg a < (shift P B Dmem Dreg s).reg (rB P) := by rw [hregB, hregA ha]; exact hlt
      refine ⟨3, by norm_num, ?_, fun a ha => hzero' a ha⟩
      show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s))) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
      have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 2, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hspc, hb0]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hguard] <;> try omega
      have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 2, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * s.pc + 3, reg := (shift P B Dmem Dreg s).reg, mem := Function.update (shift P B Dmem Dreg s).mem ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg sv), rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hb2]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
      have h3 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 3, reg := (shift P B Dmem Dreg s).reg, mem := Function.update (shift P B Dmem Dreg s).mem ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg sv), rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := (shift P B Dmem Dreg s).reg, mem := Function.update (shift P B Dmem Dreg s).mem ((shift P B Dmem Dreg s).reg a) ((shift P B Dmem Dreg s).reg sv), rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hb3]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
      rw [h1, h2, h3]
      have hA : (shift P B Dmem Dreg s).reg a = s.reg a := hregA ha
      have hV : (shift P B Dmem Dreg s).reg sv = s.reg sv := hregA hsv
      rw [hA, hV]
      simp only [wrStep, hins]
      exact shift_mem_step (p := s.pc + 1) P B Dmem Dreg s hlt (by omega)
    · have hguard' : ¬ ((shift P B Dmem Dreg s).reg a < (shift P B Dmem Dreg s).reg (rB P)) := by rw [hregB, hregA ha]; exact hlt
      refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
      show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
      have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hspc, hb0]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hguard'] <;> try omega
      have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hb1]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
      rw [h1, h2]
      simp only [wrStep, hins]
      exact shift_mem_step_ge (A := s.reg a) (v := s.reg sv) (p := s.pc + 1) P B Dmem Dreg s (by omega) (by omega)
  | jmp t =>
    refine ⟨1, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := jtgt P pre t, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, jtgt_eq]
    simp only [wrStep, hins]
    exact shift_pc_step' P B Dmem Dreg s t
  | jz a t =>
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    by_cases h0 : s.reg a = 0
    · have hguard : (shift P B Dmem Dreg s).reg a = 0 := by rw [hregA ha]; exact h0
      refine ⟨1, by norm_num, ?_, fun a ha => hzero' a ha⟩
      show wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
      have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := jtgt P pre t, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hspc, hb0]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hguard] <;> try omega
      rw [h1, jtgt_eq]
      simp only [wrStep, hins, h0, if_true]
      exact shift_pc_step' P B Dmem Dreg s t
    · have hguard : ¬ ((shift P B Dmem Dreg s).reg a = 0) := by rw [hregA ha]; exact h0
      refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
      show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
      have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hspc, hb0]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hguard] <;> try omega
      have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hb1]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
      rw [h1, h2]
      simp only [wrStep, hins, h0]
      exact shift_pc_step (p := s.pc + 1) P B Dmem Dreg s (by omega)
  | jlt a b t =>
    have ha : a ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    have hb : b ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    by_cases hlt : s.reg a < s.reg b
    · have hguard : (shift P B Dmem Dreg s).reg a < (shift P B Dmem Dreg s).reg b := by rw [hregA ha, hregA hb]; exact hlt
      refine ⟨1, by norm_num, ?_, fun a ha => hzero' a ha⟩
      show wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
      have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := jtgt P pre t, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hspc, hb0]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hguard] <;> try omega
      rw [h1, jtgt_eq]
      simp only [wrStep, hins, hlt, if_true]
      exact shift_pc_step' P B Dmem Dreg s t
    · have hguard : ¬ ((shift P B Dmem Dreg s).reg a < (shift P B Dmem Dreg s).reg b) := by rw [hregA ha, hregA hb]; exact hlt
      refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
      show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
      have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hspc, hb0]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hguard] <;> try omega
      have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } = { pc := 32 + 4 * (s.pc + 1), reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
        simp only [wrStep]
        rw [hb1]
        simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
      rw [h1, h2]
      simp only [wrStep, hins, hlt]
      exact shift_pc_step (p := s.pc + 1) P B Dmem Dreg s (by omega)
  | rand d =>
    have hd : d ≤ maxReg P := le_maxReg (List.mem_iff_getElem?.mpr ⟨s.pc, hins⟩) (by simp [instrRegs])
    refine ⟨2, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s)) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d ((fun _ => 0) (shift P B Dmem Dreg s).rc % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc + 1 } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    have h2 : wrStep (batchProg P) w (fun _ => 0) { pc := 32 + 4 * s.pc + 1, reg := Function.update (shift P B Dmem Dreg s).reg d ((fun _ => 0) (shift P B Dmem Dreg s).rc % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc + 1 } = { pc := 32 + 4 * (s.pc + 1), reg := Function.update (shift P B Dmem Dreg s).reg d ((fun _ => 0) (shift P B Dmem Dreg s).rc % 2 ^ w), mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc + 1 } := by
      simp only [wrStep]
      rw [hb1]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1, h2]
    simp only [wrStep, hins]
    exact shift_rand_step (p := s.pc + 1) P B Dmem Dreg s hd (by omega)
  | halt =>
    refine ⟨1, by norm_num, ?_, fun a ha => hzero' a ha⟩
    show wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = shift P B Dmem Dreg (wrStep P w (fun _ => 0) s)
    have h1 : wrStep (batchProg P) w (fun _ => 0) (shift P B Dmem Dreg s) = { pc := endL P pre, reg := (shift P B Dmem Dreg s).reg, mem := (shift P B Dmem Dreg s).mem, rc := (shift P B Dmem Dreg s).rc } := by
      simp only [wrStep]
      rw [hspc, hb0]
      simp [expandIns, pre, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> try omega
    rw [h1]
    simp only [wrStep, hins, endL, pre]
    exact shift_pc_step (p := P.length) P B Dmem Dreg s (le_refl _)

/-! ### Encoding lemmas -/

lemma wrPairs_length (l : List (ℕ × ℕ)) : (wrPairs l).length = 2 * l.length := by
  induction l with
  | nil => simp [wrPairs]
  | cons p l ih => simp [wrPairs, ih]; omega

lemma wrPairs_getElem?_fst (l : List (ℕ × ℕ)) (j : ℕ) (hj : j < l.length) :
    (wrPairs l)[2 * j]? = some (l[j]).1 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons p l ih =>
    rcases j with _ | k
    · simp [wrPairs]
    · have hk : k < l.length := by simpa using hj
      simp only [wrPairs, List.length_cons] at *
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      simp only [List.getElem?_cons_succ]
      exact ih k hk

lemma wrPairs_getElem?_snd (l : List (ℕ × ℕ)) (j : ℕ) (hj : j < l.length) :
    (wrPairs l)[2 * j + 1]? = some (l[j]).2 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons p l ih =>
    rcases j with _ | k
    · simp [wrPairs]
    · have hk : k < l.length := by simpa using hj
      simp only [wrPairs, List.length_cons] at *
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring]
      simp only [List.getElem?_cons_succ]
      exact ih k hk

lemma enc_length {ε : ℝ} {K : ℕ} (x : ThinInst ε K) :
    x.enc.length = 3 + 2 * x.N * x.D + 2 * x.pairs.length := by
  simp [ThinInst.enc, wrPairs_length]
  ring

lemma enc_drop {ε : ℝ} {K : ℕ} (x : ThinInst ε K) :
    x.enc.drop (3 + 2 * x.N * x.D) = wrPairs x.pairs := by
  have e : x.enc = ([x.N, x.D, x.pairs.length]
      ++ ((List.range (x.N * x.D)).map (fun t => wrInt (x.X (t / x.D) (t % x.D)))
        ++ (List.range (x.D * x.N)).map (fun t => wrInt (x.Y (t / x.N) (t % x.N)))))
      ++ wrPairs x.pairs := by
    simp [ThinInst.enc, List.append_assoc]
  rw [e]
  rw [show 3 + 2 * x.N * x.D = ([x.N, x.D, x.pairs.length]
      ++ ((List.range (x.N * x.D)).map (fun t => wrInt (x.X (t / x.D) (t % x.D)))
        ++ (List.range (x.D * x.N)).map (fun t => wrInt (x.Y (t / x.N) (t % x.N))))).length by
    simp; ring]
  rw [List.drop_left]

lemma enc_pair_fst {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (j : ℕ) (hj : j < x.pairs.length) :
    x.enc[3 + 2 * x.N * x.D + 2 * j]? = some (x.pairs[j]).1 := by
  have hlen : 3 + 2 * x.N * x.D + 2 * j
      = (3 + x.N * x.D + x.D * x.N) + 2 * j := by ring
  rw [hlen]
  conv_lhs => rw [ThinInst.enc]
  rw [List.getElem?_append_right (by simp [List.length_map, List.length_range]; omega)]
  rw [show 3 + x.N * x.D + x.D * x.N + 2 * j - (([x.N, x.D, x.pairs.length] ++ (List.range (x.N * x.D)).map (fun t => wrInt (x.X (t / x.D) (t % x.D))) ++ (List.range (x.D * x.N)).map (fun t => wrInt (x.Y (t / x.N) (t % x.N)))).length)
      = 2 * j by simp [List.length_map, List.length_range]; omega]
  exact wrPairs_getElem?_fst x.pairs j hj

lemma enc_pair_snd {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (j : ℕ) (hj : j < x.pairs.length) :
    x.enc[3 + 2 * x.N * x.D + 2 * j + 1]? = some (x.pairs[j]).2 := by
  have hlen : 3 + 2 * x.N * x.D + 2 * j + 1
      = (3 + x.N * x.D + x.D * x.N) + (2 * j + 1) := by ring
  rw [hlen]
  conv_lhs => rw [ThinInst.enc]
  rw [List.getElem?_append_right (by simp [List.length_map, List.length_range]; omega)]
  rw [show 3 + x.N * x.D + x.D * x.N + (2 * j + 1) - (([x.N, x.D, x.pairs.length] ++ (List.range (x.N * x.D)).map (fun t => wrInt (x.X (t / x.D) (t % x.D))) ++ (List.range (x.D * x.N)).map (fun t => wrInt (x.Y (t / x.N) (t % x.N)))).length)
      = 2 * j + 1 by simp [List.length_map, List.length_range]; omega]
  exact wrPairs_getElem?_snd x.pairs j hj

/-! ### Running the simulated program for a whole phase -/

/-- Iterating `sim_step`: a run of the simulated program of `t` steps (before it halts) is
simulated by at most `4 * t` steps of the batch program. -/
lemma sim_run (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (w : ℕ)
    (hms : ∀ (s : WRCfg) (t a : ℕ), B ≤ a → ((wrStep P w (fun _ => 0))^[t] s).mem a = s.mem a)
    (hDregB : Dreg (rB P) = B) :
    ∀ (t : ℕ) (s : WRCfg),
      (∀ i < t, ((wrStep P w (fun _ => 0))^[i] s).pc < P.length) →
      s.pc ≤ P.length →
      (∀ a, B ≤ a → s.mem a = 0) →
      ∃ k ≤ 4 * t,
        (wrStep (batchProg P) w (fun _ => 0))^[k] (shift P B Dmem Dreg s)
          = shift P B Dmem Dreg ((wrStep P w (fun _ => 0))^[t] s)
        ∧ (∀ a, B ≤ a → ((wrStep P w (fun _ => 0))^[t] s).mem a = 0) := by
  intro t
  induction t with
  | zero =>
    intro s _ hpc hzero
    exact ⟨0, by norm_num, rfl, hzero⟩
  | succ t ih =>
    intro s hlt hpc hzero
    have hpc' : s.pc < P.length := by
      have h := hlt 0 (by omega)
      simpa using h
    obtain ⟨k1, hk1, h1, hz1⟩ := sim_step P B Dmem Dreg w hms hDregB s hpc' hzero
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      refine ⟨k1, by omega, ?_, hz1⟩
      simpa using h1
    · have hpc' : (wrStep P w (fun _ => 0) s).pc < P.length := by
        have h1t : (1 : ℕ) < t + 1 := by omega
        simpa using hlt 1 h1t
      have hlt' : ∀ i < t,
          ((wrStep P w (fun _ => 0))^[i] (wrStep P w (fun _ => 0) s)).pc < P.length := by
        intro i hi
        have h := hlt (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at h
      obtain ⟨k2, hk2, h2, hz2⟩ := ih (wrStep P w (fun _ => 0) s) hlt' (le_of_lt hpc') hz1
      refine ⟨k1 + k2, by omega, ?_, hz2⟩
      rw [show k1 + k2 = k2 + k1 by omega, Function.iterate_add_apply, h1, h2,
        ← Function.iterate_succ_apply]

/-- The first halting time of a simulated run. -/
lemma sim_until_halt (P : List WRInstr) (B : ℕ) (Dmem Dreg : ℕ → ℕ) (w : ℕ)
    (hms : ∀ (s : WRCfg) (t a : ℕ), B ≤ a → ((wrStep P w (fun _ => 0))^[t] s).mem a = s.mem a)
    (hDregB : Dreg (rB P) = B)
    (s : WRCfg) (hpc : s.pc ≤ P.length) (hzero : ∀ a, B ≤ a → s.mem a = 0)
    (t : ℕ) (hHalt : WRHalted P ((wrStep P w (fun _ => 0))^[t] s)) :
    ∃ u ≤ t, ∃ k ≤ 4 * u,
      (wrStep (batchProg P) w (fun _ => 0))^[k] (shift P B Dmem Dreg s)
          = shift P B Dmem Dreg ((wrStep P w (fun _ => 0))^[u] s)
        ∧ WRHalted P ((wrStep P w (fun _ => 0))^[u] s)
        ∧ (∀ a, B ≤ a → ((wrStep P w (fun _ => 0))^[u] s).mem a = 0) := by
  classical
  have hex : ∃ i, i ≤ t ∧ WRHalted P ((wrStep P w (fun _ => 0))^[i] s) := ⟨t, le_refl t, hHalt⟩
  set u := Nat.find hex with hu
  have hu_le : u ≤ t := (Nat.find_spec hex).1
  have hu_halt : WRHalted P ((wrStep P w (fun _ => 0))^[u] s) := (Nat.find_spec hex).2
  have hu_min : ∀ i < u, ¬ WRHalted P ((wrStep P w (fun _ => 0))^[i] s) := by
    intro i hi hh
    exact Nat.find_min hex hi ⟨le_trans (le_of_lt hi) hu_le, hh⟩
  have hlt : ∀ i < u, ((wrStep P w (fun _ => 0))^[i] s).pc < P.length := by
    intro i hi
    have h := hu_min i hi
    simp only [WRHalted, not_le] at h
    exact h
  obtain ⟨k, hk, h1, h2⟩ := sim_run P B Dmem Dreg w hms hDregB u s hlt hpc hzero
  exact ⟨u, hu_le, k, hk, h1, hu_halt, h2⟩

/-! ### Encoding facts -/

lemma wrAllWords_cons (a : List ℕ) (l : List (List ℕ)) :
    wrAllWords (a :: l) = a ++ wrAllWords l := rfl

lemma wrAllWords_map_pairs (l : List (ℕ × ℕ)) :
    wrAllWords (l.map (fun p => [p.1, p.2])) = wrPairs l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [wrAllWords_cons, wrPairs, ih]

lemma wrAllWords_phases {ε : ℝ} {K : ℕ} (x : ThinInst ε K) :
    wrAllWords ((ThinQuery ε K).phases x) = x.enc ++ wrPairs x.pairs := by
  simp [ThinQuery, wrAllWords_cons, wrAllWords_map_pairs]

lemma wrPairs_drop (l : List (ℕ × ℕ)) (j : ℕ) :
    wrPairs (l.drop j) = (wrPairs l).drop (2 * j) := by
  induction l generalizing j with
  | nil => simp [wrPairs]
  | cons p l ih =>
    rcases j with _ | k
    · simp [wrPairs]
    · show wrPairs (l.drop k) = (p.1 :: p.2 :: wrPairs l).drop (2 * (k + 1))
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring]
      rw [List.drop_succ_cons, List.drop_succ_cons]
      exact ih k

lemma wrPairs_getElem?_some {l : List (ℕ × ℕ)} {i : ℕ} {x : ℕ}
    (h : (wrPairs l)[i]? = some x) : i < 2 * l.length := by
  rw [← wrPairs_length]
  exact (List.getElem?_eq_some_iff.mp h).1

/-- Read from a `memAt` block. -/
def memAt (base : ℕ) (l : List ℕ) : ℕ → ℕ := fun a => if base ≤ a then l.getD (a - base) 0 else 0

lemma memAt_of_lt {base : ℕ} {l : List ℕ} {a : ℕ} (h : a < base) : memAt base l a = 0 := by
  simp [memAt, Nat.not_le.mpr h]

lemma memAt_of_le {base : ℕ} {l : List ℕ} {a : ℕ} (h : base ≤ a) :
    memAt base l a = l.getD (a - base) 0 := by
  simp [memAt, h]

lemma memAt_get {base : ℕ} {l : List ℕ} {i : ℕ} (h : i < l.length) :
    memAt base l (base + i) = l[i] := by
  rw [memAt_of_le (by omega), show base + i - base = i by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

lemma memAt_update {base : ℕ} {l : List ℕ} {v : ℕ} :
    Function.update (memAt base l) (base + l.length) v = memAt base (l ++ [v]) := by
  funext x
  by_cases ha : x < base
  · rw [Function.update_of_ne (by omega), memAt_of_lt ha, memAt_of_lt ha]
  · have hbase : base ≤ x := le_of_not_gt ha
    rw [Function.update_apply, memAt_of_le hbase, memAt_of_le hbase]
    by_cases heq : x = base + l.length
    · rw [if_pos heq]
      rw [List.getD_append_right (l := l) (l' := [v]) (d := 0) (n := x - base) (by omega)]
      rw [show x - base - l.length = 0 by omega]
      rfl
    · rw [if_neg heq]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · rw [List.getD_append (l := l) (l' := [v]) (d := 0) (n := x - base) (by omega)]
      · have h1 : l.length ≤ x - base := by omega
        rw [List.getD_append_right (l := l) (l' := [v]) (d := 0) (n := x - base) h1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1]
        rw [show x - base - l.length = (x - base - l.length - 1) + 1 by omega]
        rw [List.getD_cons_succ]
        rfl

lemma memAt_tail2 {base : ℕ} {a b : ℕ} {l : List ℕ} {x : ℕ} (hx : base + 2 ≤ x) :
    memAt base (a :: b :: l) x = memAt (base + 2) l x := by
  have h1 : base ≤ x := by omega
  rw [memAt_of_le h1, memAt_of_le hx]
  have hk : x - base = (x - (base + 2)) + 2 := by omega
  rw [hk]
  rw [show (x - (base + 2)) + 2 = (x - (base + 2)) + 1 + 1 by ring]
  rw [List.getD_cons_succ, List.getD_cons_succ]

lemma enc_length_ge_three {ε : ℝ} {K : ℕ} (x : ThinInst ε K) : 3 ≤ x.enc.length := by
  rw [enc_length, Nat.add_assoc]
  exact Nat.le_add_right 3 _

lemma two_mul_pairs_le_enc {ε : ℝ} {K : ℕ} (x : ThinInst ε K) :
    2 * x.pairs.length ≤ x.enc.length := by
  rw [enc_length]
  exact Nat.le_add_left _ _

/-- The bound that makes all the address arithmetic of the driver exact. -/
lemma pow_bound {L m w : ℕ} (hL : 3 ≤ L) (hm : 2 * m ≤ L)
    (hw : 5 * (Nat.log 2 (L + 1) + 1) ≤ w) :
    4 * L + 100 + 3 * m + 1 < 2 ^ w := by
  have hlog : 2 ≤ Nat.log 2 (L + 1) := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    norm_num
    omega
  have hLlt : L < 2 ^ (Nat.log 2 (L + 1) + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (L + 1)
    rw [show L + 1 < 2 ^ (Nat.log 2 (L + 1) + 1) ↔ L + 1 ≤ 2 ^ (Nat.log 2 (L + 1) + 1) by omega] at this
    omega
  have hk8 : Nat.log 2 (L + 1) + 8 ≤ w := by omega
  have h1 : 4 * L + 100 + 3 * m + 1 ≤ 128 * L := by omega
  have h2 : 128 * L < 2 ^ (Nat.log 2 (L + 1) + 8) := by
    calc 128 * L = 2 ^ 7 * L := by norm_num
      _ < 2 ^ 7 * 2 ^ (Nat.log 2 (L + 1) + 1) :=
          Nat.mul_lt_mul_of_pos_left hLlt (by norm_num)
      _ = 2 ^ (Nat.log 2 (L + 1) + 8) := by
          rw [← pow_add]; congr 1; omega
  have h3 : 2 ^ (Nat.log 2 (L + 1) + 8) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hk8
  omega

/-- The batch program's word-size constant turns `WROK` for the encoding into `WROK` for all
phase words. -/
lemma wrok_phases {ε : ℝ} {K : ℕ} (x : ThinInst ε K) {wc w : ℕ} (hwc : 4 ≤ wc)
    (h : WROK (2 * wc + 1) x.enc w) :
    WROK wc (wrAllWords ((ThinQuery ε K).phases x)) w := by
  rw [wrAllWords_phases]
  have hL := enc_length_ge_three x
  have hm := two_mul_pairs_le_enc x
  have hlen : (x.enc ++ wrPairs x.pairs).length = x.enc.length + 2 * x.pairs.length := by
    rw [List.length_append, wrPairs_length]
  refine ⟨?_, ?_⟩
  · rw [hlen]
    have hlog : Nat.log 2 (x.enc.length + 2 * x.pairs.length + 1)
        ≤ Nat.log 2 (x.enc.length + 1) + 1 := by
      have hp : x.enc.length + 1 < 2 ^ (Nat.log 2 (x.enc.length + 1) + 1) :=
        Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _
      have hp2 : x.enc.length + 2 * x.pairs.length + 1
          < 2 ^ (Nat.log 2 (x.enc.length + 1) + 1 + 1) := by
        rw [pow_succ]
        nlinarith [hp]
      have hlt := Nat.log_lt_of_lt_pow (b := 2) (x := Nat.log 2 (x.enc.length + 1) + 1 + 1)
        (by omega : x.enc.length + 2 * x.pairs.length + 1 ≠ 0) hp2
      omega
    have hw := h.1
    have hstep : (wc + 1) * (Nat.log 2 (x.enc.length + 2 * x.pairs.length + 1) + 1)
        ≤ (2 * wc + 1 + 1) * (Nat.log 2 (x.enc.length + 1) + 1) := by
      have h2w : 2 * wc + 1 + 1 = 2 * (wc + 1) := by ring
      rw [h2w]
      have h1 : 0 ≤ Nat.log 2 (x.enc.length + 1) := Nat.zero_le _
      nlinarith
    omega
  · intro y hy
    rcases List.mem_append.mp hy with h1 | h1
    · exact h.2 y h1
    · have hd : y ∈ x.enc.drop (3 + 2 * x.N * x.D) := by
        rw [enc_drop]; exact h1
      exact h.2 y (List.mem_of_mem_drop hd)

/-! ### The setupProg -/

lemma enc_getElem?_two {ε : ℝ} {K : ℕ} (x : ThinInst ε K) :
    x.enc[2]? = some x.pairs.length := by
  conv_lhs => rw [ThinInst.enc]
  rw [List.getElem?_append_left (by simp)]
  rfl

lemma enc_getD_two {ε : ℝ} {K : ℕ} (x : ThinInst ε K) :
    x.enc.getD 2 0 = x.pairs.length := by
  rw [List.getD_eq_getElem?_getD, enc_getElem?_two]
  rfl

/-- The straight-line part of the setupProg. -/
lemma setupProg_straight (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K)
    (hbig : 4 * x.enc.length + 100 + 3 * x.pairs.length + 1 < 2 ^ w) :
    let c := (wrStep (batchProg P) w (fun _ => 0))^[13] (wrInit w x.enc)
    c.pc = 13 ∧ c.reg (rB P) = 4 * x.enc.length + 100 ∧ c.reg (rM0 P) = x.pairs.length
      ∧ c.reg (rCnt P) = x.pairs.length ∧ c.reg (rT P) = 2 * x.pairs.length
      ∧ c.reg (rAptr P) = 4 * x.enc.length + 100 + 2 * x.pairs.length
      ∧ c.reg (rSrc P) = x.enc.length - 2 * x.pairs.length
      ∧ c.reg (rPtr P) = 4 * x.enc.length + 100
      ∧ c.reg (rO P) = 0 ∧ c.reg (rZ P) = 1
      ∧ c.mem = (wrInit w x.enc).mem := by
  have hw : 0 < w := by
    by_contra h
    have h0 : w = 0 := by omega
    subst h0
    norm_num at hbig
  have hL : 3 ≤ x.enc.length := enc_length_ge_three x
  have hm : 2 * x.pairs.length ≤ x.enc.length := two_mul_pairs_le_enc x
  simp [wrStep, batchProg_setupProg, setupProg, wrInit, maxReg, rB, rT, rO, rZ, rM0, rCnt, rAptr, rSrc,
    rPtr, hw, enc_getD_two, enc_getElem?_two, List.getD_eq_getElem?_getD, Nat.mul_comm,
    Nat.mod_eq_of_lt (by omega : 2 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : 4 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : 100 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : x.enc.length * 4 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : 4 * x.enc.length < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : x.enc.length * 4 + 100 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : 4 * x.enc.length + 100 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : x.pairs.length < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : x.pairs.length * 2 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : 2 * x.pairs.length < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : x.pairs.length * 2 + (x.enc.length * 4 + 100) < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : x.pairs.length * 2 + (4 * x.enc.length + 100) < 2 ^ w),
    (by omega : x.pairs.length * 2 + (4 * x.enc.length + 100)
      = 4 * x.enc.length + 100 + x.pairs.length * 2),
    Nat.mod_eq_of_lt (by omega : 4 * x.enc.length + 100 + x.pairs.length * 2 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : 2 * x.pairs.length + (4 * x.enc.length + 100) < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : x.enc.length - x.pairs.length * 2 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : x.enc.length - 2 * x.pairs.length < 2 ^ w)]

lemma enc_getD_eq_wrPairs {ε : ℝ} {K : ℕ} (x : ThinInst ε K) {i : ℕ}
    (hi : 3 + 2 * x.N * x.D ≤ i) :
    x.enc.getD i 0 = (wrPairs x.pairs).getD (i - (3 + 2 * x.N * x.D)) 0 := by
  have hle : 3 + 2 * x.N * x.D ≤ x.enc.length := by
    rw [enc_length]; omega
  have h : x.enc = x.enc.take (3 + 2 * x.N * x.D) ++ x.enc.drop (3 + 2 * x.N * x.D) :=
    (List.take_append_drop _ _).symm
  conv_lhs => rw [h]
  have hlen : (x.enc.take (3 + 2 * x.N * x.D)).length = 3 + 2 * x.N * x.D :=
    List.length_take_of_le hle
  rw [List.getD_append_right (l := x.enc.take (3 + 2 * x.N * x.D))
    (l' := x.enc.drop (3 + 2 * x.N * x.D)) (d := 0) (n := i) (by rw [hlen]; exact hi)]
  rw [hlen, enc_drop]

/-- Invariant of the pair-copying loop of the setupProg. -/
def preInv (P : List WRInstr) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B k : ℕ) (c : WRCfg) : Prop :=
  c.pc = 13 ∧ c.reg (rB P) = B ∧ c.reg (rM0 P) = x.pairs.length
    ∧ c.reg (rCnt P) = x.pairs.length
    ∧ c.reg (rAptr P) = B + 2 * x.pairs.length ∧ c.reg (rO P) = 0 ∧ c.reg (rZ P) = 1
    ∧ c.reg (rT P) = k
    ∧ c.reg (rSrc P) = (x.enc.length - 2 * x.pairs.length) + (2 * x.pairs.length - k)
    ∧ c.reg (rPtr P) = B + (2 * x.pairs.length - k)
    ∧ (∀ a, a < B → c.mem a = x.enc.getD a 0)
    ∧ (∀ a, B ≤ a →
        c.mem a = if a < B + (2 * x.pairs.length - k) then (wrPairs x.pairs).getD (a - B) 0 else 0)

lemma preInv_init (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (hB : B = 4 * x.enc.length + 100)
    (hbig : 4 * x.enc.length + 100 + 3 * x.pairs.length + 1 < 2 ^ w) :
    preInv P x B (2 * x.pairs.length) ((wrStep (batchProg P) w (fun _ => 0))^[13] (wrInit w x.enc)) := by
  obtain ⟨hpc, hB', hM0, hCnt, hT, hAptr, hSrc, hPtr, hO, hZ, hmem⟩ := setupProg_straight P w x hbig
  refine ⟨hpc, ?_, hM0, hCnt, ?_, hO, hZ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB', hB]
  · rw [hAptr, hB]
  · rw [hT]
  · rw [hSrc]; omega
  · rw [hPtr]; omega
  · intro a ha
    rw [hmem]
    rfl
  · intro a ha
    rw [hmem]
    have h0 : ¬ a < B + (2 * x.pairs.length - 2 * x.pairs.length) := by omega
    rw [if_neg h0]
    have hL : x.enc.length < B := by rw [hB]; omega
    have : x.enc.getD a 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    exact this
lemma wrPairs_getD_lt {l : List (ℕ × ℕ)} {w : ℕ} (h : ∀ y ∈ wrPairs l, y < 2 ^ w) (i : ℕ) :
    (wrPairs l).getD i 0 < 2 ^ w := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < (wrPairs l).length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]
    exact Nat.two_pow_pos w

/-- One iteration of the pair-copying loop. -/
lemma preInv_step (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B k : ℕ)
    (hB : B = 4 * x.enc.length + 100) (hk : k < 2 * x.pairs.length)
    (hbig : 4 * x.enc.length + 100 + 3 * x.pairs.length + 1 < 2 ^ w)
    (hwords : ∀ y ∈ wrPairs x.pairs, y < 2 ^ w)
    (c : WRCfg) (hinv : preInv P x B (k + 1) c) :
    ∃ c', (wrStep (batchProg P) w (fun _ => 0))^[7] c = c' ∧ preInv P x B k c' := by
  obtain ⟨hpc, hB', hM0, hCnt, hAptr, hO, hZ, hT, hSrc, hPtr, hmemL, hmemU⟩ := hinv
  have hm : 2 * x.pairs.length ≤ x.enc.length := two_mul_pairs_le_enc x
  have hL : 3 ≤ x.enc.length := enc_length_ge_three x
  have hLm : 3 + 2 * x.N * x.D = x.enc.length - 2 * x.pairs.length := by
    rw [enc_length]; omega
  have hk0 : c.reg (rT P) ≠ 0 := by rw [hT]; omega
  have hsrcB : c.reg (rSrc P) < B := by rw [hSrc, hB]; omega
  have hsrcge : 3 + 2 * x.N * x.D ≤ c.reg (rSrc P) := by rw [hSrc, hLm]; omega
  have hsrc1 : c.reg (rSrc P) + 1 < 2 ^ w := by rw [hSrc]; omega
  have hptr1 : c.reg (rPtr P) + 1 < 2 ^ w := by rw [hPtr, hB]; omega
  have hval : c.mem (c.reg (rSrc P)) % 2 ^ w
      = (wrPairs x.pairs).getD (2 * x.pairs.length - k - 1) 0 := by
    rw [hmemL _ hsrcB, enc_getD_eq_wrPairs x hsrcge]
    have hidx : c.reg (rSrc P) - (3 + 2 * x.N * x.D) = 2 * x.pairs.length - k - 1 := by
      have h2m : 2 * x.pairs.length - (k + 1) = 2 * x.pairs.length - k - 1 := by omega
      rw [hSrc, hLm, h2m]
      omega
    rw [hidx, Nat.mod_eq_of_lt (wrPairs_getD_lt hwords _)]
  have hne : ∀ {a b : ℕ}, a ≠ b → maxReg P + a ≠ maxReg P + b := by
    intro a b h e
    exact h (Nat.add_left_cancel e)
  have hXne : rPtr P ≠ rX P := hne (by norm_num)
  have hTval : c.reg (rT P) - 1 = k := by rw [hT]; omega
  have hSrcval : c.reg (rSrc P) + 1 = x.enc.length - 2 * x.pairs.length + (2 * x.pairs.length - k) := by
    rw [hSrc]; omega
  have hPtrval : c.reg (rPtr P) + 1 = B + (2 * x.pairs.length - k) := by
    rw [hPtr]; omega
  let c' : WRCfg := { pc := 13, reg := Function.update (Function.update (Function.update (Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w)) (rSrc P) (c.reg (rSrc P) + 1)) (rPtr P) (c.reg (rPtr P) + 1)) (rT P) (c.reg (rT P) - 1), mem := Function.update c.mem (c.reg (rPtr P)) (c.mem (c.reg (rSrc P)) % 2 ^ w), rc := c.rc }
  have hTk : c.reg (rT P) - 1 = k := by rw [hT]; omega
  have d1 : rSrc P ≠ rX P := by simp [rSrc, rX]
  have d2 : rZ P ≠ rX P := by simp [rZ, rX]
  have d3 : rPtr P ≠ rSrc P := by simp [rPtr, rSrc]
  have d4 : rZ P ≠ rSrc P := by simp [rZ, rSrc]
  have d5 : rT P ≠ rPtr P := by simp [rT, rPtr]
  have d6 : rT P ≠ rSrc P := by simp [rT, rSrc]
  have d7 : rT P ≠ rX P := by simp [rT, rX]
  have d8 : rT P ≠ rZ P := by simp [rT, rZ]
  have d9 : rPtr P ≠ rX P := by simp [rPtr, rX]
  have d10 : rZ P ≠ rPtr P := by simp [rZ, rPtr]
  have hTkmod : (c.reg (rT P) - 1) % 2 ^ w = c.reg (rT P) - 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hkmod : k % 2 ^ w = k := Nat.mod_eq_of_lt (by omega)
  have hSrcX : (Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w)) (rSrc P) = c.reg (rSrc P) :=
    Function.update_of_ne d1 _ _
  have hZX : (Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w)) (rZ P) = c.reg (rZ P) :=
    Function.update_of_ne d2 _ _
  have hPtrX : (Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w)) (rPtr P) = c.reg (rPtr P) :=
    Function.update_of_ne d9 _ _
  have hsrcmod : (c.reg (rSrc P) + 1) % 2 ^ w = c.reg (rSrc P) + 1 :=
    Nat.mod_eq_of_lt hsrc1
  have hptrmod : (c.reg (rPtr P) + 1) % 2 ^ w = c.reg (rPtr P) + 1 :=
    Nat.mod_eq_of_lt hptr1
  have e1 : wrStep (batchProg P) w (fun _ => 0) c = { c with pc := 14, reg := c.reg, mem := c.mem } := by
    simp [wrStep, batchProg_setupProg, setupProg, hpc, hk0]
  have e2 : wrStep (batchProg P) w (fun _ => 0) { c with pc := 14, reg := c.reg, mem := c.mem } = { c with pc := 15, reg := Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w), mem := c.mem } := by
    simp [wrStep, batchProg_setupProg, setupProg]
  have e3 : wrStep (batchProg P) w (fun _ => 0) { c with pc := 15, reg := Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w), mem := c.mem } = { c with pc := 16, reg := Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w), mem := Function.update c.mem (c.reg (rPtr P)) (c.mem (c.reg (rSrc P)) % 2 ^ w) } := by
    simp [wrStep, batchProg_setupProg, setupProg, d9]
  have e4 : wrStep (batchProg P) w (fun _ => 0) { c with pc := 16, reg := Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w), mem := Function.update c.mem (c.reg (rPtr P)) (c.mem (c.reg (rSrc P)) % 2 ^ w) } = { c with pc := 17, reg := Function.update (Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w)) (rSrc P) (c.reg (rSrc P) + 1), mem := Function.update c.mem (c.reg (rPtr P)) (c.mem (c.reg (rSrc P)) % 2 ^ w) } := by
    simp [wrStep, batchProg_setupProg, setupProg, d1, d2, hZ, hSrcX, hZX, hsrcmod]
  have e5 : wrStep (batchProg P) w (fun _ => 0) { c with pc := 17, reg := Function.update (Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w)) (rSrc P) (c.reg (rSrc P) + 1), mem := Function.update c.mem (c.reg (rPtr P)) (c.mem (c.reg (rSrc P)) % 2 ^ w) } = { c with pc := 18, reg := Function.update (Function.update (Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w)) (rSrc P) (c.reg (rSrc P) + 1)) (rPtr P) (c.reg (rPtr P) + 1), mem := Function.update c.mem (c.reg (rPtr P)) (c.mem (c.reg (rSrc P)) % 2 ^ w) } := by
    simp [wrStep, batchProg_setupProg, setupProg, d1, d2, d3, d4, hZ, hPtrX, hptrmod]
  have e6 : wrStep (batchProg P) w (fun _ => 0) { c with pc := 18, reg := Function.update (Function.update (Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w)) (rSrc P) (c.reg (rSrc P) + 1)) (rPtr P) (c.reg (rPtr P) + 1), mem := Function.update c.mem (c.reg (rPtr P)) (c.mem (c.reg (rSrc P)) % 2 ^ w) } = { c with pc := 19, reg := Function.update (Function.update (Function.update (Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w)) (rSrc P) (c.reg (rSrc P) + 1)) (rPtr P) (c.reg (rPtr P) + 1)) (rT P) (c.reg (rT P) - 1), mem := Function.update c.mem (c.reg (rPtr P)) (c.mem (c.reg (rSrc P)) % 2 ^ w) } := by
    simp [wrStep, batchProg_setupProg, setupProg, d1, d2, d3, d4, d5, d6, d7, d8, d10, hZ, hTk, hTkmod, hkmod]
  have e7 : wrStep (batchProg P) w (fun _ => 0) { c with pc := 19, reg := Function.update (Function.update (Function.update (Function.update c.reg (rX P) (c.mem (c.reg (rSrc P)) % 2 ^ w)) (rSrc P) (c.reg (rSrc P) + 1)) (rPtr P) (c.reg (rPtr P) + 1)) (rT P) (c.reg (rT P) - 1), mem := Function.update c.mem (c.reg (rPtr P)) (c.mem (c.reg (rSrc P)) % 2 ^ w) } = c' := by
    simp [wrStep, batchProg_setupProg, setupProg, c']
  have hrun : (wrStep (batchProg P) w (fun _ => 0))^[7] c = c' := by
    rw [show (7:ℕ) = 6+1 by norm_num, Function.iterate_succ_apply, e1]
    rw [show (6:ℕ) = 5+1 by norm_num, Function.iterate_succ_apply, e2]
    rw [show (5:ℕ) = 4+1 by norm_num, Function.iterate_succ_apply, e3]
    rw [show (4:ℕ) = 3+1 by norm_num, Function.iterate_succ_apply, e4]
    rw [show (3:ℕ) = 2+1 by norm_num, Function.iterate_succ_apply, e5]
    rw [show (2:ℕ) = 1+1 by norm_num, Function.iterate_succ_apply, e6]
    rw [show (1:ℕ) = 0+1 by norm_num, Function.iterate_succ_apply, e7]
    rfl
  have hreg : ∀ r, r ≠ rX P → r ≠ rSrc P → r ≠ rPtr P → r ≠ rT P → c'.reg r = c.reg r := by
    intro r h1 h2 h3 h4
    simp only [c']
    rw [Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1]
  have e1 : c'.reg (rB P) = c.reg (rB P) := hreg _ (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num))
  have e2 : c'.reg (rM0 P) = c.reg (rM0 P) := hreg _ (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num))
  have e3 : c'.reg (rCnt P) = c.reg (rCnt P) := hreg _ (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num))
  have e4 : c'.reg (rAptr P) = c.reg (rAptr P) := hreg _ (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num))
  have e5 : c'.reg (rO P) = c.reg (rO P) := hreg _ (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num))
  have e6 : c'.reg (rZ P) = c.reg (rZ P) := hreg _ (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num))
  have e7 : c'.reg (rT P) = c.reg (rT P) - 1 := by
    simp only [c']
    rw [Function.update_self]
  have e8 : c'.reg (rSrc P) = c.reg (rSrc P) + 1 := by
    simp only [c']
    rw [Function.update_of_ne (by simp [rSrc, rT] : rSrc P ≠ rT P),
      Function.update_of_ne (by simp [rSrc, rPtr] : rSrc P ≠ rPtr P), Function.update_self]
  have e9 : c'.reg (rPtr P) = c.reg (rPtr P) + 1 := by
    simp only [c']
    rw [Function.update_of_ne (by simp [rPtr, rT] : rPtr P ≠ rT P), Function.update_self]
  refine ⟨c', hrun, ?_⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, hB']
  · rw [e2, hM0]
  · rw [e3, hCnt]
  · rw [e4, hAptr]
  · rw [e5, hO]
  · rw [e6, hZ]
  · rw [e7, hTval]
  · rw [e8, hSrcval]
  · rw [e9, hPtrval]
  · intro a ha
    simp only [c']
    rw [Function.update_of_ne (by omega : a ≠ c.reg (rPtr P))]
    exact hmemL a ha
  · intro a ha
    simp only [c', Function.update_apply]
    by_cases hae : a = c.reg (rPtr P)
    · rw [if_pos hae, hval]
      have hidx : a - B = 2 * x.pairs.length - k - 1 := by rw [hae, hPtr]; omega
      rw [if_pos (by omega), hidx]
    · rw [if_neg hae, hmemU a ha]
      by_cases hlt : a < B + (2 * x.pairs.length - (k + 1))
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]

lemma memAt_eq_ite {B : ℕ} {l : List ℕ} {a : ℕ} (ha : B ≤ a) :
    memAt B l a = if a < B + l.length then l.getD (a - B) 0 else 0 := by
  rw [memAt_of_le ha]
  by_cases h : a - B < l.length
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- The final state of the setupProg, ready to enter the expanded program. -/
structure PreOut (P : List WRInstr) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 32
  rB : c.reg (rB P) = B
  rM0 : c.reg (rM0 P) = x.pairs.length
  rCnt : c.reg (rCnt P) = x.pairs.length
  rAptr : c.reg (rAptr P) = B + 2 * x.pairs.length
  rO : c.reg (rO P) = 0
  rZ : c.reg (rZ P) = 1
  rPtr : c.reg (rPtr P) = B
  memL : ∀ a, a < B → c.mem a = x.enc.getD a 0
  memU : ∀ a, B ≤ a → c.mem a = memAt B (wrPairs x.pairs) a

lemma preInv_finish (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (hB : B = 4 * x.enc.length + 100) (hBw : B < 2 ^ w) (c : WRCfg) (hinv : preInv P x B 0 c) :
    ∃ c', (wrStep (batchProg P) w (fun _ => 0))^[3] c = c' ∧ PreOut P x B c' := by
  obtain ⟨hpc, hB', hM0, hCnt, hAptr, hO, hZ, hT, hSrc, hPtr, hmemL, hmemU⟩ := hinv
  have hT0 : c.reg (rT P) = 0 := hT
  have e1 : wrStep (batchProg P) w (fun _ => 0) c = { c with pc := 20 } := by
    simp [wrStep, batchProg_setupProg, setupProg, hpc, hT0]
  have hmod : (c.reg (rB P) + c.reg (rO P)) % 2 ^ w = c.reg (rB P) + c.reg (rO P) := by
    rw [hO, hB']
    exact Nat.mod_eq_of_lt (by simpa using hBw)
  have e2 : wrStep (batchProg P) w (fun _ => 0) { c with pc := 20 } =
      { c with pc := 21, reg := Function.update c.reg (rPtr P) ((c.reg (rB P) + c.reg (rO P)) % 2 ^ w) } := by
    simp [wrStep, batchProg_setupProg, setupProg]
  have e3 : wrStep (batchProg P) w (fun _ => 0)
      { c with pc := 21, reg := Function.update c.reg (rPtr P) ((c.reg (rB P) + c.reg (rO P)) % 2 ^ w) } =
      { pc := 32, reg := Function.update c.reg (rPtr P) ((c.reg (rB P) + c.reg (rO P)) % 2 ^ w), mem := c.mem, rc := c.rc } := by
    simp [wrStep, batchProg_setupProg, setupProg]
  refine ⟨wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) c)), rfl, ?_⟩
  have hstate : wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) (wrStep (batchProg P) w (fun _ => 0) c))
      = { pc := 32, reg := Function.update c.reg (rPtr P) ((c.reg (rB P) + c.reg (rO P)) % 2 ^ w), mem := c.mem, rc := c.rc } := by
    rw [e1, e2, e3]
  rw [hstate]
  have hreg : ∀ r, r ≠ rPtr P → (Function.update c.reg (rPtr P) ((c.reg (rB P) + c.reg (rO P)) % 2 ^ w)) r = c.reg r := by
    intro r h
    exact Function.update_of_ne h _ _
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only []
  · rw [hreg _ (by simp [rB, rPtr])]; exact hB'
  · rw [hreg _ (by simp [rM0, rPtr])]; exact hM0
  · rw [hreg _ (by simp [rCnt, rPtr])]; exact hCnt
  · rw [hreg _ (by simp [rAptr, rPtr])]; exact hAptr
  · rw [hreg _ (by simp [rO, rPtr])]; exact hO
  · rw [hreg _ (by simp [rZ, rPtr])]; exact hZ
  · rw [Function.update_self, hmod, hB', hO]; omega
  · intro a ha; exact hmemL a ha
  · intro a ha
    rw [hmemU a ha, memAt_eq_ite ha, wrPairs_length]
    simp

lemma setupProg_loop (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (hB : B = 4 * x.enc.length + 100)
    (hbig : 4 * x.enc.length + 100 + 3 * x.pairs.length + 1 < 2 ^ w)
    (hwords : ∀ y ∈ wrPairs x.pairs, y < 2 ^ w) :
    ∀ (k : ℕ), k ≤ 2 * x.pairs.length → ∀ c : WRCfg, preInv P x B k c →
      ∃ c', (wrStep (batchProg P) w (fun _ => 0))^[7 * k + 3] c = c' ∧ PreOut P x B c' := by
  intro k
  induction k with
  | zero =>
    intro _ c hinv
    simpa using preInv_finish P w x B hB (by omega) c hinv
  | succ k ih =>
    intro hk c hinv
    obtain ⟨c1, h1, hinv1⟩ := preInv_step P w x B k hB (by omega) hbig hwords c hinv
    obtain ⟨c2, h2, hout⟩ := ih (by omega) c1 hinv1
    refine ⟨c2, ?_, hout⟩
    rw [show 7 * (k + 1) + 3 = (7 * k + 3) + 7 by ring, Function.iterate_add_apply, h1, h2]






/-! ### Generic single-instruction steps -/

lemma step_const {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d v : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.const d v)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (v % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_load {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.load d a)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (s.mem (s.reg a) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_store {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc a r : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.store a r)) :
    wrStep prog w tape s = { s with pc := pc + 1, mem := Function.update s.mem (s.reg a) (s.reg r) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_add {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.add d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a + s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_sub {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.sub d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a - s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_mul {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.mul d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a * s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_jmp {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc t : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.jmp t)) :
    wrStep prog w tape s = { s with pc := t } := by
  rw [← hpc] at h
  simp only [wrStep, h]

lemma step_jz {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc a t : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.jz a t)) :
    wrStep prog w tape s = { s with pc := if s.reg a = 0 then t else pc + 1 } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]
  by_cases h0 : s.reg a = 0 <;> simp [h0]

lemma step_halt {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some .halt) :
    wrStep prog w tape s = { s with pc := prog.length } := by
  rw [← hpc] at h
  simp only [wrStep, h]

/-! ### The driver: instruction lookup -/

/-- Start of the driver part of the batch program. -/
def drvStart (P : List WRInstr) : ℕ := 32 + 4 * P.length

lemma drv_get0 (P : List WRInstr) : (batchProg P)[drvStart P + 0]? = some (.const (rT P) 0) := by
  rw [show drvStart P + 0 = 32 + 4 * P.length + 0 from rfl, batchProg_driver P 0 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get1 (P : List WRInstr) : (batchProg P)[drvStart P + 1]? = some (.load (rY P) (rT P)) := by
  rw [show drvStart P + 1 = 32 + 4 * P.length + 1 from rfl, batchProg_driver P 1 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get2 (P : List WRInstr) : (batchProg P)[drvStart P + 2]? = some (.store (rAptr P) (rY P)) := by
  rw [show drvStart P + 2 = 32 + 4 * P.length + 2 from rfl, batchProg_driver P 2 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get3 (P : List WRInstr) : (batchProg P)[drvStart P + 3]? = some (.const (rT P) 1) := by
  rw [show drvStart P + 3 = 32 + 4 * P.length + 3 from rfl, batchProg_driver P 3 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get4 (P : List WRInstr) : (batchProg P)[drvStart P + 4]? = some (.add (rAptr P) (rAptr P) (rZ P)) := by
  rw [show drvStart P + 4 = 32 + 4 * P.length + 4 from rfl, batchProg_driver P 4 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get5 (P : List WRInstr) : (batchProg P)[drvStart P + 5]? = some (.jz (rCnt P) (drvStart P + 19)) := by
  rw [show drvStart P + 5 = 32 + 4 * P.length + 5 from rfl, batchProg_driver P 5 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get6 (P : List WRInstr) : (batchProg P)[drvStart P + 6]? = some (.load (rX P) (rPtr P)) := by
  rw [show drvStart P + 6 = 32 + 4 * P.length + 6 from rfl, batchProg_driver P 6 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get7 (P : List WRInstr) : (batchProg P)[drvStart P + 7]? = some (.const (rT P) 0) := by
  rw [show drvStart P + 7 = 32 + 4 * P.length + 7 from rfl, batchProg_driver P 7 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get8 (P : List WRInstr) : (batchProg P)[drvStart P + 8]? = some (.store (rT P) (rX P)) := by
  rw [show drvStart P + 8 = 32 + 4 * P.length + 8 from rfl, batchProg_driver P 8 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get9 (P : List WRInstr) : (batchProg P)[drvStart P + 9]? = some (.const (rT P) 1) := by
  rw [show drvStart P + 9 = 32 + 4 * P.length + 9 from rfl, batchProg_driver P 9 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get10 (P : List WRInstr) : (batchProg P)[drvStart P + 10]? = some (.add (rY P) (rPtr P) (rT P)) := by
  rw [show drvStart P + 10 = 32 + 4 * P.length + 10 from rfl, batchProg_driver P 10 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get11 (P : List WRInstr) : (batchProg P)[drvStart P + 11]? = some (.load (rX P) (rY P)) := by
  rw [show drvStart P + 11 = 32 + 4 * P.length + 11 from rfl, batchProg_driver P 11 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get12 (P : List WRInstr) : (batchProg P)[drvStart P + 12]? = some (.store (rT P) (rX P)) := by
  rw [show drvStart P + 12 = 32 + 4 * P.length + 12 from rfl, batchProg_driver P 12 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get13 (P : List WRInstr) : (batchProg P)[drvStart P + 13]? = some (.const (rT P) 2) := by
  rw [show drvStart P + 13 = 32 + 4 * P.length + 13 from rfl, batchProg_driver P 13 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get14 (P : List WRInstr) : (batchProg P)[drvStart P + 14]? = some (.add (rPtr P) (rPtr P) (rT P)) := by
  rw [show drvStart P + 14 = 32 + 4 * P.length + 14 from rfl, batchProg_driver P 14 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get15 (P : List WRInstr) : (batchProg P)[drvStart P + 15]? = some (.sub (rCnt P) (rCnt P) (rZ P)) := by
  rw [show drvStart P + 15 = 32 + 4 * P.length + 15 from rfl, batchProg_driver P 15 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get16 (P : List WRInstr) : (batchProg P)[drvStart P + 16]? = some (.const 0 2) := by
  rw [show drvStart P + 16 = 32 + 4 * P.length + 16 from rfl, batchProg_driver P 16 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get17 (P : List WRInstr) : (batchProg P)[drvStart P + 17]? = some (.jmp pre) := by
  rw [show drvStart P + 17 = 32 + 4 * P.length + 17 from rfl, batchProg_driver P 17 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get19 (P : List WRInstr) : (batchProg P)[drvStart P + 19]? = some (.sub (rSrc P) (rAptr P) (rM0 P)) := by
  rw [show drvStart P + 19 = 32 + 4 * P.length + 19 from rfl, batchProg_driver P 19 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get20 (P : List WRInstr) : (batchProg P)[drvStart P + 20]? = some (.const (rDst P) 0) := by
  rw [show drvStart P + 20 = 32 + 4 * P.length + 20 from rfl, batchProg_driver P 20 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get21 (P : List WRInstr) : (batchProg P)[drvStart P + 21]? = some (.add (rM P) (rM0 P) (rO P)) := by
  rw [show drvStart P + 21 = 32 + 4 * P.length + 21 from rfl, batchProg_driver P 21 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get22 (P : List WRInstr) : (batchProg P)[drvStart P + 22]? = some (.jz (rM P) (drvStart P + 30)) := by
  rw [show drvStart P + 22 = 32 + 4 * P.length + 22 from rfl, batchProg_driver P 22 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get23 (P : List WRInstr) : (batchProg P)[drvStart P + 23]? = some (.load (rX P) (rSrc P)) := by
  rw [show drvStart P + 23 = 32 + 4 * P.length + 23 from rfl, batchProg_driver P 23 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get24 (P : List WRInstr) : (batchProg P)[drvStart P + 24]? = some (.store (rDst P) (rX P)) := by
  rw [show drvStart P + 24 = 32 + 4 * P.length + 24 from rfl, batchProg_driver P 24 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get25 (P : List WRInstr) : (batchProg P)[drvStart P + 25]? = some (.add (rSrc P) (rSrc P) (rZ P)) := by
  rw [show drvStart P + 25 = 32 + 4 * P.length + 25 from rfl, batchProg_driver P 25 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get26 (P : List WRInstr) : (batchProg P)[drvStart P + 26]? = some (.add (rDst P) (rDst P) (rZ P)) := by
  rw [show drvStart P + 26 = 32 + 4 * P.length + 26 from rfl, batchProg_driver P 26 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get27 (P : List WRInstr) : (batchProg P)[drvStart P + 27]? = some (.sub (rM P) (rM P) (rZ P)) := by
  rw [show drvStart P + 27 = 32 + 4 * P.length + 27 from rfl, batchProg_driver P 27 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get28 (P : List WRInstr) : (batchProg P)[drvStart P + 28]? = some (.jmp (drvStart P + 22)) := by
  rw [show drvStart P + 28 = 32 + 4 * P.length + 28 from rfl, batchProg_driver P 28 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get30 (P : List WRInstr) : (batchProg P)[drvStart P + 30]? = some (.add 0 (rM0 P) (rO P)) := by
  rw [show drvStart P + 30 = 32 + 4 * P.length + 30 from rfl, batchProg_driver P 30 (by norm_num)]
  simp [driver, drvStart, pre]

lemma drv_get31 (P : List WRInstr) : (batchProg P)[drvStart P + 31]? = some (.halt) := by
  rw [show drvStart P + 31 = 32 + 4 * P.length + 31 from rfl, batchProg_driver P 31 (by norm_num)]
  simp [driver, drvStart, pre]

/-! ### Pair list lookups -/

lemma wrPairs_getD_two_mul (l : List (ℕ × ℕ)) (i : ℕ) :
    (wrPairs l).getD (2 * i) 0 = (l.getD i (0, 0)).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hi : i < l.length
  · rw [wrPairs_getElem?_fst l i hi, List.getElem?_eq_getElem hi]
    rfl
  · have h2 : ¬ 2 * i < (wrPairs l).length := by rw [wrPairs_length]; omega
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

lemma wrPairs_getD_two_mul_add_one (l : List (ℕ × ℕ)) (i : ℕ) :
    (wrPairs l).getD (2 * i + 1) 0 = (l.getD i (0, 0)).2 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hi : i < l.length
  · rw [wrPairs_getElem?_snd l i hi, List.getElem?_eq_getElem hi]
    rfl
  · have h2 : ¬ 2 * i + 1 < (wrPairs l).length := by rw [wrPairs_length]; omega
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

lemma wrOutput_singleton {s : WRCfg} {a : ℕ} (h : wrOutput s = [a]) :
    s.reg 0 = 1 ∧ s.mem 0 = a := by
  unfold wrOutput at h
  have hlen : (List.range (s.reg 0)).length = 1 := by
    rw [← List.length_map, h]; rfl
  have h1 : s.reg 0 = 1 := by simpa using hlen
  refine ⟨h1, ?_⟩
  rw [h1] at h
  simpa using h

/-! ### `wrFeed` facts -/

lemma wrFeed_reg_zero (s : WRCfg) (a b : ℕ) : (wrFeed s [a, b]).reg 0 = 2 := by
  simp [wrFeed]
lemma wrFeed_reg_of_ne (s : WRCfg) (l : List ℕ) {r : ℕ} (hr : r ≠ 0) :
    (wrFeed s l).reg r = s.reg r := by
  simp [wrFeed, hr]
lemma wrFeed_mem_zero (s : WRCfg) (a b : ℕ) : (wrFeed s [a, b]).mem 0 = a := by
  simp [wrFeed]
lemma wrFeed_mem_one (s : WRCfg) (a b : ℕ) : (wrFeed s [a, b]).mem 1 = b := by
  simp [wrFeed]
lemma wrFeed_mem_of_ge_two (s : WRCfg) (a b : ℕ) {i : ℕ} (h : 2 ≤ i) :
    (wrFeed s [a, b]).mem i = s.mem i := by
  simp [wrFeed]
  omega

/-! ### The driver invariant -/

structure DrvInv (P : List WRInstr) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ) (j : ℕ)
    (s : WRCfg) (ans : List ℕ) (c : WRCfg) : Prop where
  pc : c.pc = drvStart P + 5
  rB : c.reg (rB P) = B
  rO : c.reg (rO P) = 0
  rZ : c.reg (rZ P) = 1
  rM0 : c.reg (rM0 P) = x.pairs.length
  rAptr : c.reg (rAptr P) = B + 2 * x.pairs.length + 1 + j
  rCnt : c.reg (rCnt P) = x.pairs.length - j
  rPtr : c.reg (rPtr P) = B + 2 * j
  regle : ∀ r ≤ maxReg P, c.reg r = s.reg r
  memL : ∀ a < B, c.mem a = s.mem a
  memPairs : ∀ i, 2 * j + i < 2 * x.pairs.length →
    c.mem (B + 2 * j + i) = (wrPairs x.pairs).getD (2 * j + i) 0
  memAns : ∀ i < j, c.mem (B + 2 * x.pairs.length + 1 + i) = ans.getD i 0
  anslen : ans.length = j
  rc : c.rc = s.rc

/-! ### The feed block (driver instructions 5 to 17) -/

lemma feed_block (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (c s : WRCfg) (ans : List ℕ) (j : ℕ) (p : ℕ × ℕ)
    (hinv : DrvInv P x B j s ans c) (hj : j < x.pairs.length) (hp : x.pairs[j] = p)
    (hp1 : p.1 < 2 ^ w) (hp2 : p.2 < 2 ^ w)
    (hw2 : 2 < 2 ^ w) (hbig : B + 2 * x.pairs.length + 3 < 2 ^ w) :
    ∃ c', (wrStep (batchProg P) w (fun _ => 0))^[13] c = c' ∧ c'.pc = pre ∧
      (∀ r ≤ maxReg P, c'.reg r = (wrFeed s [p.1, p.2]).reg r) ∧
      (∀ a < B, c'.mem a = (wrFeed s [p.1, p.2]).mem a) ∧
      c'.reg (rB P) = B ∧ c'.reg (rAptr P) = B + 2 * x.pairs.length + 1 + j ∧
      c'.reg (rCnt P) = x.pairs.length - (j + 1) ∧ c'.reg (rPtr P) = B + 2 * (j + 1) ∧
      c'.reg (rO P) = 0 ∧ c'.reg (rZ P) = 1 ∧ c'.reg (rM0 P) = x.pairs.length ∧
      (∀ a, a ≠ 0 → a ≠ 1 → c'.mem a = c.mem a) ∧
      c'.mem 0 = p.1 ∧ c'.mem 1 = p.2 ∧ c'.rc = c.rc := by
  have hcnt0 : c.reg (rCnt P) ≠ 0 := by rw [hinv.rCnt]; omega
  let c1 : WRCfg := { c with pc := drvStart P + 6 }
  have h1 : wrStep (batchProg P) w (fun _ => 0) c = c1 := by
    rw [step_jz (s := c) (pc := drvStart P + 5) hinv.pc (drv_get5 P), if_neg hcnt0]
  let c2 : WRCfg := { c1 with pc := drvStart P + 7, reg := Function.update c1.reg (rX P) (c1.mem (c1.reg (rPtr P)) % 2 ^ w) }
  have h2 : wrStep (batchProg P) w (fun _ => 0) c1 = c2 :=
    step_load (s := c1) (pc := drvStart P + 6) rfl (drv_get6 P)
  let c3 : WRCfg := { c2 with pc := drvStart P + 8, reg := Function.update c2.reg (rT P) (0 % 2 ^ w) }
  have h3 : wrStep (batchProg P) w (fun _ => 0) c2 = c3 :=
    step_const (s := c2) (pc := drvStart P + 7) rfl (drv_get7 P)
  let c4 : WRCfg := { c3 with pc := drvStart P + 9, mem := Function.update c3.mem (c3.reg (rT P)) (c3.reg (rX P)) }
  have h4 : wrStep (batchProg P) w (fun _ => 0) c3 = c4 :=
    step_store (s := c3) (pc := drvStart P + 8) rfl (drv_get8 P)
  let c5 : WRCfg := { c4 with pc := drvStart P + 10, reg := Function.update c4.reg (rT P) (1 % 2 ^ w) }
  have h5 : wrStep (batchProg P) w (fun _ => 0) c4 = c5 :=
    step_const (s := c4) (pc := drvStart P + 9) rfl (drv_get9 P)
  let c6 : WRCfg := { c5 with pc := drvStart P + 11, reg := Function.update c5.reg (rY P) ((c5.reg (rPtr P) + c5.reg (rT P)) % 2 ^ w) }
  have h6 : wrStep (batchProg P) w (fun _ => 0) c5 = c6 :=
    step_add (s := c5) (pc := drvStart P + 10) rfl (drv_get10 P)
  let c7 : WRCfg := { c6 with pc := drvStart P + 12, reg := Function.update c6.reg (rX P) (c6.mem (c6.reg (rY P)) % 2 ^ w) }
  have h7 : wrStep (batchProg P) w (fun _ => 0) c6 = c7 :=
    step_load (s := c6) (pc := drvStart P + 11) rfl (drv_get11 P)
  let c8 : WRCfg := { c7 with pc := drvStart P + 13, mem := Function.update c7.mem (c7.reg (rT P)) (c7.reg (rX P)) }
  have h8 : wrStep (batchProg P) w (fun _ => 0) c7 = c8 :=
    step_store (s := c7) (pc := drvStart P + 12) rfl (drv_get12 P)
  let c9 : WRCfg := { c8 with pc := drvStart P + 14, reg := Function.update c8.reg (rT P) (2 % 2 ^ w) }
  have h9 : wrStep (batchProg P) w (fun _ => 0) c8 = c9 :=
    step_const (s := c8) (pc := drvStart P + 13) rfl (drv_get13 P)
  let c10 : WRCfg := { c9 with pc := drvStart P + 15, reg := Function.update c9.reg (rPtr P) ((c9.reg (rPtr P) + c9.reg (rT P)) % 2 ^ w) }
  have h10 : wrStep (batchProg P) w (fun _ => 0) c9 = c10 :=
    step_add (s := c9) (pc := drvStart P + 14) rfl (drv_get14 P)
  let c11 : WRCfg := { c10 with pc := drvStart P + 16, reg := Function.update c10.reg (rCnt P) ((c10.reg (rCnt P) - c10.reg (rZ P)) % 2 ^ w) }
  have h11 : wrStep (batchProg P) w (fun _ => 0) c10 = c11 :=
    step_sub (s := c10) (pc := drvStart P + 15) rfl (drv_get15 P)
  let c12 : WRCfg := { c11 with pc := drvStart P + 17, reg := Function.update c11.reg 0 (2 % 2 ^ w) }
  have h12 : wrStep (batchProg P) w (fun _ => 0) c11 = c12 :=
    step_const (s := c11) (pc := drvStart P + 16) rfl (drv_get16 P)
  let c13 : WRCfg := { c12 with pc := pre }
  have h13 : wrStep (batchProg P) w (fun _ => 0) c12 = c13 :=
    step_jmp (s := c12) (pc := drvStart P + 17) rfl (drv_get17 P)
  have hrun : (wrStep (batchProg P) w (fun _ => 0))^[13] c = c13 := by
    rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2,
      Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4,
      Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6,
      Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8,
      Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10,
      Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12,
      Function.iterate_succ_apply, h13]
    rfl
  have h1mod : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have hshape_mem0 : c13.mem 0 = c.mem (c.reg (rPtr P)) % 2 ^ w := by
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rT, rX, rY, rPtr, rCnt, Nat.zero_mod, h1mod, hw2]
  have hne0 : (c.reg (maxReg P + 10) + 1) % 2 ^ w ≠ 0 := by
    have h : c.reg (maxReg P + 10) = B + 2 * j := hinv.rPtr
    rw [h, Nat.mod_eq_of_lt (show B + 2 * j + 1 < 2 ^ w by omega)]
    omega
  have hshape_mem1 : c13.mem 1 = c.mem ((c.reg (rPtr P) + 1) % 2 ^ w) % 2 ^ w := by
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rT, rX, rY, rPtr, rCnt, Nat.zero_mod, h1mod, hw2, hne0]
  have hshape_reg0 : c13.reg 0 = 2 % 2 ^ w := by
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rT, rX, rY, rPtr, rCnt, Nat.zero_mod, h1mod, hw2]
  have hshape_regle : ∀ r, r ≠ 0 → r ≠ rT P → r ≠ rX P → r ≠ rY P → r ≠ rPtr P →
      r ≠ rCnt P → c13.reg r = c.reg r := by
    intro r h0 hT hX hY hP hC
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rZ, Nat.zero_mod, h1mod, h0, hT, hX, hY, hP, hC]
  have hshape_rB : c13.reg (rB P) = c.reg (rB P) := by
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rB, rT, rX, rY, rPtr, rCnt, Nat.zero_mod, h1mod]
  have hshape_rAptr : c13.reg (rAptr P) = c.reg (rAptr P) := by
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rAptr, rT, rX, rY, rPtr, rCnt, Nat.zero_mod, h1mod]
  have hshape_rCnt : c13.reg (rCnt P) = (c.reg (rCnt P) - c.reg (rZ P)) % 2 ^ w := by
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rT, rX, rY, rPtr, rCnt, rZ, Nat.zero_mod, h1mod]
  have hshape_rPtr : c13.reg (rPtr P) = (c.reg (rPtr P) + 2 % 2 ^ w) % 2 ^ w := by
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rT, rX, rY, rPtr, rCnt, rZ, Nat.zero_mod, h1mod, hne0]
  have hshape_rO : c13.reg (rO P) = c.reg (rO P) := by
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rO, rT, rX, rY, rPtr, rCnt, Nat.zero_mod, h1mod]
  have hshape_rZ : c13.reg (rZ P) = c.reg (rZ P) := by
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rZ, rT, rX, rY, rPtr, rCnt, Nat.zero_mod, h1mod]
  have hshape_rM0 : c13.reg (rM0 P) = c.reg (rM0 P) := by
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rM0, rT, rX, rY, rPtr, rCnt, Nat.zero_mod, h1mod]
  have hshape_frame : ∀ a, a ≠ 0 → a ≠ 1 → c13.mem a = c.mem a := by
    intro a h0 h1
    simp only [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    simp [Function.update_apply, rT, rX, rY, rPtr, rCnt, Nat.zero_mod, h1mod, h0, h1]
  have hm0 : c13.mem 0 = p.1 := by
    have hpair := hinv.memPairs 0 (by omega)
    simp only [Nat.add_zero] at hpair
    rw [hshape_mem0, hinv.rPtr, hpair, wrPairs_getD_two_mul,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hp]
    exact Nat.mod_eq_of_lt hp1
  have hm1 : c13.mem 1 = p.2 := by
    rw [hshape_mem1, hinv.rPtr,
      show (B + 2 * j + 1) % 2 ^ w = B + 2 * j + 1 from Nat.mod_eq_of_lt (by omega),
      hinv.memPairs 1 (by omega), wrPairs_getD_two_mul_add_one,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hp]
    exact Nat.mod_eq_of_lt hp2
  have hmem0 : c13.reg 0 = 2 := by
    rw [hshape_reg0, Nat.mod_eq_of_lt hw2]
  have hrB : c13.reg (rB P) = B := by rw [hshape_rB, hinv.rB]
  have hrAptr : c13.reg (rAptr P) = B + 2 * x.pairs.length + 1 + j := by
    rw [hshape_rAptr, hinv.rAptr]
  have hrCnt : c13.reg (rCnt P) = x.pairs.length - (j + 1) := by
    rw [hshape_rCnt, hinv.rCnt, hinv.rZ]
    rw [Nat.mod_eq_of_lt (show x.pairs.length - j - 1 < 2 ^ w by omega)]
    omega
  have hrPtr : c13.reg (rPtr P) = B + 2 * (j + 1) := by
    rw [hshape_rPtr, show (2 % 2 ^ w) = 2 from Nat.mod_eq_of_lt hw2, hinv.rPtr]
    rw [Nat.mod_eq_of_lt (show B + 2 * j + 2 < 2 ^ w by omega)]
    omega
  have hrO : c13.reg (rO P) = 0 := by rw [hshape_rO, hinv.rO]
  have hrZ : c13.reg (rZ P) = 1 := by rw [hshape_rZ, hinv.rZ]
  have hrM0 : c13.reg (rM0 P) = x.pairs.length := by rw [hshape_rM0, hinv.rM0]
  have hregle' : ∀ r ≤ maxReg P, c13.reg r = (wrFeed s [p.1, p.2]).reg r := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [wrFeed_reg_zero, hmem0]
    · rw [wrFeed_reg_of_ne s _ hr0,
        hshape_regle r hr0 (by simp only [rT]; omega) (by simp only [rX]; omega)
          (by simp only [rY]; omega) (by simp only [rPtr]; omega) (by simp only [rCnt]; omega),
        hinv.regle r hr]
  have hmemL' : ∀ a < B, c13.mem a = (wrFeed s [p.1, p.2]).mem a := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0; rw [wrFeed_mem_zero, hm0]
    · by_cases ha1 : a = 1
      · subst ha1; rw [wrFeed_mem_one, hm1]
      · rw [wrFeed_mem_of_ge_two s p.1 p.2 (by omega),
          hshape_frame a ha0 ha1, hinv.memL a ha]
  exact ⟨c13, hrun, by simp [c13], hregle', hmemL', hrB, hrAptr, hrCnt, hrPtr, hrO, hrZ,
    hrM0, hshape_frame, hm0, hm1, rfl⟩

/-! ### The save block (driver instructions 0 to 4) -/

lemma save_block (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (c s : WRCfg) (ans : List ℕ) (j a : ℕ)
    (hpc : c.pc = drvStart P) (hj : j < x.pairs.length)
    (hrB : c.reg (rB P) = B) (hrO : c.reg (rO P) = 0) (hrZ : c.reg (rZ P) = 1)
    (hrM0 : c.reg (rM0 P) = x.pairs.length)
    (hrAptr : c.reg (rAptr P) = B + 2 * x.pairs.length + 1 + j)
    (hrCnt : c.reg (rCnt P) = x.pairs.length - (j + 1))
    (hrPtr : c.reg (rPtr P) = B + 2 * (j + 1))
    (hregle : ∀ r ≤ maxReg P, c.reg r = s.reg r)
    (hmemL : ∀ b < B, c.mem b = s.mem b)
    (hmemPairs : ∀ i, 2 * (j + 1) + i < 2 * x.pairs.length →
      c.mem (B + 2 * (j + 1) + i) = (wrPairs x.pairs).getD (2 * (j + 1) + i) 0)
    (hmemAns : ∀ i < j, c.mem (B + 2 * x.pairs.length + 1 + i) = ans.getD i 0)
    (hanslen : ans.length = j)
    (hmem0 : c.mem 0 = a) (ha : a < 2 ^ w) (hrc : c.rc = s.rc)
    (hAptr : B + 2 * x.pairs.length + 1 + j + 1 < 2 ^ w) :
    ∃ c', (wrStep (batchProg P) w (fun _ => 0))^[5] c = c' ∧
      DrvInv P x B (j + 1) s (ans ++ [a]) c' := by
  have h1mod : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  let d1 : WRCfg := { c with pc := drvStart P + 1, reg := Function.update c.reg (rT P) (0 % 2 ^ w) }
  have h1 : wrStep (batchProg P) w (fun _ => 0) c = d1 :=
    step_const (s := c) (pc := drvStart P) hpc (drv_get0 P)
  let d2 : WRCfg := { d1 with pc := drvStart P + 2, reg := Function.update d1.reg (rY P) (d1.mem (d1.reg (rT P)) % 2 ^ w) }
  have h2 : wrStep (batchProg P) w (fun _ => 0) d1 = d2 :=
    step_load (s := d1) (pc := drvStart P + 1) rfl (drv_get1 P)
  let d3 : WRCfg := { d2 with pc := drvStart P + 3, mem := Function.update d2.mem (d2.reg (rAptr P)) (d2.reg (rY P)) }
  have h3 : wrStep (batchProg P) w (fun _ => 0) d2 = d3 :=
    step_store (s := d2) (pc := drvStart P + 2) rfl (drv_get2 P)
  let d4 : WRCfg := { d3 with pc := drvStart P + 4, reg := Function.update d3.reg (rT P) (1 % 2 ^ w) }
  have h4 : wrStep (batchProg P) w (fun _ => 0) d3 = d4 :=
    step_const (s := d3) (pc := drvStart P + 3) rfl (drv_get3 P)
  let d5 : WRCfg := { d4 with pc := drvStart P + 5, reg := Function.update d4.reg (rAptr P) ((d4.reg (rAptr P) + d4.reg (rZ P)) % 2 ^ w) }
  have h5 : wrStep (batchProg P) w (fun _ => 0) d4 = d5 :=
    step_add (s := d4) (pc := drvStart P + 4) rfl (drv_get4 P)
  have hrun : (wrStep (batchProg P) w (fun _ => 0))^[5] c = d5 := by
    rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2,
      Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4,
      Function.iterate_succ_apply, h5]
    rfl
  have hshape_mem : d5.mem = Function.update c.mem (c.reg (rAptr P)) (c.mem 0 % 2 ^ w) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, Nat.zero_mod, h1mod]
  have hshape_regle : ∀ r ≤ maxReg P, d5.reg r = c.reg r := by
    intro r hr
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rX, rY, rPtr, rCnt, rAptr, rZ, Nat.zero_mod, h1mod,
      show r ≠ maxReg P + 2 by omega, show r ≠ maxReg P + 12 by omega,
      show r ≠ maxReg P + 13 by omega, show r ≠ maxReg P + 10 by omega,
      show r ≠ maxReg P + 11 by omega, show r ≠ maxReg P + 7 by omega,
      show r ≠ maxReg P + 3 by omega]
  have hshape_rAptr : d5.reg (rAptr P) = (c.reg (rAptr P) + c.reg (rZ P)) % 2 ^ w := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rZ, Nat.zero_mod, h1mod]
  have hshape_rCnt : d5.reg (rCnt P) = c.reg (rCnt P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rCnt, Nat.zero_mod, h1mod]
  have hshape_rPtr : d5.reg (rPtr P) = c.reg (rPtr P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rPtr, Nat.zero_mod, h1mod]
  have hshape_rB : d5.reg (rB P) = c.reg (rB P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rB, Nat.zero_mod, h1mod]
  have hshape_rO : d5.reg (rO P) = c.reg (rO P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rO, Nat.zero_mod, h1mod]
  have hshape_rZ : d5.reg (rZ P) = c.reg (rZ P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rZ, Nat.zero_mod, h1mod]
  have hshape_rM0 : d5.reg (rM0 P) = c.reg (rM0 P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rM0, Nat.zero_mod, h1mod]
  have hmem_store : ∀ b, b ≠ c.reg (rAptr P) → d5.mem b = c.mem b := by
    intro b hb
    rw [hshape_mem]
    simp [Function.update_apply, hb]
  have hmem_self : d5.mem (c.reg (rAptr P)) = a := by
    rw [hshape_mem, Function.update_self, hmem0, Nat.mod_eq_of_lt ha]
  have hAnsNew : d5.mem (B + 2 * x.pairs.length + 1 + j) = a := by
    rw [← hrAptr, hmem_self]
  have hregle' : ∀ r ≤ maxReg P, d5.reg r = s.reg r := by
    intro r hr
    rw [hshape_regle r hr, hregle r hr]
  have hmemL' : ∀ b < B, d5.mem b = s.mem b := by
    intro b hb
    rw [hmem_store b (by rw [hrAptr]; omega), hmemL b hb]
  have hmemPairs' : ∀ i, 2 * (j + 1) + i < 2 * x.pairs.length →
      d5.mem (B + 2 * (j + 1) + i) = (wrPairs x.pairs).getD (2 * (j + 1) + i) 0 := by
    intro i hi
    rw [hmem_store _ (by rw [hrAptr]; omega)]
    exact hmemPairs i hi
  have hmemAns' : ∀ i < j + 1, d5.mem (B + 2 * x.pairs.length + 1 + i) = (ans ++ [a]).getD i 0 := by
    intro i hi
    by_cases hij : i = j
    · rw [hij, hAnsNew, List.getD_append_right ans [a] 0 j (by omega), hanslen, Nat.sub_self]
      rfl
    · rw [hmem_store _ (by rw [hrAptr]; omega), hmemAns i (by omega),
        List.getD_append ans [a] 0 i (by omega)]
  refine ⟨d5, hrun, ?_⟩
  exact ⟨rfl, by rw [hshape_rB, hrB], by rw [hshape_rO, hrO], by rw [hshape_rZ, hrZ],
    by rw [hshape_rM0, hrM0],
    by rw [hshape_rAptr, hrAptr, hrZ, Nat.mod_eq_of_lt hAptr]; omega,
    by rw [hshape_rCnt, hrCnt],
    by rw [hshape_rPtr, hrPtr],
    hregle', hmemL', hmemPairs', hmemAns', by simp [hanslen], hrc⟩

lemma save_block_init (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (c s : WRCfg) (a : ℕ)
    (hpc : c.pc = drvStart P)
    (hrB : c.reg (rB P) = B) (hrO : c.reg (rO P) = 0) (hrZ : c.reg (rZ P) = 1)
    (hrM0 : c.reg (rM0 P) = x.pairs.length)
    (hrAptr : c.reg (rAptr P) = B + 2 * x.pairs.length)
    (hrCnt : c.reg (rCnt P) = x.pairs.length)
    (hrPtr : c.reg (rPtr P) = B)
    (hregle : ∀ r ≤ maxReg P, c.reg r = s.reg r)
    (hmemL : ∀ b < B, c.mem b = s.mem b)
    (hmemPairs : ∀ i, i < 2 * x.pairs.length →
      c.mem (B + i) = (wrPairs x.pairs).getD i 0)
    (hmem0 : c.mem 0 = a) (ha : a < 2 ^ w) (hrc : c.rc = s.rc)
    (hAptr : B + 2 * x.pairs.length + 1 < 2 ^ w) :
    ∃ c', (wrStep (batchProg P) w (fun _ => 0))^[5] c = c' ∧
      DrvInv P x B 0 s [] c' := by
  have h1mod : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  let d1 : WRCfg := { c with pc := drvStart P + 1, reg := Function.update c.reg (rT P) (0 % 2 ^ w) }
  have h1 : wrStep (batchProg P) w (fun _ => 0) c = d1 :=
    step_const (s := c) (pc := drvStart P) hpc (drv_get0 P)
  let d2 : WRCfg := { d1 with pc := drvStart P + 2, reg := Function.update d1.reg (rY P) (d1.mem (d1.reg (rT P)) % 2 ^ w) }
  have h2 : wrStep (batchProg P) w (fun _ => 0) d1 = d2 :=
    step_load (s := d1) (pc := drvStart P + 1) rfl (drv_get1 P)
  let d3 : WRCfg := { d2 with pc := drvStart P + 3, mem := Function.update d2.mem (d2.reg (rAptr P)) (d2.reg (rY P)) }
  have h3 : wrStep (batchProg P) w (fun _ => 0) d2 = d3 :=
    step_store (s := d2) (pc := drvStart P + 2) rfl (drv_get2 P)
  let d4 : WRCfg := { d3 with pc := drvStart P + 4, reg := Function.update d3.reg (rT P) (1 % 2 ^ w) }
  have h4 : wrStep (batchProg P) w (fun _ => 0) d3 = d4 :=
    step_const (s := d3) (pc := drvStart P + 3) rfl (drv_get3 P)
  let d5 : WRCfg := { d4 with pc := drvStart P + 5, reg := Function.update d4.reg (rAptr P) ((d4.reg (rAptr P) + d4.reg (rZ P)) % 2 ^ w) }
  have h5 : wrStep (batchProg P) w (fun _ => 0) d4 = d5 :=
    step_add (s := d4) (pc := drvStart P + 4) rfl (drv_get4 P)
  have hrun : (wrStep (batchProg P) w (fun _ => 0))^[5] c = d5 := by
    rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2,
      Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4,
      Function.iterate_succ_apply, h5]
    rfl
  have hshape_mem : d5.mem = Function.update c.mem (c.reg (rAptr P)) (c.mem 0 % 2 ^ w) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, Nat.zero_mod, h1mod]
  have hshape_regle : ∀ r ≤ maxReg P, d5.reg r = c.reg r := by
    intro r hr
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rX, rY, rPtr, rCnt, rAptr, rZ, Nat.zero_mod, h1mod,
      show r ≠ maxReg P + 2 by omega, show r ≠ maxReg P + 12 by omega,
      show r ≠ maxReg P + 13 by omega, show r ≠ maxReg P + 10 by omega,
      show r ≠ maxReg P + 11 by omega, show r ≠ maxReg P + 7 by omega,
      show r ≠ maxReg P + 3 by omega]
  have hshape_rAptr : d5.reg (rAptr P) = (c.reg (rAptr P) + c.reg (rZ P)) % 2 ^ w := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rZ, Nat.zero_mod, h1mod]
  have hshape_rCnt : d5.reg (rCnt P) = c.reg (rCnt P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rCnt, Nat.zero_mod, h1mod]
  have hshape_rPtr : d5.reg (rPtr P) = c.reg (rPtr P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rPtr, Nat.zero_mod, h1mod]
  have hshape_rB : d5.reg (rB P) = c.reg (rB P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rB, Nat.zero_mod, h1mod]
  have hshape_rO : d5.reg (rO P) = c.reg (rO P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rO, Nat.zero_mod, h1mod]
  have hshape_rZ : d5.reg (rZ P) = c.reg (rZ P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rZ, Nat.zero_mod, h1mod]
  have hshape_rM0 : d5.reg (rM0 P) = c.reg (rM0 P) := by
    simp only [d5, d4, d3, d2, d1]
    simp [Function.update_apply, rT, rY, rAptr, rM0, Nat.zero_mod, h1mod]
  have hmem_store : ∀ b, b ≠ c.reg (rAptr P) → d5.mem b = c.mem b := by
    intro b hb
    rw [hshape_mem]
    simp [Function.update_apply, hb]
  have hmem_self : d5.mem (c.reg (rAptr P)) = a := by
    rw [hshape_mem, Function.update_self, hmem0, Nat.mod_eq_of_lt ha]
  have hAnsNew : d5.mem (B + 2 * x.pairs.length) = a := by
    rw [← hrAptr, hmem_self]
  have hregle' : ∀ r ≤ maxReg P, d5.reg r = s.reg r := by
    intro r hr
    rw [hshape_regle r hr, hregle r hr]
  have hmemL' : ∀ b < B, d5.mem b = s.mem b := by
    intro b hb
    rw [hmem_store b (by rw [hrAptr]; omega), hmemL b hb]
  have hmemPairs' : ∀ i, 2 * 0 + i < 2 * x.pairs.length →
      d5.mem (B + 2 * 0 + i) = (wrPairs x.pairs).getD (2 * 0 + i) 0 := by
    intro i hi
    rw [hmem_store _ (by rw [hrAptr]; omega)]
    simpa using hmemPairs i (by simpa using hi)
  refine ⟨d5, hrun, ?_⟩
  exact ⟨rfl, by rw [hshape_rB, hrB], by rw [hshape_rO, hrO], by rw [hshape_rZ, hrZ],
    by rw [hshape_rM0, hrM0],
    by rw [hshape_rAptr, hrAptr, hrZ, Nat.mod_eq_of_lt hAptr],
    by rw [hshape_rCnt, hrCnt]; omega,
    by rw [hshape_rPtr, hrPtr]; omega,
    hregle', hmemL', hmemPairs', (by intro i hi; omega), rfl, hrc⟩

/-! ### The output copy loop (driver instructions 22 to 28) -/

lemma wrOutput_eq {s : WRCfg} {l : List ℕ} (h0 : s.reg 0 = l.length)
    (hm : ∀ i < l.length, s.mem i = l.getD i 0) : wrOutput s = l := by
  unfold wrOutput
  rw [h0]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    rw [hm i (by simpa using h1), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using h1)]
    rfl

lemma copy_step (P : List WRInstr) (w : ℕ) (S : ℕ) (ans : List ℕ) (k : ℕ) (c : WRCfg)
    (hpc : c.pc = drvStart P + 22)
    (hM : c.reg (rM P) = k + 1) (hZ : c.reg (rZ P) = 1)
    (hSrc : c.reg (rSrc P) = S + (ans.length - (k + 1)))
    (hDst : c.reg (rDst P) = ans.length - (k + 1))
    (hcopy : ∀ i < ans.length - (k + 1), c.mem i = ans.getD i 0)
    (hsrc : ∀ i, ans.length - (k + 1) ≤ i → i < ans.length → c.mem (S + i) = ans.getD i 0)
    (hS : ans.length ≤ S) (hSw : S + ans.length < 2 ^ w)
    (hk : k < ans.length) (hkw : k < 2 ^ w)
    (hans : ∀ x ∈ ans, x < 2 ^ w) :
    ∃ c', (wrStep (batchProg P) w (fun _ => 0))^[7] c = c' ∧ c'.pc = drvStart P + 22 ∧
      c'.reg (rM P) = k ∧ c'.reg (rZ P) = 1 ∧
      c'.reg (rSrc P) = S + (ans.length - k) ∧ c'.reg (rDst P) = ans.length - k ∧
      (∀ i < ans.length - k, c'.mem i = ans.getD i 0) ∧
      (∀ i, ans.length - k ≤ i → i < ans.length → c'.mem (S + i) = ans.getD i 0) ∧
      c'.reg (rM0 P) = c.reg (rM0 P) ∧ c'.reg (rO P) = c.reg (rO P) := by
  have hMne : c.reg (rM P) ≠ 0 := by rw [hM]; omega
  have h1mod : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  let e1 : WRCfg := { c with pc := drvStart P + 23 }
  have h1 : wrStep (batchProg P) w (fun _ => 0) c = e1 := by
    rw [step_jz (s := c) (pc := drvStart P + 22) hpc (drv_get22 P), if_neg hMne]
  let e2 : WRCfg := { e1 with pc := drvStart P + 24, reg := Function.update e1.reg (rX P) (e1.mem (e1.reg (rSrc P)) % 2 ^ w) }
  have h2 : wrStep (batchProg P) w (fun _ => 0) e1 = e2 :=
    step_load (s := e1) (pc := drvStart P + 23) rfl (drv_get23 P)
  let e3 : WRCfg := { e2 with pc := drvStart P + 25, mem := Function.update e2.mem (e2.reg (rDst P)) (e2.reg (rX P)) }
  have h3 : wrStep (batchProg P) w (fun _ => 0) e2 = e3 :=
    step_store (s := e2) (pc := drvStart P + 24) rfl (drv_get24 P)
  let e4 : WRCfg := { e3 with pc := drvStart P + 26, reg := Function.update e3.reg (rSrc P) ((e3.reg (rSrc P) + e3.reg (rZ P)) % 2 ^ w) }
  have h4 : wrStep (batchProg P) w (fun _ => 0) e3 = e4 :=
    step_add (s := e3) (pc := drvStart P + 25) rfl (drv_get25 P)
  let e5 : WRCfg := { e4 with pc := drvStart P + 27, reg := Function.update e4.reg (rDst P) ((e4.reg (rDst P) + e4.reg (rZ P)) % 2 ^ w) }
  have h5 : wrStep (batchProg P) w (fun _ => 0) e4 = e5 :=
    step_add (s := e4) (pc := drvStart P + 26) rfl (drv_get26 P)
  let e6 : WRCfg := { e5 with pc := drvStart P + 28, reg := Function.update e5.reg (rM P) ((e5.reg (rM P) - e5.reg (rZ P)) % 2 ^ w) }
  have h6 : wrStep (batchProg P) w (fun _ => 0) e5 = e6 :=
    step_sub (s := e5) (pc := drvStart P + 27) rfl (drv_get27 P)
  let e7 : WRCfg := { e6 with pc := drvStart P + 22 }
  have h7 : wrStep (batchProg P) w (fun _ => 0) e6 = e7 :=
    step_jmp (s := e6) (pc := drvStart P + 28) rfl (drv_get28 P)
  have hrun : (wrStep (batchProg P) w (fun _ => 0))^[7] c = e7 := by
    rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2,
      Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4,
      Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6,
      Function.iterate_succ_apply, h7]
    rfl
  have hshape_mem : e7.mem = Function.update c.mem (c.reg (rDst P)) (c.mem (c.reg (rSrc P)) % 2 ^ w) := by
    simp only [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, rX, rSrc, rDst, rM, rZ, Nat.zero_mod, h1mod]
  have hshape_src : e7.reg (rSrc P) = (c.reg (rSrc P) + c.reg (rZ P)) % 2 ^ w := by
    simp only [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, rX, rSrc, rDst, rM, rZ, Nat.zero_mod, h1mod]
  have hshape_dst : e7.reg (rDst P) = (c.reg (rDst P) + c.reg (rZ P)) % 2 ^ w := by
    simp only [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, rX, rSrc, rDst, rM, rZ, Nat.zero_mod, h1mod]
  have hshape_M : e7.reg (rM P) = (c.reg (rM P) - c.reg (rZ P)) % 2 ^ w := by
    simp only [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, rX, rSrc, rDst, rM, rZ, Nat.zero_mod, h1mod]
  have hshape_Z : e7.reg (rZ P) = c.reg (rZ P) := by
    simp only [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, rX, rSrc, rDst, rM, rZ, Nat.zero_mod, h1mod]
  have hidx : ans.length - (k + 1) < ans.length := by omega
  have hval : c.mem (c.reg (rSrc P)) % 2 ^ w = ans.getD (ans.length - (k + 1)) 0 := by
    rw [hSrc, hsrc _ (le_refl _) hidx]
    exact Nat.mod_eq_of_lt (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      exact hans _ (List.getElem_mem hidx))
  have hstore : e7.mem = Function.update c.mem (ans.length - (k + 1)) (ans.getD (ans.length - (k + 1)) 0) := by
    rw [hshape_mem, hDst, hval]
  have hsrc' : e7.reg (rSrc P) = (c.reg (rSrc P) + 1) % 2 ^ w := by
    rw [hshape_src, hZ]
  have hdst' : e7.reg (rDst P) = (c.reg (rDst P) + 1) % 2 ^ w := by
    rw [hshape_dst, hZ]
  have hM' : e7.reg (rM P) = (c.reg (rM P) - 1) % 2 ^ w := by
    rw [hshape_M, hZ]
  have hZ' : e7.reg (rZ P) = 1 := by rw [hshape_Z, hZ]
  have hshape_M0 : e7.reg (rM0 P) = c.reg (rM0 P) := by
    simp only [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, rX, rSrc, rDst, rM, rM0, Nat.zero_mod, h1mod]
  have hshape_O : e7.reg (rO P) = c.reg (rO P) := by
    simp only [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, rX, rSrc, rDst, rM, rO, Nat.zero_mod, h1mod]
  refine ⟨e7, hrun, rfl, ?_, hZ', ?_, ?_, ?_, ?_, hshape_M0, hshape_O⟩
  · rw [hM', hM, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [hsrc', hSrc, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hdst', hDst, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro i hi
    rw [hstore]
    by_cases hik : i = ans.length - (k + 1)
    · rw [hik, Function.update_self]
    · rw [Function.update_of_ne hik]
      exact hcopy i (by omega)
  · intro i hi hi2
    rw [hstore]
    rw [Function.update_of_ne (by omega : ¬ S + i = ans.length - (k + 1))]
    exact hsrc i (by omega) hi2

lemma copy_block (P : List WRInstr) (w : ℕ) (S : ℕ) (ans : List ℕ) (hans : ∀ x ∈ ans, x < 2 ^ w) :
    ∀ (k : ℕ) (c : WRCfg),
      c.pc = drvStart P + 22 → c.reg (rM P) = k → c.reg (rZ P) = 1 →
      c.reg (rSrc P) = S + (ans.length - k) → c.reg (rDst P) = ans.length - k →
      (∀ i < ans.length - k, c.mem i = ans.getD i 0) →
      (∀ i, ans.length - k ≤ i → i < ans.length → c.mem (S + i) = ans.getD i 0) →
      ans.length ≤ S → S + ans.length < 2 ^ w → k ≤ ans.length → k < 2 ^ w →
      ∃ c', (wrStep (batchProg P) w (fun _ => 0))^[7 * k + 1] c = c' ∧
        c'.pc = drvStart P + 30 ∧ (∀ i < ans.length, c'.mem i = ans.getD i 0) ∧
        c'.reg (rM0 P) = c.reg (rM0 P) ∧ c'.reg (rO P) = c.reg (rO P) := by
  intro k
  induction k with
  | zero =>
    intro c hpc hM hZ hSrc hDst hcopy hsrc hS hSw hk hkw
    have hM0 : c.reg (rM P) = 0 := hM
    let e1 : WRCfg := { c with pc := drvStart P + 30 }
    have h1 : wrStep (batchProg P) w (fun _ => 0) c = e1 := by
      rw [step_jz (s := c) (pc := drvStart P + 22) hpc (drv_get22 P), if_pos hM0]
    have hrun : (wrStep (batchProg P) w (fun _ => 0))^[7 * 0 + 1] c = e1 := by
      rw [show 7 * 0 + 1 = 0 + 1 from rfl, Function.iterate_succ_apply, h1]
      rfl
    refine ⟨e1, hrun, rfl, ?_, rfl, rfl⟩
    intro i hi
    have h := hcopy i (by simpa using hi)
    simpa [e1] using h
  | succ k ih =>
    intro c hpc hM hZ hSrc hDst hcopy hsrc hS hSw hk hkw
    obtain ⟨c1, h1, hpc1, hM1, hZ1, hSrc1, hDst1, hcopy1, hsrc1, hM01, hO1⟩ :=
      copy_step P w S ans k c hpc hM hZ hSrc hDst hcopy hsrc hS hSw (by omega) (by omega) hans
    obtain ⟨c2, h2, hpc2, hfin, hM02, hO2⟩ :=
      ih c1 hpc1 hM1 hZ1 hSrc1 hDst1 hcopy1 hsrc1 hS hSw (by omega) (by omega)
    refine ⟨c2, ?_, hpc2, hfin, hM02.trans hM01, hO2.trans hO1⟩
    rw [show 7 * (k + 1) + 1 = (7 * k + 1) + 7 by ring, Function.iterate_add_apply, h1, h2]

/-! ### The finish block (driver instructions 5 and 19 to 31) -/

lemma drv_finish (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (s : WRCfg) (ans : List ℕ) (c : WRCfg)
    (hinv : DrvInv P x B x.pairs.length s ans c)
    (hans : ∀ y ∈ ans, y < 2 ^ w)
    (hBm : B + 2 * x.pairs.length + 1 + x.pairs.length < 2 ^ w)
    (hmm : x.pairs.length < 2 ^ w) :
    ∃ c', (wrStep (batchProg P) w (fun _ => 0))^[7 * x.pairs.length + 7] c = c' ∧
      WRHalted (batchProg P) c' ∧ wrOutput c' = ans := by
  have hm : x.pairs.length - x.pairs.length = 0 := Nat.sub_self _
  have hM0 : c.reg (rCnt P) = 0 := by rw [hinv.rCnt]; exact hm
  have h1mod : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  let f1 : WRCfg := { c with pc := drvStart P + 19 }
  have h1 : wrStep (batchProg P) w (fun _ => 0) c = f1 := by
    rw [step_jz (s := c) (pc := drvStart P + 5) hinv.pc (drv_get5 P), if_pos hM0]
  let f2 : WRCfg := { f1 with pc := drvStart P + 20, reg := Function.update f1.reg (rSrc P) ((f1.reg (rAptr P) - f1.reg (rM0 P)) % 2 ^ w) }
  have h2 : wrStep (batchProg P) w (fun _ => 0) f1 = f2 :=
    step_sub (s := f1) (pc := drvStart P + 19) rfl (drv_get19 P)
  let f3 : WRCfg := { f2 with pc := drvStart P + 21, reg := Function.update f2.reg (rDst P) (0 % 2 ^ w) }
  have h3 : wrStep (batchProg P) w (fun _ => 0) f2 = f3 :=
    step_const (s := f2) (pc := drvStart P + 20) rfl (drv_get20 P)
  let f4 : WRCfg := { f3 with pc := drvStart P + 22, reg := Function.update f3.reg (rM P) ((f3.reg (rM0 P) + f3.reg (rO P)) % 2 ^ w) }
  have h4 : wrStep (batchProg P) w (fun _ => 0) f3 = f4 :=
    step_add (s := f3) (pc := drvStart P + 21) rfl (drv_get21 P)
  have hsrcval : f4.reg (rSrc P) = B + 2 * x.pairs.length + 1 := by
    have e : f4.reg (rSrc P) = (c.reg (rAptr P) - c.reg (rM0 P)) % 2 ^ w := by
      simp only [f4, f3, f2, f1]
      simp [Function.update_apply, rSrc, rDst, rM, rAptr, rM0, Nat.zero_mod, h1mod]
    rw [e, hinv.rAptr, hinv.rM0]
    rw [show B + 2 * x.pairs.length + 1 + x.pairs.length - x.pairs.length
        = B + 2 * x.pairs.length + 1 from by omega]
    exact Nat.mod_eq_of_lt (by omega)
  have hdstval : f4.reg (rDst P) = 0 := by
    have e : f4.reg (rDst P) = 0 % 2 ^ w := by
      simp only [f4, f3, f2, f1]
      simp [Function.update_apply, rSrc, rDst, rM, rAptr, rM0, Nat.zero_mod, h1mod]
    rw [e]; exact Nat.zero_mod _
  have hMval : f4.reg (rM P) = x.pairs.length := by
    have e : f4.reg (rM P) = (c.reg (rM0 P) + c.reg (rO P)) % 2 ^ w := by
      simp only [f4, f3, f2, f1]
      simp [Function.update_apply, rSrc, rDst, rM, rAptr, rM0, rO, Nat.zero_mod, h1mod]
    rw [e, hinv.rM0, hinv.rO, Nat.add_zero]
    exact Nat.mod_eq_of_lt hmm
  have hM0val : f4.reg (rM0 P) = c.reg (rM0 P) := by
    simp only [f4, f3, f2, f1]
    simp [Function.update_apply, rSrc, rDst, rM, rAptr, rM0, rO, Nat.zero_mod, h1mod]
  have hOval : f4.reg (rO P) = c.reg (rO P) := by
    simp only [f4, f3, f2, f1]
    simp [Function.update_apply, rSrc, rDst, rM, rAptr, rM0, rO, Nat.zero_mod, h1mod]
  have hZval : f4.reg (rZ P) = 1 := by
    have e : f4.reg (rZ P) = c.reg (rZ P) := by
      simp only [f4, f3, f2, f1]
      simp [Function.update_apply, rSrc, rDst, rM, rAptr, rM0, rZ, Nat.zero_mod, h1mod]
    rw [e, hinv.rZ]
  have hanslen : ans.length = x.pairs.length := hinv.anslen
  have hcopy : ∀ i < ans.length - x.pairs.length, f4.mem i = ans.getD i 0 := by
    intro i hi
    omega
  have hsrc : ∀ i, ans.length - x.pairs.length ≤ i → i < ans.length → f4.mem (B + 2 * x.pairs.length + 1 + i) = ans.getD i 0 := by
    intro i _ hi
    have e : f4.mem = c.mem := by
      simp only [f4, f3, f2, f1]
    rw [e]
    exact hinv.memAns i (by omega)
  obtain ⟨c5, h5, hpc5, hfin, hM0c, hOc⟩ :=
    copy_block P w (B + 2 * x.pairs.length + 1) ans hans x.pairs.length f4
      (by rw [show f4.pc = drvStart P + 22 from rfl]) hMval hZval
      (by rw [hsrcval, hanslen, Nat.sub_self]) (by rw [hdstval, hanslen, Nat.sub_self])
      hcopy hsrc (by omega) (by omega)
      (by omega) hmm
  have h6mod : (x.pairs.length + 0) % 2 ^ w = x.pairs.length := by
    rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hmm
  let g1 : WRCfg := { c5 with pc := drvStart P + 31, reg := Function.update c5.reg 0 ((c5.reg (rM0 P) + c5.reg (rO P)) % 2 ^ w) }
  have h6 : wrStep (batchProg P) w (fun _ => 0) c5 = g1 :=
    step_add (s := c5) (pc := drvStart P + 30) hpc5 (drv_get30 P)
  let g2 : WRCfg := { g1 with pc := (batchProg P).length }
  have h7 : wrStep (batchProg P) w (fun _ => 0) g1 = g2 :=
    step_halt (s := g1) (pc := drvStart P + 31) rfl (drv_get31 P)
  have hrun4 : (wrStep (batchProg P) w (fun _ => 0))^[4] c = f4 := by
    rw [show (4:ℕ) = 3 + 1 by norm_num, Function.iterate_succ_apply, h1]
    rw [show (3:ℕ) = 2 + 1 by norm_num, Function.iterate_succ_apply, h2]
    rw [show (2:ℕ) = 1 + 1 by norm_num, Function.iterate_succ_apply, h3]
    rw [show (1:ℕ) = 0 + 1 by norm_num, Function.iterate_succ_apply, h4]
    rfl
  have hrun2 : (wrStep (batchProg P) w (fun _ => 0))^[2] c5 = g2 := by
    rw [show (2:ℕ) = 1 + 1 by norm_num, Function.iterate_succ_apply, h6]
    rw [show (1:ℕ) = 0 + 1 by norm_num, Function.iterate_succ_apply, h7]
    rfl
  have hrun : (wrStep (batchProg P) w (fun _ => 0))^[7 * x.pairs.length + 7] c = g2 := by
    rw [show 7 * x.pairs.length + 7 = 2 + (7 * x.pairs.length + 5) by ring,
      Function.iterate_add_apply]
    rw [show 7 * x.pairs.length + 5 = (7 * x.pairs.length + 1) + 4 by ring,
      Function.iterate_add_apply, hrun4, h5, hrun2]
  have hreg0 : g2.reg 0 = ans.length := by
    have e : g2.reg 0 = (c5.reg (rM0 P) + c5.reg (rO P)) % 2 ^ w := by
      simp only [g2, g1]
      simp [Function.update_apply]
    rw [e, hM0c, hOc, hM0val, hOval, hinv.rM0, hinv.rO, Nat.add_zero,
      Nat.mod_eq_of_lt hmm, hanslen]
  have hmemfin : ∀ i < ans.length, g2.mem i = ans.getD i 0 := by
    intro i hi
    have e : g2.mem = c5.mem := by
      simp only [g2, g1]
    rw [e]
    exact hfin i hi
  exact ⟨g2, hrun, show (batchProg P).length ≤ g2.pc from le_refl _, wrOutput_eq hreg0 hmemfin⟩

lemma update_lt {f : ℕ → ℕ} {w d v : ℕ} (hf : ∀ r, f r < 2 ^ w) (hv : v < 2 ^ w) :
    ∀ r, Function.update f d v r < 2 ^ w := by
  intro r; rw [Function.update_apply]; split_ifs
  · exact hv
  · exact hf r

lemma wrStep_lt {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg}
    (hreg : ∀ r, s.reg r < 2 ^ w) (hmem : ∀ a, s.mem a < 2 ^ w) :
    (∀ r, (wrStep prog w tape s).reg r < 2 ^ w) ∧
    (∀ a, (wrStep prog w tape s).mem a < 2 ^ w) := by
  have h2 : 0 < 2 ^ w := Nat.two_pow_pos w
  unfold wrStep
  split
  · exact ⟨hreg, hmem⟩
  · next ins _ =>
    cases ins with
    | «const» d c => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | load d a => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | store a r =>
      refine ⟨hreg, ?_⟩
      intro i
      show Function.update s.mem (s.reg a) (s.reg r) i < 2 ^ w
      rw [Function.update_apply]; split_ifs
      · exact hreg r
      · exact hmem i
    | add d a b => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | sub d a b => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | mul d a b => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | div d a b => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | band d a b => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | bor d a b => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | bxor d a b => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | shl d a b => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | shr d a b => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | jmp t => exact ⟨hreg, hmem⟩
    | jz a t => exact ⟨hreg, hmem⟩
    | jlt a b t => exact ⟨hreg, hmem⟩
    | rand d => exact ⟨update_lt hreg (Nat.mod_lt _ h2), hmem⟩
    | halt => exact ⟨hreg, hmem⟩

lemma run_lt {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg}
    (hreg : ∀ r, s.reg r < 2 ^ w) (hmem : ∀ a, s.mem a < 2 ^ w) :
    ∀ t, (∀ r, ((wrStep prog w tape)^[t] s).reg r < 2 ^ w) ∧
         (∀ a, ((wrStep prog w tape)^[t] s).mem a < 2 ^ w) := by
  intro t
  induction t with
  | zero => exact ⟨hreg, hmem⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact wrStep_lt ih.1 ih.2


lemma wrInit_lt (w : ℕ) (input : List ℕ) (hwords : ∀ x ∈ input, x < 2 ^ w)
    (hlen : input.length < 2 ^ w) (hw : w < 2 ^ w) :
    (∀ r, (wrInit w input).reg r < 2 ^ w) ∧ (∀ a, (wrInit w input).mem a < 2 ^ w) := by
  refine ⟨?_, ?_⟩
  · intro r
    simp only [wrInit]
    split_ifs with h1 h2
    · exact hlen
    · exact hw
    · exact Nat.two_pow_pos w
  · intro a
    simp only [wrInit]
    rw [List.getD_eq_getElem?_getD]
    by_cases h : a < input.length
    · rw [List.getElem?_eq_getElem h]; exact hwords _ (List.getElem_mem h)
    · rw [List.getElem?_eq_none (by omega)]; exact Nat.two_pow_pos w

lemma wrFeed_lt {w : ℕ} {s : WRCfg} (hreg : ∀ r, s.reg r < 2 ^ w)
    (hmem : ∀ a, s.mem a < 2 ^ w) {l : List ℕ} (hl : ∀ x ∈ l, x < 2 ^ w)
    (hlen : l.length < 2 ^ w) :
    (∀ r, (wrFeed s l).reg r < 2 ^ w) ∧ (∀ a, (wrFeed s l).mem a < 2 ^ w) := by
  refine ⟨?_, ?_⟩
  · have := update_lt (d := 0) hreg hlen
    simpa [wrFeed] using this
  · intro a
    simp only [wrFeed]
    split_ifs with h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      exact hl _ (List.getElem_mem h)
    · exact hmem a


/-! ### The main driver loop -/

lemma shift_self (P : List WRInstr) (B : ℕ) (c s : WRCfg)
    (hpc : c.pc = pre + 4 * min s.pc P.length)
    (hreg : ∀ r ≤ maxReg P, c.reg r = s.reg r)
    (hmem : ∀ a < B, c.mem a = s.mem a) (hrc : c.rc = s.rc) :
    c = shift P B c.mem c.reg s := by
  rw [WRCfg.mk.injEq]
  refine ⟨hpc, ?_, ?_, hrc⟩
  · funext r
    simp only [shift]
    by_cases h : r ≤ maxReg P
    · rw [if_pos h]; exact hreg r h
    · rw [if_neg h]
  · funext a
    simp only [shift]
    by_cases h : a < B
    · rw [if_pos h]; exact hmem a h
    · rw [if_neg h]

lemma iterate_halted_eq {α : Type*} {f : α → α} {x y : α} {u t : ℕ}
    (hxy : f^[u] x = y) (hy : f y = y) (hut : u ≤ t) : f^[t] x = y := by
  have ht : f^[t] x = f^[t - u] (f^[u] x) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  rw [ht, hxy]
  induction (t - u) with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hy]

lemma drv_loop (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (hms : ∀ (s : WRCfg) (t a : ℕ), B ≤ a → ((wrStep P w (fun _ => 0))^[t] s).mem a = s.mem a)
    (hpairw : ∀ p ∈ x.pairs, p.1 < 2 ^ w ∧ p.2 < 2 ^ w)
    (hbig : B + 3 * x.pairs.length + 3 < 2 ^ w)
    (hw2 : 2 < 2 ^ w) (hB2 : 2 < B) :
    ∀ (ps : List (List ℕ)) (ts : List ℕ) (outs : List (List ℕ)) (j : ℕ) (s : WRCfg)
      (ans : List ℕ) (c : WRCfg),
      DrvInv P x B j s ans c → j ≤ x.pairs.length →
      ps = (x.pairs.drop j).map (fun p => [p.1, p.2]) →
      (∀ o ∈ outs, ∃ a, o = [a]) →
      wrPhases P w (fun _ => 0) s ps ts outs →
      (∀ b, B ≤ b → s.mem b = 0) →
      (∀ y ∈ ans, y < 2 ^ w) →
      (∀ r, s.reg r < 2 ^ w) → (∀ a, s.mem a < 2 ^ w) →
      ∃ (c' : WRCfg) (s' : WRCfg) (k : ℕ), k ≤ 18 * ps.length + 4 * ts.sum ∧
        (wrStep (batchProg P) w (fun _ => 0))^[k] c = c' ∧
        DrvInv P x B x.pairs.length s' (ans ++ outs.map (fun o => o.getD 0 0)) c' ∧
        (∀ b, B ≤ b → s'.mem b = 0) ∧
        (∀ y ∈ ans ++ outs.map (fun o => o.getD 0 0), y < 2 ^ w) ∧
        (∀ r, s'.reg r < 2 ^ w) ∧ (∀ a, s'.mem a < 2 ^ w) := by
  intro ps
  induction ps with
  | nil =>
    intro ts outs j s ans c hinv hj hps hsingle hph hzero hans hsreg hsmem
    cases ts with
    | nil =>
      cases outs with
      | nil =>
        have hlen : (x.pairs.drop j).length = 0 := by
          have h := congrArg List.length hps
          simp only [List.length_nil, List.length_map] at h
          omega
        rw [List.length_drop] at hlen
        have hj' : j = x.pairs.length := by omega
        subst hj'
        refine ⟨c, s, 0, by simp, rfl, by simpa using hinv, hzero, ?_, hsreg, hsmem⟩
        simpa using hans
      | cons o os => exact absurd hph (by simp [wrPhases])
    | cons t ts => exact absurd hph (by simp [wrPhases])
  | cons p ps' ih =>
    intro ts outs j s ans c hinv hj hps hsingle hph hzero hans hsreg hsmem
    cases ts with
    | nil => exact absurd hph (by simp [wrPhases])
    | cons t ts' =>
      cases outs with
      | nil => exact absurd hph (by simp [wrPhases])
      | cons o os =>
        simp only [wrPhases] at hph
        obtain ⟨hHalt, hout, hph'⟩ := hph
        obtain ⟨a, rfl⟩ := hsingle o (by simp)
        have hjlt : j < x.pairs.length := by
          rcases Nat.lt_or_ge j x.pairs.length with h | h
          · exact h
          · have h0 : x.pairs.drop j = [] := List.drop_eq_nil_of_le h
            rw [h0] at hps; simp at hps
        have hdrop : x.pairs.drop j = x.pairs[j] :: x.pairs.drop (j + 1) :=
          List.drop_eq_getElem_cons hjlt
        rw [hdrop] at hps
        simp only [List.map_cons, List.cons.injEq] at hps
        obtain ⟨hp_eq, hps'⟩ := hps
        obtain ⟨hp1, hp2⟩ := hpairw _ (List.getElem_mem hjlt)
        rw [hp_eq] at hHalt hout hph'
        obtain ⟨c1, hrun1, hpc1, hreg1, hmem1, hrB1, hrAptr1, hrCnt1, hrPtr1, hrO1, hrZ1,
          hrM01, hframe1, hm0_1, hm1_1, hrc1⟩ :=
          feed_block P w x B c s ans j x.pairs[j] hinv hjlt rfl hp1 hp2 hw2 (by omega)
        -- the pristine state after feeding
        have hs'pc : (wrFeed s [x.pairs[j].1, x.pairs[j].2]).pc = 0 := rfl
        have hs'zero : ∀ b, B ≤ b → (wrFeed s [x.pairs[j].1, x.pairs[j].2]).mem b = 0 := by
          intro b hb
          rw [wrFeed_mem_of_ge_two s _ _ (by omega)]
          exact hzero b hb
        have hs'reg : ∀ r, (wrFeed s [x.pairs[j].1, x.pairs[j].2]).reg r < 2 ^ w :=
          (wrFeed_lt hsreg hsmem (l := [x.pairs[j].1, x.pairs[j].2])
            (by intro y hy; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
              or_false] at hy; rcases hy with rfl | rfl <;> assumption)
            (by simp; omega)).1
        have hs'mem : ∀ a, (wrFeed s [x.pairs[j].1, x.pairs[j].2]).mem a < 2 ^ w :=
          (wrFeed_lt hsreg hsmem (l := [x.pairs[j].1, x.pairs[j].2])
            (by intro y hy; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
              or_false] at hy; rcases hy with rfl | rfl <;> assumption)
            (by simp; omega)).2
        have hshift : c1 = shift P B c1.mem c1.reg (wrFeed s [x.pairs[j].1, x.pairs[j].2]) := by
          refine shift_self P B c1 _ ?_ hreg1 hmem1 ?_
          · rw [hpc1, hs'pc]; simp [pre]
          · rw [hrc1, hinv.rc]; rfl
        obtain ⟨u, hu, k2, hk2, hrun2, hHalt', hzero'⟩ :=
          sim_until_halt P B c1.mem c1.reg w hms hrB1
            (wrFeed s [x.pairs[j].1, x.pairs[j].2]) (by rw [hs'pc]; omega) hs'zero t hHalt
        rw [← hshift] at hrun2
        -- the phase-end state
        set sf := (wrStep P w (fun _ => 0))^[u] (wrFeed s [x.pairs[j].1, x.pairs[j].2]) with hsf
        have hsfreg : ∀ r, sf.reg r < 2 ^ w := (run_lt hs'reg hs'mem u).1
        have hsfmem : ∀ a, sf.mem a < 2 ^ w := (run_lt hs'reg hs'mem u).2
        have hsfpc : P.length ≤ sf.pc := hHalt'
        have hft : (wrStep P w (fun _ => 0))^[t] (wrFeed s [x.pairs[j].1, x.pairs[j].2]) = sf :=
          iterate_halted_eq (f := wrStep P w (fun _ => 0)) hsf.symm (wrStep_halted P w (fun _ => 0) sf hHalt') hu
        rw [hft] at hout hph'
        obtain ⟨hout1, hout2⟩ := wrOutput_singleton hout
        have hsf0 : sf.mem 0 = a := hout2
        -- apply the save block
        have hc2pc : (shift P B c1.mem c1.reg sf).pc = drvStart P := by
          rw [shift_pc]
          have hmin : min sf.pc P.length = P.length := Nat.min_eq_right hsfpc
          rw [hmin]
          simp [drvStart, pre]
        have hregle2 : ∀ r ≤ maxReg P, (shift P B c1.mem c1.reg sf).reg r = sf.reg r := by
          intro r hr; rw [shift_reg, if_pos hr]
        have hmemL2 : ∀ b < B, (shift P B c1.mem c1.reg sf).mem b = sf.mem b := by
          intro b hb; rw [shift_mem, if_pos hb]
        have hregB2 : ∀ r, maxReg P < r → (shift P B c1.mem c1.reg sf).reg r = c1.reg r := by
          intro r hr; rw [shift_reg, if_neg (by omega)]
        have hmemB2 : ∀ b, B ≤ b → (shift P B c1.mem c1.reg sf).mem b = c1.mem b := by
          intro b hb; rw [shift_mem, if_neg (by omega)]
        have hbig2 : B + 2 * x.pairs.length + 1 + j + 1 < 2 ^ w := by omega
        have hfeedbig : B + 2 * x.pairs.length + 3 < 2 ^ w := by omega
        obtain ⟨c3, hrun3, hinv3⟩ :=
          save_block P w x B (shift P B c1.mem c1.reg sf) sf ans j a hc2pc hjlt
            (by rw [hregB2 _ (maxReg_lt_rB P), hrB1])
            (by rw [hregB2 _ (maxReg_lt_rO P), hrO1])
            (by rw [hregB2 _ (maxReg_lt_rZ P), hrZ1])
            (by rw [hregB2 _ (maxReg_lt_rM0 P), hrM01])
            (by rw [hregB2 _ (maxReg_lt_rAptr P), hrAptr1])
            (by rw [hregB2 _ (maxReg_lt_rCnt P), hrCnt1])
            (by rw [hregB2 _ (maxReg_lt_rPtr P), hrPtr1])
            hregle2 hmemL2
            (by
              intro i hi
              rw [hmemB2 _ (by omega)]
              rw [hframe1 _ (by omega) (by omega)]
              have hp' := hinv.memPairs (i + 2) (by omega)
              rw [show 2 * j + (i + 2) = 2 * (j + 1) + i from by ring,
                show B + 2 * j + (i + 2) = B + 2 * (j + 1) + i from by ring] at hp'
              exact hp')
            (by
              intro i hi
              rw [hmemB2 _ (by omega)]
              rw [hframe1 _ (by omega) (by omega)]
              exact hinv.memAns i hi)
            hinv.anslen
            (by rw [hmemL2 _ (by omega), hsf0])
            (by rw [← hsf0]; exact hsfmem 0)
            rfl
            hbig2
        -- the induction hypothesis
        obtain ⟨c4, s4, k4, hk4, hrun4, hinv4, hzero4, hans4, hsreg4, hsmem4⟩ :=
          ih ts' os (j + 1) sf (ans ++ [a]) c3 hinv3 (by omega) hps'
            (by intro q hq; exact hsingle q (by simp [hq])) hph' hzero'
            (by
              intro y hy
              rw [List.mem_append] at hy
              rcases hy with hy | hy
              · exact hans y hy
              · simp only [List.mem_singleton] at hy
                rw [hy, ← hsf0]; exact hsfmem 0)
            hsfreg hsfmem
        have hinv4' : DrvInv P x B x.pairs.length s4 (ans ++ List.map (fun o => o.getD 0 0) ([a] :: os)) c4 := by
          simpa [List.map_cons, List.append_assoc] using hinv4
        refine ⟨c4, s4, 13 + k2 + 5 + k4, ?_, ?_, hinv4', hzero4, ?_, hsreg4, hsmem4⟩
        · have h1 : 13 + k2 + 5 + k4 ≤ 13 + 4 * t + 5 + (18 * ps'.length + 4 * ts'.sum) := by omega
          have h2 : 13 + 4 * t + 5 + (18 * ps'.length + 4 * ts'.sum)
              = 18 * (ps'.length + 1) + 4 * (t + ts'.sum) := by ring
          have h3 : (t :: ts').sum = t + ts'.sum := rfl
          have h4 : (p :: ps').length = ps'.length + 1 := rfl
          omega
        · rw [show 13 + k2 + 5 + k4 = k4 + (5 + (k2 + 13)) by ring,
            Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
            hrun1, hrun2, hrun3, hrun4]
        · simpa [List.map_cons] using hans4

/-! ### The setupProg leaves registers `≤ maxReg` unchanged -/

def instrDst : WRInstr → List ℕ
  | .const d _ => [d]
  | .load d _ => [d]
  | .store _ _ => []
  | .add d _ _ => [d]
  | .sub d _ _ => [d]
  | .mul d _ _ => [d]
  | .div d _ _ => [d]
  | .band d _ _ => [d]
  | .bor d _ _ => [d]
  | .bxor d _ _ => [d]
  | .shl d _ _ => [d]
  | .shr d _ _ => [d]
  | .jmp _ => []
  | .jz _ _ => []
  | .jlt _ _ _ => []
  | .rand d => [d]
  | .halt => []

lemma setupProg_dst (P : List WRInstr) {r : ℕ} (hr : r ≤ maxReg P) :
    ∀ ins ∈ setupProg P, r ∉ instrDst ins := by
  intro ins hins
  simp only [setupProg, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    List.mem_replicate, or_false, false_or, List.mem_map] at hins
  rcases hins with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩)
  all_goals simp only [instrDst, List.not_mem_nil, List.mem_cons, List.mem_singleton, not_or,
    not_false_eq_true, true_and, and_true, rB, rT, rO, rZ, rM0, rCnt, rAptr, rSrc, rPtr, rX]
  all_goals omega

lemma setupProg_step_lt13 (P : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (c : WRCfg) (r : ℕ)
    (hr : r ≤ maxReg P) (hpc : c.pc < 13) :
    (wrStep (batchProg P) w tape c).pc = c.pc + 1 ∧
    (wrStep (batchProg P) w tape c).reg r = c.reg r ∧
    (wrStep (batchProg P) w tape c).rc = c.rc := by
  obtain ⟨pc, reg, mem, rc⟩ := c
  simp only [] at hpc ⊢
  interval_cases pc <;>
    simp [wrStep, batchProg_setupProg, setupProg, Function.update_apply,
      rO, rZ, rT, rB, rM0, rCnt, rAptr, rSrc, rPtr, rX, rDst, rY,
      show r ≠ maxReg P + 1 by omega, show r ≠ maxReg P + 2 by omega,
      show r ≠ maxReg P + 3 by omega, show r ≠ maxReg P + 4 by omega,
      show r ≠ maxReg P + 5 by omega, show r ≠ maxReg P + 6 by omega,
      show r ≠ maxReg P + 7 by omega, show r ≠ maxReg P + 8 by omega,
      show r ≠ maxReg P + 9 by omega, show r ≠ maxReg P + 10 by omega,
      show r ≠ maxReg P + 11 by omega, show r ≠ maxReg P + 12 by omega,
      show r ≠ maxReg P + 13 by omega]

lemma setupProg_loop_step (P : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (c : WRCfg) (r : ℕ)
    (hr : r ≤ maxReg P) (hpc : c.pc = 13) (hT : c.reg (rT P) ≠ 0) :
    ((wrStep (batchProg P) w tape)^[7] c).pc = 13 ∧
    ((wrStep (batchProg P) w tape)^[7] c).reg r = c.reg r ∧
    ((wrStep (batchProg P) w tape)^[7] c).rc = c.rc := by
  obtain ⟨pc, reg, mem, rc⟩ := c
  simp only [] at hpc hT ⊢
  subst hpc
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [wrStep, batchProg_setupProg, setupProg, Function.update_apply, hT,
      show r ≠ rB P by simp [rB]; omega,
      show r ≠ rT P by simp [rT]; omega,
      show r ≠ rZ P by simp [rZ]; omega,
      show r ≠ rO P by simp [rO]; omega,
      show r ≠ rM0 P by simp [rM0]; omega,
      show r ≠ rM P by simp [rM]; omega,
      show r ≠ rAptr P by simp [rAptr]; omega,
      show r ≠ rSrc P by simp [rSrc]; omega,
      show r ≠ rDst P by simp [rDst]; omega,
      show r ≠ rPtr P by simp [rPtr]; omega,
      show r ≠ rCnt P by simp [rCnt]; omega,
      show r ≠ rX P by simp [rX]; omega,
      show r ≠ rY P by simp [rY]; omega]

lemma setupProg_finish_step (P : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (c : WRCfg) (r : ℕ)
    (hr : r ≤ maxReg P) (hpc : c.pc = 13) (hT : c.reg (rT P) = 0) :
    ((wrStep (batchProg P) w tape)^[3] c).pc = 32 ∧
    ((wrStep (batchProg P) w tape)^[3] c).reg r = c.reg r ∧
    ((wrStep (batchProg P) w tape)^[3] c).rc = c.rc := by
  obtain ⟨pc, reg, mem, rc⟩ := c
  simp only [] at hpc hT ⊢
  subst hpc
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [wrStep, batchProg_setupProg, setupProg, Function.update_apply, hT,
      show r ≠ rB P by simp [rB]; omega,
      show r ≠ rT P by simp [rT]; omega,
      show r ≠ rZ P by simp [rZ]; omega,
      show r ≠ rO P by simp [rO]; omega,
      show r ≠ rM0 P by simp [rM0]; omega,
      show r ≠ rM P by simp [rM]; omega,
      show r ≠ rAptr P by simp [rAptr]; omega,
      show r ≠ rSrc P by simp [rSrc]; omega,
      show r ≠ rDst P by simp [rDst]; omega,
      show r ≠ rPtr P by simp [rPtr]; omega,
      show r ≠ rCnt P by simp [rCnt]; omega,
      show r ≠ rX P by simp [rX]; omega,
      show r ≠ rY P by simp [rY]; omega]

lemma setupProg_straight_traj (P : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg) (r : ℕ)
    (hr : r ≤ maxReg P) (hs : s.pc = 0) :
    ∀ t ≤ 13, ((wrStep (batchProg P) w tape)^[t] s).pc = t ∧
      ((wrStep (batchProg P) w tape)^[t] s).reg r = s.reg r ∧
      ((wrStep (batchProg P) w tape)^[t] s).rc = s.rc := by
  intro t ht
  induction t with
  | zero => exact ⟨by simpa using hs, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hpc, hreg, hrc⟩ := ih (by omega)
    have hstep := setupProg_step_lt13 P w tape ((wrStep (batchProg P) w tape)^[t] s) r hr
      (by rw [hpc]; omega)
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep.1, hpc]
    · rw [hstep.2.1, hreg]
    · rw [hstep.2.2, hrc]

lemma preInv_traj (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (hB : B = 4 * x.enc.length + 100)
    (hbig : 4 * x.enc.length + 100 + 3 * x.pairs.length + 1 < 2 ^ w)
    (hwords : ∀ y ∈ wrPairs x.pairs, y < 2 ^ w)
    (r : ℕ) (hr : r ≤ maxReg P) :
    ∀ k ≤ 2 * x.pairs.length, ∀ c : WRCfg, preInv P x B k c →
      preInv P x B 0 ((wrStep (batchProg P) w (fun _ => 0))^[7 * k] c) ∧
      ((wrStep (batchProg P) w (fun _ => 0))^[7 * k] c).reg r = c.reg r ∧
      ((wrStep (batchProg P) w (fun _ => 0))^[7 * k] c).rc = c.rc := by
  intro k
  induction k with
  | zero =>
    intro _ c hinv
    exact ⟨by simpa using hinv, rfl, rfl⟩
  | succ k ih =>
    intro hk c hinv
    obtain ⟨c1, h1, hinv1⟩ := preInv_step P w x B k hB (by omega) hbig hwords c hinv
    have hpc0 : c.pc = 13 := hinv.1
    have hT0 : c.reg (rT P) = k + 1 := hinv.2.2.2.2.2.2.2.1
    have hstep := setupProg_loop_step P w (fun _ => 0) c r hr hpc0 (by rw [hT0]; omega)
    have hstep1 : c1.reg r = c.reg r := by rw [← h1]; exact hstep.2.1
    have hstep2 : c1.rc = c.rc := by rw [← h1]; exact hstep.2.2
    obtain ⟨hpre, hreg, hrc⟩ := ih (by omega) c1 hinv1
    refine ⟨?_, ?_, ?_⟩
    · rw [show 7 * (k + 1) = 7 * k + 7 by ring, Function.iterate_add_apply, h1]; exact hpre
    · rw [show 7 * (k + 1) = 7 * k + 7 by ring, Function.iterate_add_apply, h1, hreg]
      exact hstep1
    · rw [show 7 * (k + 1) = 7 * k + 7 by ring, Function.iterate_add_apply, h1, hrc]
      exact hstep2

lemma setupProg_end_traj (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (r : ℕ) (hr : r ≤ maxReg P)
    (hB : B = 4 * x.enc.length + 100)
    (hbig : 4 * x.enc.length + 100 + 3 * x.pairs.length + 1 < 2 ^ w)
    (hwords : ∀ y ∈ wrPairs x.pairs, y < 2 ^ w) :
    ((wrStep (batchProg P) w (fun _ => 0))^[14 * x.pairs.length + 16] (wrInit w x.enc)).reg r
        = (wrInit w x.enc).reg r ∧
    ((wrStep (batchProg P) w (fun _ => 0))^[14 * x.pairs.length + 16] (wrInit w x.enc)).rc
        = (wrInit w x.enc).rc := by
  have hS := setupProg_straight_traj P w (fun _ => 0) (wrInit w x.enc) r hr rfl 13 (le_refl 13)
  have hinv0 : preInv P x B (2 * x.pairs.length)
      ((wrStep (batchProg P) w (fun _ => 0))^[13] (wrInit w x.enc)) :=
    preInv_init P w x B hB hbig
  have hL := preInv_traj P w x B hB hbig hwords r hr (2 * x.pairs.length) (le_refl _)
    ((wrStep (batchProg P) w (fun _ => 0))^[13] (wrInit w x.enc)) hinv0
  obtain ⟨-, -, -, -, -, -, -, hT0, -, -, -, -⟩ := hL.1
  have hF := setupProg_finish_step P w (fun _ => 0)
    ((wrStep (batchProg P) w (fun _ => 0))^[7 * (2 * x.pairs.length)]
      ((wrStep (batchProg P) w (fun _ => 0))^[13] (wrInit w x.enc))) r hr hL.1.1 hT0
  rw [show 14 * x.pairs.length + 16 = 3 + (7 * (2 * x.pairs.length) + 13) by ring,
    Function.iterate_add_apply, Function.iterate_add_apply]
  exact ⟨hF.2.1.trans (hL.2.1.trans hS.2.1), hF.2.2.trans (hL.2.2.trans hS.2.2)⟩

/-! ### SetupProg helper facts -/

lemma wrFeed_wrInit_nil (w : ℕ) (l : List ℕ) : wrFeed (wrInit w []) l = wrInit w l := by
  rw [WRCfg.mk.injEq]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · funext i
    by_cases h : i = 0 <;> by_cases h1 : i = 1 <;>
      simp [wrFeed, wrInit, Function.update_apply, h, h1]
  · funext a
    by_cases h : a < l.length <;> simp [wrFeed, wrInit, h]

lemma pow_bound3 {L m w : ℕ} (hL : 3 ≤ L) (hm : 2 * m ≤ L)
    (hw : 5 * (Nat.log 2 (L + 1) + 1) ≤ w) :
    4 * L + 100 + 3 * m + 3 < 2 ^ w := by
  have hlog : 2 ≤ Nat.log 2 (L + 1) := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    norm_num
    omega
  have hLlt : L < 2 ^ (Nat.log 2 (L + 1) + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (L + 1)
    rw [show L + 1 < 2 ^ (Nat.log 2 (L + 1) + 1) ↔ L + 1 ≤ 2 ^ (Nat.log 2 (L + 1) + 1) by omega] at this
    omega
  have hk8 : Nat.log 2 (L + 1) + 8 ≤ w := by omega
  have h1 : 4 * L + 100 + 3 * m + 3 ≤ 128 * L := by omega
  have h2 : 128 * L < 2 ^ (Nat.log 2 (L + 1) + 8) := by
    calc 128 * L = 2 ^ 7 * L := by norm_num
      _ < 2 ^ 7 * 2 ^ (Nat.log 2 (L + 1) + 1) :=
          Nat.mul_lt_mul_of_pos_left hLlt (by norm_num)
      _ = 2 ^ (Nat.log 2 (L + 1) + 8) := by
          rw [← pow_add]; congr 1; omega
  have h3 : 2 ^ (Nat.log 2 (L + 1) + 8) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hk8
  omega


/-! ### Assembling the full batch run -/

lemma batch_run (P : List WRInstr) (w : ℕ) {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (B : ℕ)
    (hB : B = 4 * x.enc.length + 100)
    (hms : MemSafe P w B)
    (ts : List ℕ) (outs : List (List ℕ))
    (hph : wrPhases P w (fun _ => 0) (wrInit w []) ((ThinQuery ε K).phases x) ts outs)
    (hbig : B + 3 * x.pairs.length + 3 < 2 ^ w)
    (hwords : ∀ y ∈ wrPairs x.pairs, y < 2 ^ w)
    (henc : ∀ y ∈ x.enc, y < 2 ^ w) (hlen : x.enc.length < 2 ^ w)
    (hpairw : ∀ p ∈ x.pairs, p.1 < 2 ^ w ∧ p.2 < 2 ^ w)
    (hw2 : 2 < 2 ^ w) (hB2 : 2 < B)
    (hmm : x.pairs.length < 2 ^ w)
    (hBm : B + 2 * x.pairs.length + 1 + x.pairs.length < 2 ^ w)
    (hcorr : outs.drop 1 = x.pairs.map (fun p => [wrInt (x.prod p.1 p.2)])) :
    ∃ k out, k ≤ 4 * ts.sum + 39 * x.pairs.length + 28 ∧
      RunsWithin (batchProg P) w x.enc k out ∧
      out = x.pairs.map (fun p => wrInt (x.prod p.1 p.2)) := by
  have hbig1 : B + 3 * x.pairs.length + 1 < 2 ^ w := by omega
  have h4big : 4 * x.enc.length + 100 + 3 * x.pairs.length + 1 < 2 ^ w := by
    rw [← hB]; exact hbig1
  cases ts with
  | nil => exact absurd hph (by simp [wrPhases, ThinQuery])
  | cons t0 ts' =>
    cases outs with
    | nil => exact absurd hph (by simp [wrPhases, ThinQuery])
    | cons o0 outs' =>
      simp only [wrPhases, ThinQuery] at hph
      obtain ⟨hHalt0, hout0, hph'⟩ := hph
      rw [wrFeed_wrInit_nil] at hHalt0 hout0 hph'
      have hinv0 : preInv P x B (2 * x.pairs.length)
          ((wrStep (batchProg P) w (fun _ => 0))^[13] (wrInit w x.enc)) :=
        preInv_init P w x B hB h4big
      obtain ⟨c0, hpre0, hpreOut⟩ :=
        setupProg_loop P w x B hB h4big hwords (2 * x.pairs.length) (le_refl _) _ hinv0
      have hpre : (wrStep (batchProg P) w (fun _ => 0))^[14 * x.pairs.length + 16]
          (wrInit w x.enc) = c0 := by
        rw [show 14 * x.pairs.length + 16 = (7 * (2 * x.pairs.length) + 3) + 13 by ring,
          Function.iterate_add_apply, hpre0]
      have hend := setupProg_end_traj P w x B 0 (by omega) hB h4big hwords
      rw [hpre] at hend
      have hreg0 : ∀ r ≤ maxReg P, c0.reg r = (wrInit w x.enc).reg r := by
        intro r hr
        have h := (setupProg_end_traj P w x B r hr hB h4big hwords).1
        rwa [hpre] at h
      have hrc0 : c0.rc = (wrInit w x.enc).rc := hend.2
      have hmem0 : ∀ a < B, c0.mem a = (wrInit w x.enc).mem a := by
        intro a ha
        rw [hpreOut.memL a ha]
        rfl
      have hshift0 : c0 = shift P B c0.mem c0.reg (wrInit w x.enc) := by
        refine shift_self P B c0 _ ?_ hreg0 hmem0 hrc0
        rw [hpreOut.pc]
        show pre + 4 * min (wrInit w x.enc).pc P.length = 32
        rw [show (wrInit w x.enc).pc = 0 from rfl, Nat.zero_min]
        simp [pre]
      have hzero0 : ∀ a, B ≤ a → (wrInit w x.enc).mem a = 0 := by
        intro a ha
        show x.enc.getD a 0 = 0
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      obtain ⟨u, hu, k2, hk2, hrun2, hHalt', hzero'⟩ :=
        sim_until_halt P B c0.mem c0.reg w hms hpreOut.rB (wrInit w x.enc)
          (by show 0 ≤ P.length; omega) hzero0 t0 hHalt0
      rw [← hshift0] at hrun2
      set sf : WRCfg := (wrStep P w (fun _ => 0))^[u] (wrInit w x.enc) with hsfdef
      have hinit_lt : (∀ r, (wrInit w x.enc).reg r < 2 ^ w) ∧
          (∀ a, (wrInit w x.enc).mem a < 2 ^ w) :=
        wrInit_lt w x.enc henc hlen Nat.lt_two_pow_self
      have hsfreg : ∀ r, sf.reg r < 2 ^ w := (run_lt hinit_lt.1 hinit_lt.2 u).1
      have hsfmem : ∀ a, sf.mem a < 2 ^ w := (run_lt hinit_lt.1 hinit_lt.2 u).2
      have hft : (wrStep P w (fun _ => 0))^[t0] (wrInit w x.enc) = sf :=
        iterate_halted_eq (f := wrStep P w (fun _ => 0)) hsfdef.symm
          (wrStep_halted P w (fun _ => 0) sf hHalt') hu
      rw [hft] at hph'
      have hc0pc : (shift P B c0.mem c0.reg sf).pc = drvStart P := by
        rw [shift_pc]
        have hmin : min sf.pc P.length = P.length := Nat.min_eq_right hHalt'
        rw [hmin]
        simp [drvStart, pre, setupProg_length]
      have hregB : ∀ r, maxReg P < r → (shift P B c0.mem c0.reg sf).reg r = c0.reg r := by
        intro r hr; rw [shift_reg, if_neg (by omega)]
      have hmemB : ∀ b, B ≤ b → (shift P B c0.mem c0.reg sf).mem b = c0.mem b := by
        intro b hb; rw [shift_mem, if_neg (by omega)]
      have hmemPairs0 : ∀ i, i < 2 * x.pairs.length →
          (shift P B c0.mem c0.reg sf).mem (B + i) = (wrPairs x.pairs).getD i 0 := by
        intro i hi
        rw [hmemB _ (by omega), hpreOut.memU _ (by omega), memAt_eq_ite (by omega), wrPairs_length,
          if_pos (by omega)]
        congr 1
        omega
      obtain ⟨c1, hrun1, hinv1⟩ :=
        save_block_init P w x B (shift P B c0.mem c0.reg sf) sf
          ((shift P B c0.mem c0.reg sf).mem 0) hc0pc
          (by rw [hregB _ (maxReg_lt_rB P)]; exact hpreOut.rB)
          (by rw [hregB _ (maxReg_lt_rO P)]; exact hpreOut.rO)
          (by rw [hregB _ (maxReg_lt_rZ P)]; exact hpreOut.rZ)
          (by rw [hregB _ (maxReg_lt_rM0 P)]; exact hpreOut.rM0)
          (by rw [hregB _ (maxReg_lt_rAptr P)]; exact hpreOut.rAptr)
          (by rw [hregB _ (maxReg_lt_rCnt P)]; exact hpreOut.rCnt)
          (by rw [hregB _ (maxReg_lt_rPtr P)]; exact hpreOut.rPtr)
          (by intro r hr; rw [shift_reg, if_pos hr])
          (by intro b hb; rw [shift_mem, if_pos hb])
          hmemPairs0 rfl
          (by rw [shift_mem, if_pos (by omega)]; exact hsfmem 0)
          (by rw [shift_rc])
          (by omega)
      have hsingle : ∀ o ∈ outs', ∃ a, o = [a] := by
        intro o ho
        rw [show outs' = x.pairs.map (fun p => [wrInt (x.prod p.1 p.2)]) from hcorr] at ho
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp ho
        exact ⟨_, rfl⟩
      have hph'' : wrPhases P w (fun _ => 0) sf ((x.pairs.drop 0).map (fun p => [p.1, p.2])) ts' outs' := by
        simpa using hph'
      obtain ⟨c4, s4, k4, hk4, hrun4, hinv4, hzero4, hans4, hsreg4, hsmem4⟩ :=
        drv_loop P w x B hms hpairw hbig hw2 hB2 ((x.pairs.drop 0).map (fun p => [p.1, p.2]))
          ts' outs' 0 sf [] c1 hinv1 (by omega) rfl hsingle hph'' hzero'
          (by simp) hsfreg hsfmem
      obtain ⟨c5, hrun5, hHalt5, hout5⟩ :=
        drv_finish P w x B s4 ([] ++ outs'.map (fun o => o.getD 0 0)) c4 hinv4
          (by
            intro y hy
            rw [List.nil_append] at hy
            exact hans4 y (by simpa using hy))
          hBm hmm
      have hout_eq : [] ++ outs'.map (fun o => o.getD 0 0)
          = x.pairs.map (fun p => wrInt (x.prod p.1 p.2)) := by
        rw [List.nil_append, show outs' = x.pairs.map (fun p => [wrInt (x.prod p.1 p.2)]) from hcorr,
          List.map_map]
        rfl
      refine ⟨14 * x.pairs.length + 16 + (k2 + (5 + (k4 + (7 * x.pairs.length + 7)))),
        x.pairs.map (fun p => wrInt (x.prod p.1 p.2)), ?_, ?_, rfl⟩
      · rw [show (t0 :: ts').sum = t0 + ts'.sum from rfl]
        have hk2' : k2 ≤ 4 * t0 := by omega
        have hk4' : k4 ≤ 18 * (x.pairs.drop 0).length + 4 * ts'.sum := by
          simpa [List.length_map] using hk4
        have hlen0 : (x.pairs.drop 0).length = x.pairs.length := by simp
        rw [hlen0] at hk4'
        have hid : 14 * x.pairs.length + 16 + (k2 + (5 + (k4 + (7 * x.pairs.length + 7))))
            = 21 * x.pairs.length + 28 + k2 + k4 := by ring
        rw [hid]
        omega
      · have hrun : (wrStep (batchProg P) w (fun _ => 0))^[
            14 * x.pairs.length + 16 + (k2 + (5 + (k4 + (7 * x.pairs.length + 7))))]
            (wrInit w x.enc) = c5 := by
          have h1 : (wrStep (batchProg P) w (fun _ => 0))^[14 * x.pairs.length + 16]
              (wrInit w x.enc) = c0 := hpre
          have h2 : (wrStep (batchProg P) w (fun _ => 0))^[k2] c0
              = shift P B c0.mem c0.reg sf := hrun2
          have h3 : (wrStep (batchProg P) w (fun _ => 0))^[5]
              (shift P B c0.mem c0.reg sf) = c1 := hrun1
          have h4 : (wrStep (batchProg P) w (fun _ => 0))^[k4] c1 = c4 := hrun4
          have h5 : (wrStep (batchProg P) w (fun _ => 0))^[7 * x.pairs.length + 7] c4 = c5 :=
            hrun5
          have hb3 : (wrStep (batchProg P) w (fun _ => 0))^[k2 + (14 * x.pairs.length + 16)]
              (wrInit w x.enc) = shift P B c0.mem c0.reg sf := by
            rw [Function.iterate_add_apply]
            rw [h1, h2]
          have hb2 : (wrStep (batchProg P) w (fun _ => 0))^[
              5 + (k2 + (14 * x.pairs.length + 16))] (wrInit w x.enc) = c1 := by
            rw [Function.iterate_add_apply]
            rw [hb3, h3]
          have hb1 : (wrStep (batchProg P) w (fun _ => 0))^[
              k4 + (5 + (k2 + (14 * x.pairs.length + 16)))] (wrInit w x.enc) = c4 := by
            rw [Function.iterate_add_apply]
            rw [hb2, h4]
          rw [show 14 * x.pairs.length + 16 + (k2 + (5 + (k4 + (7 * x.pairs.length + 7))))
              = (7 * x.pairs.length + 7) + (k4 + (5 + (k2 + (14 * x.pairs.length + 16))))
              from by ring]
          rw [Function.iterate_add_apply]
          rw [hb1, h5]
        refine ⟨?_, ?_⟩
        · rw [hrun]; exact hHalt5
        · rw [hrun]; exact hout5.trans hout_eq

lemma RunsWithin.mono {prog : List WRInstr} {w : ℕ} {input : List ℕ} {t₁ t₂ : ℕ} {out : List ℕ}
    (h : RunsWithin prog w input t₁ out) (ht : t₁ ≤ t₂) :
    RunsWithin prog w input t₂ out := by
  obtain ⟨hhalt, hout⟩ := h
  have hstep : ∀ k, (wrStep prog w (fun _ => 0))^[k]
      ((wrStep prog w (fun _ => 0))^[t₁] (wrInit w input))
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, wrStep_halted prog w (fun _ => 0) _ hhalt]
  have hEq : (wrStep prog w (fun _ => 0))^[t₂] (wrInit w input)
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht]
    rw [Function.iterate_add_apply, hstep]
  exact ⟨by rw [hEq]; exact hhalt, by rw [hEq]; exact hout⟩

lemma enc_length_lt {ε : ℝ} {K : ℕ} (x : ThinInst ε K) {wc w : ℕ} (hwc : 1 ≤ wc)
    (h : WROK wc x.enc w) : x.enc.length < 2 ^ w := by
  have hlog : Nat.log 2 (x.enc.length + 1) + 1 ≤ w := by
    have h1 := h.1
    have h2 : 1 * (Nat.log 2 (x.enc.length + 1) + 1)
        ≤ (wc + 1) * (Nat.log 2 (x.enc.length + 1) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hlt : x.enc.length + 1 < 2 ^ (Nat.log 2 (x.enc.length + 1) + 1) :=
    Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (x.enc.length + 1)
  have hle : 2 ^ (Nat.log 2 (x.enc.length + 1) + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by norm_num) hlog
  omega

lemma wrBudget_le_max (C T : ℝ) (hT : 0 ≤ T) :
    (wrBudget C T : ℝ) ≤ max C 0 * T + max C 0 := by
  have h1 : (wrBudget C T : ℝ) ≤ max (C * T + C) 0 := by
    rw [wrBudget]
    have e : ⌊C * T + C⌋₊ = ⌊max (C * T + C) 0⌋₊ := by
      rcases le_total 0 (C * T + C) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, Nat.floor_of_nonpos h]
        simp
    rw [e]
    exact Nat.floor_le (le_max_right _ _)
  have h2 : max (C * T + C) 0 ≤ max C 0 * T + max C 0 := by
    rcases le_total 0 C with h | h
    · rw [max_eq_left (by nlinarith), max_eq_left h]
    · rw [max_eq_right (by nlinarith), max_eq_right h]
      norm_num
  linarith

lemma fst_mem_wrPairs {p : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : p ∈ l) : p.1 ∈ wrPairs l := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [wrPairs]
    · simp only [wrPairs]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))

lemma snd_mem_wrPairs {p : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : p ∈ l) : p.2 ∈ wrPairs l := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [wrPairs]
    · simp only [wrPairs]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))


end
end OpenProblems.QEDM032

open OpenProblems.QEDM032

theorem solution
    (ε γp γq : ℝ) (K : ℕ) (A : WRAlgo) (C : ℝ)
    (hC : 4 ≤ A.wc)
    (hmem : ∀ (x : ThinInst ε K) (w : ℕ),
      WROK A.wc (wrAllWords ((ThinQuery ε K).phases x)) w →
      MemSafe A.prog w (4 * x.enc.length + 100))
    (hph : ∀ (x : ThinInst ε K) (w : ℕ),
      WROK A.wc (wrAllWords ((ThinQuery ε K).phases x)) w →
      ∃ (ts : List ℕ) (outs : List (List ℕ)),
        wrPhases A.prog w (fun _ => 0) (wrInit w []) ((ThinQuery ε K).phases x) ts outs ∧
        (ts.take 1).sum ≤ wrBudget C ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp) ∧
        (ts.drop 1).sum ≤ wrBudget C ((x.pairs.length : ℝ) * (x.D : ℝ) ^ γq) ∧
        (ThinQuery ε K).Correct x outs) :
    ∃ A' : WRAlgo, ∃ C' : ℝ, 0 < C' ∧
      ∀ (x : ThinInst ε K) (w : ℕ), WROK A'.wc x.enc w →
        ∃ out : List ℕ,
          RunsWithin A'.prog w x.enc
            (wrBudget C' ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp
              + (x.pairs.length : ℝ) * (x.D : ℝ) ^ γq
              + (x.enc.length : ℝ) + (x.pairs.length : ℝ) + 1)) out ∧
          out = x.pairs.map (fun p => wrInt (x.prod p.1 p.2)) := by
  refine ⟨⟨batchProg A.prog, 2 * A.wc + 1⟩, 20 * max C 0 + 200, by positivity, ?_⟩
  intro x w hWOK
  have hWOK' : WROK A.wc (wrAllWords ((ThinQuery ε K).phases x)) w :=
    wrok_phases x hC (by simpa using hWOK)
  obtain ⟨ts, outs, hphases, hbud1, hbud2, hcorr⟩ := hph x w hWOK'
  have hms : MemSafe A.prog w (4 * x.enc.length + 100) := hmem x w hWOK'
  -- word facts
  have hlenw : x.enc.length < 2 ^ w := enc_length_lt x (by show 1 ≤ 2 * A.wc + 1; omega) hWOK
  have hlenw2 : x.enc.length + 1 ≤ 2 ^ w := by omega
  have hwords : ∀ y ∈ wrPairs x.pairs, y < 2 ^ w := by
    intro y hy
    exact hWOK'.2 y (by rw [wrAllWords_phases]; exact List.mem_append_right _ hy)
  have henc : ∀ y ∈ x.enc, y < 2 ^ w := by
    intro y hy
    exact hWOK'.2 y (by rw [wrAllWords_phases]; exact List.mem_append_left _ hy)
  have hpairw : ∀ p ∈ x.pairs, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := by
    intro p hp
    exact ⟨hwords _ (fst_mem_wrPairs hp), hwords _ (snd_mem_wrPairs hp)⟩
  have hbig5 : 5 * (Nat.log 2 (x.enc.length + 1) + 1) ≤ w := by
    have h1 := hWOK.1
    have h2 : 5 ≤ (2 * A.wc + 1) + 1 := by omega
    have h3 : 5 * (Nat.log 2 (x.enc.length + 1) + 1)
        ≤ ((2 * A.wc + 1) + 1) * (Nat.log 2 (x.enc.length + 1) + 1) :=
      Nat.mul_le_mul_right _ h2
    exact h3.trans h1
  have hbig : 4 * x.enc.length + 100 + 3 * x.pairs.length + 3 < 2 ^ w :=
    pow_bound3 (enc_length_ge_three x) (two_mul_pairs_le_enc x) hbig5
  have hw2 : 2 < 2 ^ w := by omega
  have hB2 : 2 < 4 * x.enc.length + 100 := by omega
  have hmm : x.pairs.length < 2 ^ w := by omega
  have hBm : 4 * x.enc.length + 100 + 2 * x.pairs.length + 1 + x.pairs.length < 2 ^ w := by
    omega
  obtain ⟨k, out, hk, hrun, hout⟩ :=
    batch_run A.prog w x (4 * x.enc.length + 100) rfl hms ts outs hphases hbig hwords henc
      hlenw hpairw hw2 hB2 hmm hBm hcorr
  refine ⟨out, RunsWithin.mono hrun ?_, hout⟩
  -- budget
  set C' : ℝ := 20 * max C 0 + 200 with hC'def
  set T1 : ℝ := (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp with hT1def
  set T2 : ℝ := (x.pairs.length : ℝ) * (x.D : ℝ) ^ γq with hT2def
  have hT1nn : 0 ≤ T1 := by rw [hT1def]; positivity
  have hT2nn : 0 ≤ T2 := by rw [hT2def]; positivity
  have hbud1' : ((ts.take 1).sum : ℝ) ≤ max C 0 * T1 + max C 0 :=
    le_trans (by exact_mod_cast hbud1) (wrBudget_le_max C T1 hT1nn)
  have hbud2' : ((ts.drop 1).sum : ℝ) ≤ max C 0 * T2 + max C 0 :=
    le_trans (by exact_mod_cast hbud2) (wrBudget_le_max C T2 hT2nn)
  have hsum : ((ts.sum : ℕ) : ℝ)
      ≤ max C 0 * T1 + max C 0 + (max C 0 * T2 + max C 0) := by
    have e : (ts.take 1).sum + (ts.drop 1).sum = ts.sum := List.sum_take_add_sum_drop ..
    have hcast : ((ts.sum : ℕ) : ℝ) = ((ts.take 1).sum : ℝ) + ((ts.drop 1).sum : ℝ) := by
      rw [← e]; push_cast; ring
    rw [hcast]
    linarith [hbud1', hbud2']
  have hstep : ((k : ℕ) : ℝ)
      ≤ 4 * (max C 0 * T1 + max C 0 + (max C 0 * T2 + max C 0)) + 39 * x.pairs.length + 28 := by
    have hk' : (k : ℝ) ≤ 4 * ts.sum + 39 * x.pairs.length + 28 := by exact_mod_cast hk
    have h4 : (4 * (ts.sum : ℝ)) ≤ 4 * (max C 0 * T1 + max C 0 + (max C 0 * T2 + max C 0)) := by
      linarith
    push_cast
    linarith
  have hlen3 : (3 : ℝ) ≤ (x.enc.length : ℝ) := by
    exact_mod_cast enc_length_ge_three x
  have hmnn : (0 : ℝ) ≤ (x.pairs.length : ℝ) := by positivity
  have hmC : 0 ≤ max C 0 := le_max_right C 0
  have hC'nn : 0 ≤ C' := by rw [hC'def]; positivity
  have h4C : 4 * max C 0 ≤ C' := by rw [hC'def]; linarith
  have h8C : 8 * max C 0 + 28 ≤ C' * (x.enc.length : ℝ) := by
    have h2 : (20 * max C 0 + 200) * 3 ≤ C' * (x.enc.length : ℝ) := by
      rw [hC'def]
      nlinarith
    nlinarith
  have h39 : (39 : ℝ) ≤ C' := by rw [hC'def]; nlinarith
  have hfinal : (4 * (max C 0 * T1 + max C 0 + (max C 0 * T2 + max C 0))
        + 39 * x.pairs.length + 28 : ℝ) ≤
      C' * (T1 + T2 + (x.enc.length : ℝ) + (x.pairs.length : ℝ) + 1) + C' := by
    have h1 : 4 * (max C 0 * T1 + max C 0 * T2) ≤ C' * (T1 + T2) := by
      nlinarith [h4C, hT1nn, hT2nn, hmC]
    have h2 : (39 : ℝ) * x.pairs.length ≤ C' * (x.pairs.length : ℝ) := by
      nlinarith [h39, hmnn]
    nlinarith [h1, h2, h8C, hC'nn]
  refine Nat.le_floor ?_
  show (k : ℝ) ≤ C' * (T1 + T2 + (x.enc.length : ℝ) + (x.pairs.length : ℝ) + 1) + C'
  linarith [hstep, hfinal]
