-- Prove2me | solution 1 for SimpleOmega94.speedup_ram_p4b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T19:25:27.137098+00:00
-- url     : https://prove2.me/submissions/e1dcfd60-3207-47a6-88f3-091800caee1b

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.SpeedupRAMP4b

/-! ## Section 1: Exact `Nat.rec` Execution Primitives & Flat-Block Micro-Gadgets -/

private def progAt (prog : RAMProgram) (pc₀ : ℕ) (sub : RAMProgram) : Prop :=
  ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]

private def evalCount (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram)
    (n : ℕ) (st : RAMState w) : ZMod p :=
  Nat.rec (motive := fun _ => RAMState w → ZMod p)
    (fun st => if st.halted && st.accepted then 1 else 0)
    (fun _ ih st =>
      if st.halted then (if st.accepted then 1 else 0)
      else
        match prog[st.pc]? with
        | some (.guessBit _) =>
          ih (ramStep prog st false).1 + ih (ramStep prog st true).1
        | _ =>
          ih (ramStep prog st false).1) n st

private def haltsWithin {w : ℕ} (prog : RAMProgram) (n : ℕ) (st : RAMState w) : Prop :=
  Nat.rec (motive := fun _ => RAMState w → Prop)
    (fun st => st.halted = true)
    (fun _ ih st => st.halted = true ∨ ∀ c : Bool, ih (ramStep prog st c).1) n st

private def DetExec {w : ℕ} (prog : RAMProgram) (k : ℕ) (s₁ s₂ : RAMState w) : Prop :=
  Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
    (fun s₁ s₂ => s₁ = s₂)
    (fun _ ih s₁ s₂ =>
      s₁.halted = false ∧
      (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
      ih (ramStep prog s₁ false).1 s₂) k s₁ s₂

private lemma progAt_split {prog p₁ p₂ : RAMProgram} {pc₀ : ℕ}
    (h : progAt prog pc₀ (p₁ ++ p₂)) :
    progAt prog pc₀ p₁ ∧ progAt prog (pc₀ + p₁.length) p₂ := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := h i (by simp; omega)
    simpa [List.getElem_append_left hi] using h1
  · have h2 := h (p₁.length + i) (by simp; omega)
    have hidx : pc₀ + (p₁.length + i) = pc₀ + p₁.length + i := by omega
    rw [hidx, List.getElem_append_right (by omega)] at h2
    simpa [Nat.add_sub_cancel_left] using h2

private lemma progAt_getElem? {prog sub : RAMProgram} {pc₀ i : ℕ}
    (h : progAt prog pc₀ sub) (hi : i < sub.length) (x : RAMInstr) (hx : sub[i] = x) :
    prog[pc₀ + i]? = some x := by
  rw [h i hi, hx]

private lemma flatSubAt {prog blk : RAMProgram} {pc₀ off : ℕ}
    (hAt : progAt prog pc₀ blk) (sub : RAMProgram) (hle : off + sub.length ≤ blk.length)
    (heq : ∀ i (hi : i < sub.length), blk[off + i]'(by omega) = sub[i]) :
    progAt prog (pc₀ + off) sub := fun i hi => by
  have h1 := hAt (off + i) (by omega)
  rw [show pc₀ + (off + i) = pc₀ + off + i by omega] at h1
  rw [h1, heq i hi]

private lemma DetExec.refl {w : ℕ} {prog : RAMProgram} (st : RAMState w) :
    DetExec prog 0 st st := rfl

private lemma DetExec.single {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    (hh : st.halted = false) (hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d)) :
    DetExec prog 1 st (ramStep prog st false).1 :=
  ⟨hh, hng, rfl⟩

private lemma DetExec.trans {w : ℕ} {prog : RAMProgram} {k₁ k₂ : ℕ} {s₀ s₁ s₂ : RAMState w}
    (h₁ : DetExec prog k₁ s₀ s₁) (h₂ : DetExec prog k₂ s₁ s₂) :
    DetExec prog (k₁ + k₂) s₀ s₂ := by
  induction k₁ generalizing s₀ with
  | zero =>
    change s₀ = s₁ at h₁; subst h₁; simpa using h₂
  | succ k ih =>
    obtain ⟨hh, hng, hrest⟩ := h₁
    rw [show k + 1 + k₂ = (k + k₂) + 1 by omega]
    exact ⟨hh, hng, ih hrest⟩

private lemma ramStep_nonGuess {w : ℕ} (prog : RAMProgram) (st : RAMState w)
    (hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d)) (c : Bool) :
    ramStep prog st c = ((ramStep prog st false).1, false) := by
  by_cases hh : st.halted = true
  · simp [ramStep, hh]
  · simp only [ramStep, hh, Bool.false_eq_true, ite_false]
    cases hpc : prog[st.pc]? with
    | none => rfl
    | some instr =>
      cases instr with
      | guessBit d => exact absurd hpc (hng d)
      | _ => rfl

private lemma haltsWithin_succ {w : ℕ} (prog : RAMProgram) (n : ℕ) (st : RAMState w) :
    haltsWithin prog (n + 1) st = (st.halted = true ∨ ∀ c : Bool, haltsWithin prog n (ramStep prog st c).1) := rfl

private lemma evalCount_succ (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram) (n : ℕ) (st : RAMState w) :
    evalCount p prog (n + 1) st =
      if st.halted then (if st.accepted then 1 else 0)
      else match prog[st.pc]? with
        | some (.guessBit _) => evalCount p prog n (ramStep prog st false).1 + evalCount p prog n (ramStep prog st true).1
        | _ => evalCount p prog n (ramStep prog st false).1 := rfl

private lemma haltsWithin_halted {w : ℕ} (prog : RAMProgram) (st : RAMState w)
    (hh : st.halted = true) : ∀ n, haltsWithin prog n st
  | 0 => hh
  | _ + 1 => Or.inl hh

private lemma haltsWithin_mono {w : ℕ} (prog : RAMProgram) :
    ∀ {n₁ n₂ : ℕ} {st : RAMState w}, n₁ ≤ n₂ → haltsWithin prog n₁ st → haltsWithin prog n₂ st
  | 0, n₂, st, _, h => haltsWithin_halted prog st h n₂
  | n₁ + 1, n₂, st, hle, h => by
    cases n₂ with
    | zero => omega
    | succ m =>
      rcases h with hh | hs
      · exact Or.inl hh
      · exact Or.inr fun c => haltsWithin_mono prog (by omega) (hs c)

private lemma evalCount_halted (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram)
    (st : RAMState w) (hh : st.halted = true) :
    ∀ n, evalCount p prog n st = if st.accepted then 1 else 0
  | 0 => by simp [evalCount, hh]
  | n + 1 => by simp [evalCount, hh]

private lemma evalCount_eq_of_haltsWithin (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram) :
    ∀ {n₁ n₂ : ℕ} {st : RAMState w},
      haltsWithin prog n₁ st → n₁ ≤ n₂ → evalCount p prog n₂ st = evalCount p prog n₁ st
  | 0, n₂, st, hh, _ => by
    rw [evalCount_halted p prog st hh n₂, evalCount_halted p prog st hh 0]
  | n₁ + 1, n₂, st, h, hle => by
    cases n₂ with
    | zero => omega
    | succ m =>
      rcases h with hh | hs
      · rw [evalCount_halted p prog st hh (m + 1), evalCount_halted p prog st hh (n₁ + 1)]
      · by_cases hh : st.halted = true
        · rw [evalCount_halted p prog st hh (m + 1), evalCount_halted p prog st hh (n₁ + 1)]
        · have hhF : st.halted = false := Bool.eq_false_iff.mpr hh
          change (if st.halted then (if st.accepted then 1 else 0) else match prog[st.pc]? with
            | some (.guessBit _) => evalCount p prog m (ramStep prog st false).1 + evalCount p prog m (ramStep prog st true).1
            | _ => evalCount p prog m (ramStep prog st false).1) =
            (if st.halted then (if st.accepted then 1 else 0) else match prog[st.pc]? with
            | some (.guessBit _) => evalCount p prog n₁ (ramStep prog st false).1 + evalCount p prog n₁ (ramStep prog st true).1
            | _ => evalCount p prog n₁ (ramStep prog st false).1)
          simp only [hhF, Bool.false_eq_true, ite_false]
          cases prog[st.pc]? with
          | none => exact evalCount_eq_of_haltsWithin p prog (hs false) (by omega)
          | some instr =>
            cases instr with
            | guessBit _ =>
              rw [evalCount_eq_of_haltsWithin p prog (hs false) (by omega),
                  evalCount_eq_of_haltsWithin p prog (hs true) (by omega)]
            | _ => exact evalCount_eq_of_haltsWithin p prog (hs false) (by omega)

private lemma DetExec.haltsWithin {w : ℕ} {prog : RAMProgram} {k : ℕ} {s₀ s₁ : RAMState w}
    (h : DetExec prog k s₀ s₁) {fuel : ℕ} (hf : k ≤ fuel)
    (h1 : haltsWithin prog (fuel - k) s₁) : haltsWithin prog fuel s₀ := by
  induction k generalizing s₀ fuel with
  | zero =>
    change s₀ = s₁ at h; subst h; simpa using h1
  | succ k ih =>
    obtain ⟨_, hng, hrest⟩ := h
    cases fuel with
    | zero => omega
    | succ f =>
      rw [haltsWithin_succ]
      refine Or.inr fun c => ?_
      rw [congrArg Prod.fst (ramStep_nonGuess prog s₀ hng c)]
      exact ih hrest (by omega) (by simpa [Nat.succ_sub_succ] using h1)

private lemma DetExec.evalCount_eq (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} {prog : RAMProgram}
    {k : ℕ} {s₀ s₁ : RAMState w}
    (h : DetExec prog k s₀ s₁) {fuel : ℕ} (hf : k ≤ fuel) :
    evalCount p prog fuel s₀ = evalCount p prog (fuel - k) s₁ := by
  induction k generalizing s₀ fuel with
  | zero =>
    change s₀ = s₁ at h; subst h; simp
  | succ k ih =>
    obtain ⟨hh, hng, hrest⟩ := h
    cases fuel with
    | zero => omega
    | succ f =>
      rw [evalCount_succ]
      simp only [hh, Bool.false_eq_true, ite_false]
      cases hpc : prog[s₀.pc]? with
      | none =>
        rw [ih hrest (by omega), Nat.succ_sub_succ]
      | some instr =>
        cases instr with
        | guessBit d => exact absurd hpc (hng d)
        | _ => rw [ih hrest (by omega), Nat.succ_sub_succ]

private lemma haltsWithin_guessStep {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.guessBit d)) {f : ℕ} (hf : 1 ≤ f)
    (h0 : haltsWithin prog (f - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d 0 })
    (h1 : haltsWithin prog (f - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w 1) }) :
    haltsWithin prog f st := by
  cases f with
  | zero => omega
  | succ m =>
    rw [haltsWithin_succ]
    refine Or.inr fun c => ?_
    cases c
    · simpa [ramStep, hh, hpc] using h0
    · simpa [ramStep, hh, hpc] using h1

private lemma evalCount_guessStep (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} {prog : RAMProgram}
    {st : RAMState w} {d : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.guessBit d)) {f : ℕ} (hf : 1 ≤ f) :
    evalCount p prog f st =
      evalCount p prog (f - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d 0 } +
      evalCount p prog (f - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w 1) } := by
  cases f with
  | zero => omega
  | succ m =>
    rw [evalCount_succ]
    simp only [hh, hpc, Bool.false_eq_true, ite_false, Nat.add_sub_cancel, ramStep]
    rfl

/-! ### `BitVec` Arithmetic & Straight-Line Executor -/

private lemma bv_toNat_ofNat_lt {w a : ℕ} (ha : a < 2 ^ w) :
    (BitVec.ofNat w a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private lemma bv_ofNat_add {w a b : ℕ} :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private lemma bv_ofNat_sub {w a b : ℕ} (hba : b ≤ a) (ha : a < 2 ^ w) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_toNat_ofNat_lt ha, bv_toNat_ofNat_lt (by omega),
      bv_toNat_ofNat_lt (by omega)]
  have : 2 ^ w - b + a = 2 ^ w + (a - b) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma bv_ofNat_shl {w a s : ℕ} (hs : s < 2 ^ w) (ha : a < 2 ^ w) (hprod : a * 2 ^ s < 2 ^ w) :
    BitVec.ofNat w a <<< (BitVec.ofNat w s).toNat = BitVec.ofNat w (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_toNat_ofNat_lt hs, bv_toNat_ofNat_lt ha,
      bv_toNat_ofNat_lt hprod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hprod]

private def isPlainInstr : RAMInstr → Bool
  | .loadImm _ _ | .loadMem _ _ | .storeMem _ _
  | .add _ _ _ | .sub _ _ _ | .xor _ _ _ | .shl _ _ _ | .shr _ _ _ => true
  | _ => false

private def stepPlain {w : ℕ} (instr : RAMInstr) (st : RAMState w) : RAMState w :=
  match instr with
  | .loadImm d v => { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w v) }
  | .loadMem d a => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a).toNat) }
  | .storeMem a s => { st with pc := st.pc + 1, mem := Function.update st.mem (st.regs a).toNat (st.regs s) }
  | .add d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a + st.regs b) }
  | .sub d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a - st.regs b) }
  | .xor d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a ^^^ st.regs b) }
  | .shl d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a <<< (st.regs b).toNat) }
  | .shr d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a >>> (st.regs b).toNat) }
  | _ => st

private def execPlain {w : ℕ} (L : RAMProgram) (st : RAMState w) : RAMState w :=
  L.foldl (fun s i => stepPlain i s) st

private lemma detExec_plain_one {w : ℕ} {prog : RAMProgram} {st : RAMState w} {instr : RAMInstr}
    (hh : st.halted = false) (hg : prog[st.pc]? = some instr) (hp : isPlainInstr instr = true) :
    DetExec prog 1 st (stepPlain instr st) := by
  have hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d) := fun d h => by
    rw [hg] at h; cases h; simp [isPlainInstr] at hp
  have hstep : (ramStep prog st false).1 = stepPlain instr st := by
    cases instr <;> simp [isPlainInstr] at hp <;> simp [ramStep, hh, hg, stepPlain]
  rw [← hstep]; exact DetExec.single hh hng

private lemma detExec_plainSeq {w : ℕ} {prog : RAMProgram} {base : ℕ} (L : RAMProgram)
    (hAt : progAt prog base L) (hplain : ∀ i ∈ L, isPlainInstr i = true)
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false) :
    DetExec prog L.length st (execPlain L st) := by
  induction L generalizing base st with
  | nil => exact DetExec.refl st
  | cons a rest ih =>
    have haP : isPlainInstr a = true := hplain a (by simp)
    have hrestP : ∀ i ∈ rest, isPlainInstr i = true := fun i hi => hplain i (by simp [hi])
    have hg0 : prog[st.pc]? = some a := by
      have h0 := hAt 0 (by simp)
      simp only [add_zero, List.getElem_cons_zero] at h0
      rwa [hpc]
    have h1 := detExec_plain_one hh hg0 haP
    have hpc1 : (stepPlain a st).pc = base + 1 := by
      cases a <;> simp [isPlainInstr] at haP <;> simp [stepPlain, hpc]
    have hh1 : (stepPlain a st).halted = false := by
      cases a <;> simp [isPlainInstr] at haP <;> simp [stepPlain, hh]
    have hAtRest : progAt prog (base + 1) rest := fun i hi => by
      have h := hAt (i + 1) (by simp; omega)
      simpa [add_assoc, Nat.add_comm 1 i] using h
    have hrest := ih hAtRest hrestP (stepPlain a st) hpc1 hh1
    simpa [execPlain, List.length_cons, Nat.add_comm 1 rest.length] using h1.trans hrest

private lemma detExec_branchLt_true {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    {a b : Fin 8} {tgt : ℕ} (hh : st.halted = false)
    (hg : prog[st.pc]? = some (.branchLt a b tgt)) (hlt : (st.regs a).toNat < (st.regs b).toNat) :
    DetExec prog 1 st { st with pc := tgt } := by
  have hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d) := fun d h => by rw [hg] at h; cases h
  have hstep : (ramStep prog st false).1 = { st with pc := tgt } := by simp [ramStep, hh, hg, hlt]
  rw [← hstep]; exact DetExec.single hh hng

private lemma detExec_branchLt_false {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    {a b : Fin 8} {tgt : ℕ} (hh : st.halted = false)
    (hg : prog[st.pc]? = some (.branchLt a b tgt)) (hge : ¬ (st.regs a).toNat < (st.regs b).toNat) :
    DetExec prog 1 st { st with pc := st.pc + 1 } := by
  have hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d) := fun d h => by rw [hg] at h; cases h
  have hstep : (ramStep prog st false).1 = { st with pc := st.pc + 1 } := by simp [ramStep, hh, hg, hge]
  rw [← hstep]; exact DetExec.single hh hng

/-! ### Micro-Gadgets (`loadVar`, `storeVar`, `loadTape`, `jmp`) -/

private def loadVar (dst : Fin 8) (idx : ℕ) : RAMProgram :=
  [.loadImm 6 idx, .add 6 7 6, .loadMem dst 6]

private def storeVar (idx : ℕ) (src : Fin 8) : RAMProgram :=
  [.loadImm 6 idx, .add 6 7 6, .storeMem 6 src]

private def loadTape (dst : Fin 8) (idx : ℕ) : RAMProgram :=
  [.loadMem 6 7, .loadImm dst idx, .add 6 6 dst, .loadMem dst 6]

private def jmp (target : ℕ) : RAMProgram :=
  [.loadImm 5 0, .loadImm 6 1, .branchLt 5 6 target]

private lemma detExec_loadVar {w : ℕ} {prog : RAMProgram} {base idx SBase : ℕ} {dst : Fin 8}
    (_hd6 : dst ≠ 6) (_hd7 : dst ≠ 7)
    (hAt : progAt prog base (loadVar dst idx))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase) (hsum : SBase + idx < 2 ^ w) :
    DetExec prog 3 st
      { st with
        pc := base + 3
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + idx)))
          dst (st.mem (SBase + idx)) } := by
  have hd := detExec_plainSeq (loadVar dst idx) hAt
    (by intro i hi; simp [loadVar] at hi; rcases hi with rfl | rfl | rfl <;> rfl) st hpc hh
  have heq : execPlain (loadVar dst idx) st =
      { st with
        pc := base + 3
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + idx)))
          dst (st.mem (SBase + idx)) } := by
    simp only [execPlain, loadVar, List.foldl_cons, List.foldl_nil, stepPlain, hpc,
      Function.update_self, Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6), hr7,
      bv_ofNat_add, bv_toNat_ofNat_lt hsum, Function.update_idem]
  rwa [heq] at hd

private lemma detExec_storeVar {w : ℕ} {prog : RAMProgram} {base idx SBase : ℕ} {src : Fin 8}
    (hs6 : src ≠ 6)
    (hAt : progAt prog base (storeVar idx src))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase) (hsum : SBase + idx < 2 ^ w) :
    DetExec prog 3 st
      { st with
        pc := base + 3
        regs := Function.update st.regs 6 (BitVec.ofNat w (SBase + idx))
        mem := Function.update st.mem (SBase + idx) (st.regs src) } := by
  have hd := detExec_plainSeq (storeVar idx src) hAt
    (by intro i hi; simp [storeVar] at hi; rcases hi with rfl | rfl | rfl <;> rfl) st hpc hh
  have heq : execPlain (storeVar idx src) st =
      { st with
        pc := base + 3
        regs := Function.update st.regs 6 (BitVec.ofNat w (SBase + idx))
        mem := Function.update st.mem (SBase + idx) (st.regs src) } := by
    simp only [execPlain, storeVar, List.foldl_cons, List.foldl_nil, stepPlain, hpc,
      Function.update_self, Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6), hr7,
      bv_ofNat_add, bv_toNat_ofNat_lt hsum, Function.update_idem, Function.update_of_ne hs6]
  rwa [heq] at hd

private lemma detExec_loadTape {w : ℕ} {prog : RAMProgram} {base idx SBase memBound : ℕ} {dst : Fin 8}
    (hd6 : dst ≠ 6) (_hd7 : dst ≠ 7)
    (hAt : progAt prog base (loadTape dst idx))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase) (hSBase : SBase < 2 ^ w)
    (hm0 : st.mem SBase = BitVec.ofNat w memBound) (hsum : memBound + idx < 2 ^ w) :
    DetExec prog 4 st
      { st with
        pc := base + 4
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (memBound + idx)))
          dst (st.mem (memBound + idx)) } := by
  have hd := detExec_plainSeq (loadTape dst idx) hAt
    (by intro i hi; simp [loadTape] at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl) st hpc hh
  have heq : execPlain (loadTape dst idx) st =
      { st with
        pc := base + 4
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (memBound + idx)))
          dst (st.mem (memBound + idx)) } := by
    simp only [execPlain, loadTape, List.foldl_cons, List.foldl_nil, stepPlain, hpc, hr7,
      bv_toNat_ofNat_lt hSBase, hm0, Function.update_self, Function.update_of_ne hd6.symm,
      bv_ofNat_add, bv_toNat_ofNat_lt hsum]
    have hreg : Function.update (Function.update (Function.update (Function.update st.regs 6 (BitVec.ofNat w memBound))
        dst (BitVec.ofNat w idx)) 6 (BitVec.ofNat w (memBound + idx))) dst (st.mem (memBound + idx)) =
        Function.update (Function.update st.regs 6 (BitVec.ofNat w (memBound + idx))) dst (st.mem (memBound + idx)) := by
      funext r
      by_cases hrd : r = dst
      · subst hrd; simp
      · by_cases hr6 : r = 6
        · subst hr6; simp [hd6.symm]
        · simp [hrd, hr6]
    rw [hreg]
  rwa [heq] at hd

private lemma detExec_jmp {w : ℕ} (hw : 1 ≤ w) {prog : RAMProgram} {base target : ℕ}
    (hAt : progAt prog base (jmp target))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false) :
    DetExec prog 3 st
      { st with
        pc := target
        regs := Function.update (Function.update st.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } := by
  have h1 := detExec_plainSeq [.loadImm 5 0, .loadImm 6 1]
    (progAt_split (p₁ := [.loadImm 5 0, .loadImm 6 1]) (p₂ := [.branchLt 5 6 target]) hAt).1
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl) st hpc hh
  let st1 := execPlain [.loadImm 5 0, .loadImm 6 1] st
  have h0 : (st1.regs 5).toNat = 0 := by simp [st1, execPlain, stepPlain]
  have h1n : (st1.regs 6).toNat = 1 := by
    simp only [st1, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, Function.update_self]
    exact bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hg2 : prog[st1.pc]? = some (.branchLt 5 6 target) := by
    have hpc1 : st1.pc = base + 2 := by simp [st1, execPlain, stepPlain, hpc]
    rw [hpc1]; exact progAt_getElem? hAt (by simp [jmp]) (.branchLt 5 6 target) rfl
  have h2 := detExec_branchLt_true (st := st1) (by simp [st1, execPlain, stepPlain, hh]) hg2 (by omega)
  have hres := h1.trans h2
  have hst1eq : { st1 with pc := target } =
      { st with pc := target, regs := Function.update (Function.update st.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } := by
    cases st; simp [st1, execPlain, stepPlain]
  rwa [hst1eq] at hres


/-! ### Fast Peeling & 1-Instruction `DetExec` Combinators -/

private lemma progAt_peel {prog a b : RAMProgram} {pc₀ n : ℕ}
    (h : progAt prog pc₀ (a ++ b)) (hlen : a.length = n) :
    progAt prog pc₀ a ∧ progAt prog (pc₀ + n) b := by
  obtain ⟨h1, h2⟩ := progAt_split h
  rw [hlen] at h2; exact ⟨h1, h2⟩

private lemma progAt_cons_peel {prog b : RAMProgram} {pc₀ : ℕ} {x : RAMInstr}
    (h : progAt prog pc₀ (x :: b)) :
    prog[pc₀]? = some x ∧ progAt prog (pc₀ + 1) b := by
  have h1 : prog[pc₀]? = some x := by
    have h0 := h 0 (by simp)
    simpa only [add_zero, List.getElem_cons_zero] using h0
  have h2 : progAt prog (pc₀ + 1) b := fun i hi => by
    have := h (i + 1) (by simp; omega)
    simpa [add_assoc, Nat.add_comm 1 i] using this
  exact ⟨h1, h2⟩

private lemma progAt_rw (b : ℕ) {prog sub : RAMProgram} {a : ℕ} (h : progAt prog a sub) (heq : a = b) :
    progAt prog b sub := heq ▸ h

private lemma getElem_rw {prog : RAMProgram} {a b : ℕ} {x : Option RAMInstr}
    (h : prog[a]? = x) (heq : a = b) : prog[b]? = x := heq ▸ h

private lemma detExec_loadImm {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d : Fin 8} {v : ℕ}
    (hh : st.halted = false) (hg : prog[st.pc]? = some (.loadImm d v)) :
    DetExec prog 1 st { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w v) } :=
  detExec_plain_one hh hg rfl

private lemma detExec_loadMem {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d a : Fin 8}
    (hh : st.halted = false) (hg : prog[st.pc]? = some (.loadMem d a)) :
    DetExec prog 1 st { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a).toNat) } :=
  detExec_plain_one hh hg rfl

private lemma detExec_add {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d a b : Fin 8}
    (hh : st.halted = false) (hg : prog[st.pc]? = some (.add d a b)) :
    DetExec prog 1 st { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a + st.regs b) } :=
  detExec_plain_one hh hg rfl

private lemma detExec_sub {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d a b : Fin 8}
    (hh : st.halted = false) (hg : prog[st.pc]? = some (.sub d a b)) :
    DetExec prog 1 st { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a - st.regs b) } :=
  detExec_plain_one hh hg rfl

private lemma detExec_shl {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d a b : Fin 8}
    (hh : st.halted = false) (hg : prog[st.pc]? = some (.shl d a b)) :
    DetExec prog 1 st { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a <<< (st.regs b).toNat) } :=
  detExec_plain_one hh hg rfl

private lemma detExec_add_pc {w : ℕ} {prog : RAMProgram} {k₁ k₂ : ℕ} {s₀ s₁ s₂ : RAMState w}
    (h₁ : DetExec prog k₁ s₀ s₁) (h₂ : DetExec prog k₂ s₁ s₂) {k : ℕ} (hk : k₁ + k₂ = k) :
    DetExec prog k s₀ s₂ := hk ▸ h₁.trans h₂

/-! ## Section 2: Phase 4b Packet-Emitter Program Definitions & Lengths -/

private def phase4EmitInit : RAMProgram :=
  loadVar 0 14 ++
  (.loadMem 1 0 ::
  (storeVar 17 1 ++
  (.loadImm 5 4 :: .add 0 0 5 ::
  (storeVar 20 0 ++
  (.loadImm 0 0 ::
  storeVar 16 0)))))

private def phase4EmitOrigA (pcEO pcEAux : ℕ) : RAMProgram :=
  loadVar 0 16 ++
  (loadVar 1 17 ++
  (.branchLt 0 1 (pcEO + 10) ::
  (jmp pcEAux ++
  (storeVar 25 0 ++
  (.loadImm 5 1 ::
  (storeVar 23 5 ++
  (loadVar 1 13 ++
  (storeVar 24 1 ++
  (.add 0 0 5 ::
  (storeVar 16 0 ++
  (loadVar 2 20 ++
  (.loadMem 3 2 :: .add 2 2 5 :: .loadMem 4 2 :: .add 2 2 5 ::
  (storeVar 20 2 ++
  (storeVar 26 3 ++
  (storeVar 27 4 ++
  (.loadImm 0 0 ::
  (storeVar 29 0 ++
  (storeVar 30 0 ++
  (storeVar 31 0 ++
  (storeVar 28 0 ++
  (.branchLt 0 3 (pcEO + 77) ::
  (loadTape 1 4 ++
  (.shl 4 4 1 ::
  (loadTape 1 6 ++
  (.branchLt 4 1 (pcEO + 70) ::
  (jmp (pcEO + 77) ++
  (storeVar 22 4 ++
  (.loadImm 0 1 ::
  storeVar 28 0))))))))))))))))))))))))))))

private def phase4EmitOrigB1 (pcEO pcO2 : ℕ) : RAMProgram :=
  loadVar 0 28 ++
  (.loadImm 1 0 :: .branchLt 1 0 (pcO2 + 8) ::
  (jmp pcEO ++
  (.loadImm 0 2 ::
  (storeVar 23 0 ++
  (storeVar 24 1 ++
  (storeVar 25 1 ++
  (storeVar 26 1 ++
  (storeVar 27 1 ++
  (storeVar 28 1 ++
  (storeVar 29 1 ++
  (storeVar 30 1 ++
  (loadTape 0 5 ++
  (storeVar 18 0 ++
  (loadVar 0 18 ++
  (.loadImm 1 0 :: .branchLt 1 0 (pcO2 + 48) ::
  (jmp pcEO ++
  (.loadImm 5 1 :: .sub 0 0 5 ::
  (storeVar 18 0 ++
  (loadVar 2 22 ++
  (.add 3 2 5 ::
  (storeVar 22 3 ++
  (storeVar 31 1 ++
  (loadTape 3 0 ++
  (.branchLt 2 3 (pcO2 + 71) ::
  (jmp (pcO2 + 79) ++
  (loadVar 3 0 ++
  (.add 3 3 2 :: .loadMem 0 3 ::
  storeVar 31 0)))))))))))))))))))))))))))

private def phase4EmitOrig (emitPktProg : ℕ → RAMProgram) (pcEO pcEAux : ℕ) : RAMProgram :=
  phase4EmitOrigA pcEO pcEAux ++
  (emitPktProg (pcEO + 77) ++
  (phase4EmitOrigB1 pcEO (pcEO + 120) ++
  (emitPktProg (pcEO + 199) ++
  jmp (pcEO + 160))))

private def phase4EmitAuxInit : RAMProgram :=
  loadVar 0 14 ++
  (.loadImm 5 1 :: .add 0 0 5 :: .loadMem 1 0 ::
  (storeVar 17 1 ++
  (.loadImm 0 0 ::
  (storeVar 16 0 ++
  (storeVar 27 0 ++
  (storeVar 28 0 ++
  (storeVar 29 0 ++
  (storeVar 30 0 ++
  (storeVar 31 0 ++
  (.loadImm 0 3 ::
  (storeVar 23 0 ++
  (loadVar 0 13 ++
  storeVar 24 0))))))))))))

private def phase4EmitSimpleHead (pcLoop pcExit : ℕ) : RAMProgram :=
  loadVar 0 16 ++
  (loadVar 1 17 ++
  (.branchLt 0 1 (pcLoop + 10) ::
  (jmp pcExit ++
  (storeVar 25 0 ++
  (.loadImm 5 1 :: .add 0 0 5 ::
  (storeVar 16 0 ++
  (loadVar 2 20 ++
  (.loadMem 3 2 :: .add 2 2 5 ::
  (storeVar 20 2 ++
  storeVar 26 3)))))))))

private def phase4EmitAux (emitPktProg : ℕ → RAMProgram) (pcEAux pcEInt : ℕ) : RAMProgram :=
  phase4EmitAuxInit ++
  (phase4EmitSimpleHead (pcEAux + 38) pcEInt ++
  (emitPktProg (pcEAux + 67) ++
  jmp (pcEAux + 38)))

private def phase4EmitIntInit : RAMProgram :=
  loadVar 0 20 ++
  (storeVar 21 0 ++
  (loadVar 0 14 ++
  (.loadImm 5 2 :: .add 0 0 5 :: .loadMem 1 0 ::
  (storeVar 17 1 ++
  (.loadImm 0 0 ::
  (storeVar 16 0 ++
  (.loadImm 0 6 ::
  storeVar 23 0)))))))

private def phase4EmitInt (emitPktProg : ℕ → RAMProgram) (pcEInt pcEAtt : ℕ) : RAMProgram :=
  phase4EmitIntInit ++
  (phase4EmitSimpleHead (pcEInt + 23) pcEAtt ++
  (emitPktProg (pcEInt + 52) ++
  jmp (pcEInt + 23)))

private def phase4EmitPrefixProg (emitPktProg : ℕ → RAMProgram) (pcEmit : ℕ) : RAMProgram :=
  let pcEO := pcEmit + 16
  let pcEAux := pcEO + 245
  let pcEInt := pcEAux + 113
  let pcEAtt := pcEInt + 98
  phase4EmitInit ++
  (phase4EmitOrig emitPktProg pcEO pcEAux ++
  (phase4EmitAux emitPktProg pcEAux pcEInt ++
  phase4EmitInt emitPktProg pcEInt pcEAtt))

private lemma phase4EmitInit_len : phase4EmitInit.length = 16 := by
  simp only [phase4EmitInit, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar]
private lemma phase4EmitOrigA_len (pc1 pc2 : ℕ) : (phase4EmitOrigA pc1 pc2).length = 77 := by
  simp only [phase4EmitOrigA, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, loadTape, jmp]
private lemma phase4EmitOrigB1_len (pc1 pc2 : ℕ) : (phase4EmitOrigB1 pc1 pc2).length = 79 := by
  simp only [phase4EmitOrigB1, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, loadTape, jmp]
private lemma phase4EmitAuxInit_len : phase4EmitAuxInit.length = 38 := by
  simp only [phase4EmitAuxInit, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar]
private lemma phase4EmitSimpleHead_len (pc1 pc2 : ℕ) : (phase4EmitSimpleHead pc1 pc2).length = 29 := by
  simp only [phase4EmitSimpleHead, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, jmp]
private lemma phase4EmitIntInit_len : phase4EmitIntInit.length = 23 := by
  simp only [phase4EmitIntInit, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar]

private lemma phase4EmitOrig_len (emitPktProg : ℕ → RAMProgram) (hEP : ∀ pc, (emitPktProg pc).length = 43)
    (pcEO pcEAux : ℕ) : (phase4EmitOrig emitPktProg pcEO pcEAux).length = 245 := by
  simp only [phase4EmitOrig, List.length_append, phase4EmitOrigA_len, phase4EmitOrigB1_len, hEP, jmp,
    List.length_cons, List.length_nil]

private lemma phase4EmitAux_len (emitPktProg : ℕ → RAMProgram) (hEP : ∀ pc, (emitPktProg pc).length = 43)
    (pcEAux pcEInt : ℕ) : (phase4EmitAux emitPktProg pcEAux pcEInt).length = 113 := by
  simp only [phase4EmitAux, List.length_append, phase4EmitAuxInit_len, phase4EmitSimpleHead_len, hEP, jmp,
    List.length_cons, List.length_nil]

private lemma phase4EmitInt_len (emitPktProg : ℕ → RAMProgram) (hEP : ∀ pc, (emitPktProg pc).length = 43)
    (pcEInt pcEAtt : ℕ) : (phase4EmitInt emitPktProg pcEInt pcEAtt).length = 98 := by
  simp only [phase4EmitInt, List.length_append, phase4EmitIntInit_len, phase4EmitSimpleHead_len, hEP, jmp,
    List.length_cons, List.length_nil]

private lemma phase4EmitPrefixProg_len (emitPktProg : ℕ → RAMProgram) (hEP : ∀ pc, (emitPktProg pc).length = 43)
    (pcEmit : ℕ) : (phase4EmitPrefixProg emitPktProg pcEmit).length = 472 := by
  simp only [phase4EmitPrefixProg, List.length_append, phase4EmitInit_len, phase4EmitOrig_len _ hEP,
    phase4EmitAux_len _ hEP, phase4EmitInt_len _ hEP]


/-! ## Section 4: Packet Emission (`emitListMem`, Types 1, 2, 3, 6) -/

private def mkPkt (w : ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) (w8 : BitVec w) : Fin 10 → BitVec w :=
  fun f => match f.1 with
  | 0 => BitVec.ofNat w a0 | 1 => BitVec.ofNat w a1 | 2 => BitVec.ofNat w a2
  | 3 => BitVec.ofNat w a3 | 4 => BitVec.ofNat w a4 | 5 => BitVec.ofNat w a5
  | 6 => BitVec.ofNat w a6 | 7 => BitVec.ofNat w a7 | 8 => w8 | _ => 0

private def isCellTemp (SBase a : ℕ) : Prop :=
  a = SBase + 16 ∨ a = SBase + 17 ∨ a = SBase + 18 ∨ (SBase + 20 ≤ a ∧ a ≤ SBase + 31)

/-- Memory update from emitting packet list `L` consecutively starting at `bitPos`.
Leaves the 10th word (`[9*w, 10*w)`) of each packet untouched (already `0` in `batchBuf`). -/
private def emitListMem {w : ℕ} (bitPos : ℕ) (L : List (Fin 10 → BitVec w))
    (m : ℕ → BitVec w) : ℕ → BitVec w := fun a =>
  if h : bitPos ≤ a ∧ a < bitPos + L.length * (10 * w) then
    let d := a - bitPos
    let k := d / (10 * w)
    let rem := d % (10 * w)
    if h9 : rem < 9 * w then
      if ((L.getD k (fun _ => 0)) ⟨rem / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (rem % w)
      then BitVec.ofNat w 1 else 0
    else m a
  else m a

private lemma emitListMem_nil {w : ℕ} (bitPos : ℕ) (m : ℕ → BitVec w) :
    emitListMem bitPos [] m = m := by
  funext a; unfold emitListMem; simp

private lemma emitListMem_outside {w : ℕ} {bitPos a : ℕ} {L : List (Fin 10 → BitVec w)} {m : ℕ → BitVec w}
    (h : ¬ (bitPos ≤ a ∧ a < bitPos + L.length * (10 * w))) :
    emitListMem bitPos L m a = m a := by
  unfold emitListMem; rw [dif_neg h]

private lemma emitListMem_singleton {w : ℕ} (_hw : 1 ≤ w) (bitPos : ℕ)
    (pkt : Fin 10 → BitVec w) (m : ℕ → BitVec w) :
    emitListMem bitPos [pkt] m = fun a =>
      if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
        let d := a - bitPos
        if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
        then BitVec.ofNat w 1 else 0
      else m a := by
  funext a; unfold emitListMem
  simp only [List.length_singleton, one_mul]
  by_cases h10 : bitPos ≤ a ∧ a < bitPos + 10 * w
  · rw [dif_pos h10]
    have hd : a - bitPos < 10 * w := by omega
    have hdiv : (a - bitPos) / (10 * w) = 0 := Nat.div_eq_of_lt hd
    have hmod : (a - bitPos) % (10 * w) = a - bitPos := Nat.mod_eq_of_lt hd
    by_cases h9 : bitPos ≤ a ∧ a < bitPos + 9 * w
    · rw [dif_pos h9, dif_pos (by omega : (a - bitPos) % (10 * w) < 9 * w)]
      simp [hdiv, hmod]
    · rw [dif_neg h9, dif_neg (by omega : ¬ (a - bitPos) % (10 * w) < 9 * w)]
  · rw [dif_neg h10, dif_neg (by omega)]

private lemma emitListMem_append {w : ℕ} (hw : 1 ≤ w) (bitPos : ℕ)
    (L₁ L₂ : List (Fin 10 → BitVec w)) (m : ℕ → BitVec w) :
    emitListMem (bitPos + L₁.length * (10 * w)) L₂ (emitListMem bitPos L₁ m) =
      emitListMem bitPos (L₁ ++ L₂) m := by
  funext a
  have hlen : (L₁ ++ L₂).length * (10 * w) = L₁.length * (10 * w) + L₂.length * (10 * w) := by
    rw [List.length_append, add_mul]
  by_cases h2 : bitPos + L₁.length * (10 * w) ≤ a ∧ a < bitPos + L₁.length * (10 * w) + L₂.length * (10 * w)
  · have h12 : bitPos ≤ a ∧ a < bitPos + (L₁ ++ L₂).length * (10 * w) := by rw [hlen]; omega
    have hnot1 : ¬ (bitPos ≤ a ∧ a < bitPos + L₁.length * (10 * w)) := by omega
    have hsub : a - bitPos = (10 * w) * L₁.length + (a - (bitPos + L₁.length * (10 * w))) := by
      have : (10 * w) * L₁.length = L₁.length * (10 * w) := mul_comm _ _
      omega
    have hpos : 0 < 10 * w := by omega
    have hdiv : (a - bitPos) / (10 * w) = L₁.length + (a - (bitPos + L₁.length * (10 * w))) / (10 * w) := by
      rw [hsub, Nat.mul_add_div hpos]
    have hmod : (a - bitPos) % (10 * w) = (a - (bitPos + L₁.length * (10 * w))) % (10 * w) := by
      rw [hsub, Nat.mul_add_mod]
    have hgetD : (L₁ ++ L₂).getD ((a - bitPos) / (10 * w)) (fun _ => 0) =
        L₂.getD ((a - (bitPos + L₁.length * (10 * w))) / (10 * w)) (fun _ => 0) := by
      rw [hdiv]
      set q2 := (a - (bitPos + L₁.length * (10 * w))) / (10 * w)
      by_cases hlt : q2 < L₂.length
      · have hlt12 : L₁.length + q2 < (L₁ ++ L₂).length := by rw [List.length_append]; omega
        have hle : L₁.length ≤ L₁.length + q2 := Nat.le_add_right _ _
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt12,
          List.getElem?_eq_getElem hlt, List.getElem_append_right hle]
      · have hge12 : (L₁ ++ L₂).length ≤ L₁.length + q2 := by rw [List.length_append]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge12, List.getElem?_eq_none (by omega : L₂.length ≤ q2)]
    unfold emitListMem
    rw [dif_pos h2, dif_pos h12]
    by_cases h9 : (a - (bitPos + L₁.length * (10 * w))) % (10 * w) < 9 * w
    · rw [dif_pos h9, dif_pos (by rw [hmod]; exact h9)]
      simp only [hgetD, hmod]
    · have h9' : ¬ (a - bitPos) % (10 * w) < 9 * w := by rw [hmod]; exact h9
      simp only [dif_neg h9, dif_neg h9', dif_neg hnot1]
  · by_cases h1 : bitPos ≤ a ∧ a < bitPos + L₁.length * (10 * w)
    · have h12 : bitPos ≤ a ∧ a < bitPos + (L₁ ++ L₂).length * (10 * w) := by rw [hlen]; omega
      have hk : (a - bitPos) / (10 * w) < L₁.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hgetD : (L₁ ++ L₂).getD ((a - bitPos) / (10 * w)) (fun _ => 0) =
          L₁.getD ((a - bitPos) / (10 * w)) (fun _ => 0) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_append]; omega : (a - bitPos) / (10 * w) < (L₁ ++ L₂).length),
          List.getElem?_eq_getElem hk, List.getElem_append_left hk]
      unfold emitListMem
      rw [dif_neg h2, dif_pos h1, dif_pos h12]
      by_cases h9 : (a - bitPos) % (10 * w) < 9 * w
      · rw [dif_pos h9, dif_pos h9, hgetD]
      · rw [dif_neg h9, dif_neg h9]
    · have hnot12 : ¬ (bitPos ≤ a ∧ a < bitPos + (L₁ ++ L₂).length * (10 * w)) := by rw [hlen]; omega
      unfold emitListMem
      rw [dif_neg h2, dif_neg h1, dif_neg hnot12]

private lemma emitListMem_congr {w : ℕ} {bitPos a : ℕ} {L : List (Fin 10 → BitVec w)} {m₁ m₂ : ℕ → BitVec w}
    (hm : m₁ a = m₂ a) : emitListMem bitPos L m₁ a = emitListMem bitPos L m₂ a := by
  unfold emitListMem; split_ifs <;> simp [hm]

/-- Wrapper calling opaque `emitPktProg` and expressing its memory update via `emitListMem bitPos [pkt]`. -/
private lemma emitPkt_step {w : ℕ} (hw : 4 ≤ w)
    {emitPktProg : ℕ → RAMProgram}
    (hEPSpec : ∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
      progAt prog pc₀ (emitPktProg pc₀) →
      memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
        st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
        st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
        ∀ (pkt : Fin 10 → BitVec w),
          (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
          ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
            DetExec prog steps st
              { st with
                pc := pc₀ + 43
                regs := regs'
                mem := fun a =>
                  if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                  else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                  else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                    let d := a - bitPos
                    if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                    then BitVec.ofNat w 1 else 0
                  else st.mem a })
    {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ}
    (hAt : progAt prog pc₀ (emitPktProg pc₀))
    (hDisj : memBound + 19 ≤ SBase) (hBP : SBase + 32 ≤ bitPos)
    (hBPLt : bitPos + 10 * w < 2 ^ w) (hCurLt : curPkts + 1 < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pc₀) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmWm1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hmBP : st.mem (SBase + 12) = BitVec.ofNat w bitPos)
    (hmCur : st.mem (SBase + 10) = BitVec.ofNat w curPkts)
    (pkt : Fin 10 → BitVec w) (hmPkt : ∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) :
    ∃ steps regs' m', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 10) = BitVec.ofNat w (curPkts + 1) ∧
      m' (SBase + 12) = BitVec.ofNat w (bitPos + 10 * w) ∧
      (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → m' a = emitListMem bitPos [pkt] st.mem a) ∧
      DetExec prog steps st { st with pc := pc₀ + 43, regs := regs', mem := m' } := by
  obtain ⟨steps, regs', hst, hr7', d⟩ :=
    hEPSpec hAt hDisj hBP hBPLt hCurLt st hpc hh hr7 hmB hmW hmWm1 hmBP hmCur pkt hmPkt
  refine ⟨steps, regs', _, hst, hr7', by simp, by simp, ?_, d⟩
  intro a h10 h12
  rw [emitListMem_singleton (by omega) bitPos pkt st.mem]
  simp [h10, h12]

/-- Reusable spec for `phase4EmitSimpleHead ++ emitPktProg ++ jmp` (used for both Aux Type 3 and Int Type 6!). -/
private lemma phase4EmitSimple_spec {w : ℕ} (hw : 4 ≤ w)
    {emitPktProg : ℕ → RAMProgram}
    (_hEPLen : ∀ pc, (emitPktProg pc).length = 43)
    (hEPSpec : ∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
      progAt prog pc₀ (emitPktProg pc₀) →
      memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
        st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
        st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
        ∀ (pkt : Fin 10 → BitVec w),
          (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
          ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
            DetExec prog steps st
              { st with
                pc := pc₀ + 43
                regs := regs'
                mem := fun a =>
                  if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                  else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                  else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                    let d := a - bitPos
                    if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                    then BitVec.ofNat w 1 else 0
                  else st.mem a })
    {prog : RAMProgram} {pcLoop pcExit SBase memBound arrBase n tag c curPkts bitPos : ℕ}
    (vals : Fin n → ℕ)
    (hAtH : progAt prog pcLoop (phase4EmitSimpleHead pcLoop pcExit))
    (hAtEP : progAt prog (pcLoop + 29) (emitPktProg (pcLoop + 29)))
    (hAtJ : progAt prog (pcLoop + 72) (jmp pcLoop))
    (hDisj : memBound + 19 ≤ SBase) (hArrEnd : arrBase + n ≤ memBound)
    (hBP : SBase + 32 ≤ bitPos) (hBPLt : bitPos + n * (10 * w) < 2 ^ w)
    (hCurLt : curPkts + n < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmWm1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hmArr : ∀ i : Fin n, st.mem (arrBase + i.1) = BitVec.ofNat w (vals i))
    (r0 : Fin 8 → BitVec w) (m0 : ℕ → BitVec w)
    (hr0_7 : r0 7 = BitVec.ofNat w SBase)
    (hm0_10 : m0 (SBase + 10) = BitVec.ofNat w curPkts)
    (hm0_12 : m0 (SBase + 12) = BitVec.ofNat w bitPos)
    (hm0_16 : m0 (SBase + 16) = BitVec.ofNat w 0)
    (hm0_17 : m0 (SBase + 17) = BitVec.ofNat w n)
    (hm0_20 : m0 (SBase + 20) = BitVec.ofNat w arrBase)
    (hm0_23 : m0 (SBase + 23) = BitVec.ofNat w tag)
    (hm0_24 : m0 (SBase + 24) = BitVec.ofNat w c)
    (hm0_27 : m0 (SBase + 27) = BitVec.ofNat w 0)
    (hm0_28 : m0 (SBase + 28) = BitVec.ofNat w 0)
    (hm0_29 : m0 (SBase + 29) = BitVec.ofNat w 0)
    (hm0_30 : m0 (SBase + 30) = BitVec.ofNat w 0)
    (hm0_31 : m0 (SBase + 31) = BitVec.ofNat w 0)
    (hm0_pres : ∀ a, a < SBase → m0 a = st.mem a)
    (hm0_B : m0 SBase = BitVec.ofNat w memBound) :
    let L : List (Fin 10 → BitVec w) := List.ofFn fun i : Fin n => mkPkt w tag c i.1 (vals i) 0 0 0 0 0
    ∃ steps r' m',
      steps ≤ (150 * w + 32) * n + 10 ∧
      r' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 10) = BitVec.ofNat w (curPkts + n) ∧
      m' (SBase + 12) = BitVec.ofNat w (bitPos + n * (10 * w)) ∧
      m' (SBase + 20) = BitVec.ofNat w (arrBase + n) ∧
      m' (SBase + 21) = m0 (SBase + 21) ∧
      m' (SBase + 24) = BitVec.ofNat w c ∧
      m' (SBase + 27) = BitVec.ofNat w 0 ∧
      m' (SBase + 28) = BitVec.ofNat w 0 ∧
      m' (SBase + 29) = BitVec.ofNat w 0 ∧
      m' (SBase + 30) = BitVec.ofNat w 0 ∧
      m' (SBase + 31) = BitVec.ofNat w 0 ∧
      (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m' a = emitListMem bitPos L m0 a) ∧
      DetExec prog steps { st with pc := pcLoop, regs := r0, mem := m0 }
        { st with pc := pcExit, regs := r', mem := m' } := by
  dsimp only
  have hSBase : SBase + 32 < 2 ^ w := by omega
  obtain ⟨hH0, h⟩ := progAt_peel hAtH (by rfl : (loadVar 0 16).length = 3)
  obtain ⟨hH3, h⟩ := progAt_peel h (by rfl : (loadVar 1 17).length = 3)
  obtain ⟨hH6, h⟩ := progAt_cons_peel h
  obtain ⟨hH7, h⟩ := progAt_peel h (by rfl : (jmp pcExit).length = 3)
  obtain ⟨hH10, h⟩ := progAt_peel h (by rfl : (storeVar 25 0).length = 3)
  obtain ⟨hH13, h⟩ := progAt_cons_peel h; obtain ⟨hH14, h⟩ := progAt_cons_peel h
  obtain ⟨hH15, h⟩ := progAt_peel h (by rfl : (storeVar 16 0).length = 3)
  obtain ⟨hH18, h⟩ := progAt_peel h (by rfl : (loadVar 2 20).length = 3)
  obtain ⟨hH21, h⟩ := progAt_cons_peel h; obtain ⟨hH22, h⟩ := progAt_cons_peel h
  obtain ⟨hH23, hH26⟩ := progAt_peel h (by rfl : (storeVar 20 2).length = 3)
  have hLoop : ∀ (rem idx : ℕ) (hidx : idx + rem = n)
      (r : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      r 7 = BitVec.ofNat w SBase →
      m (SBase + 10) = BitVec.ofNat w (curPkts + idx) →
      m (SBase + 12) = BitVec.ofNat w (bitPos + idx * (10 * w)) →
      m (SBase + 16) = BitVec.ofNat w idx →
      m (SBase + 17) = BitVec.ofNat w n →
      m (SBase + 20) = BitVec.ofNat w (arrBase + idx) →
      m (SBase + 23) = BitVec.ofNat w tag →
      m (SBase + 24) = BitVec.ofNat w c →
      m (SBase + 27) = BitVec.ofNat w 0 →
      m (SBase + 28) = BitVec.ofNat w 0 →
      m (SBase + 29) = BitVec.ofNat w 0 →
      m (SBase + 30) = BitVec.ofNat w 0 →
      m (SBase + 31) = BitVec.ofNat w 0 →
      (∀ a, a < SBase → m a = st.mem a) →
      m SBase = BitVec.ofNat w memBound →
      let Lrem : List (Fin 10 → BitVec w) := List.ofFn fun k : Fin rem =>
        mkPkt w tag c (idx + k.1) (vals ⟨idx + k.1, by omega⟩) 0 0 0 0 0
      ∃ steps r' m',
        steps ≤ (150 * w + 32) * rem + 10 ∧
        r' 7 = BitVec.ofNat w SBase ∧
        m' (SBase + 10) = BitVec.ofNat w (curPkts + n) ∧
        m' (SBase + 12) = BitVec.ofNat w (bitPos + n * (10 * w)) ∧
        m' (SBase + 20) = BitVec.ofNat w (arrBase + n) ∧
        m' (SBase + 21) = m (SBase + 21) ∧
        m' (SBase + 24) = BitVec.ofNat w c ∧
        m' (SBase + 27) = BitVec.ofNat w 0 ∧
        m' (SBase + 28) = BitVec.ofNat w 0 ∧
        m' (SBase + 29) = BitVec.ofNat w 0 ∧
        m' (SBase + 30) = BitVec.ofNat w 0 ∧
        m' (SBase + 31) = BitVec.ofNat w 0 ∧
        (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a →
          m' a = emitListMem (bitPos + idx * (10 * w)) Lrem m a) ∧
        DetExec prog steps { st with pc := pcLoop, regs := r, mem := m }
          { st with pc := pcExit, regs := r', mem := m' } := by
    intro rem
    induction rem with
    | zero =>
      intro idx hidx r m hr7m hm10 hm12 hm16 hm17 hm20 hm23 hm24 hm27 hm28 hm29 hm30 hm31 hpres hmBm
      have hiN : idx = n := by omega
      dsimp only
      have d0 := detExec_loadVar (by decide) (by decide) hH0 { st with pc := pcLoop, regs := r, mem := m } rfl hh hr7m (by omega)
      set s1 := { st with pc := pcLoop + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 16))) 0 (m (SBase + 16)), mem := m }
      have d1 := detExec_loadVar (by decide) (by decide) hH3 s1 rfl hh (by simpa [s1] using hr7m) (by omega)
      set s2 := { s1 with pc := pcLoop + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 17))) 1 (s1.mem (SBase + 17)) }
      have d2 := detExec_branchLt_false (st := s2) hh hH6 (by simp [s2, s1, hm16, hm17, hiN, bv_toNat_ofNat_lt (by omega : n < 2 ^ w)])
      have d3 := detExec_jmp (by omega) hH7 { s2 with pc := pcLoop + 7 } rfl hh
      refine ⟨10, Function.update (Function.update s2.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), m,
        by omega, by simp [s2, s1, hr7m], by rw [hm10, hiN], by rw [hm12, hiN], by rw [hm20, hiN], rfl,
        hm24, hm27, hm28, hm29, hm30, hm31, fun a _ _ _ => by simp [emitListMem_nil], ((d0.trans d1).trans d2).trans d3⟩
    | succ rem ih =>
      intro idx hidx r m hr7m hm10 hm12 hm16 hm17 hm20 hm23 hm24 hm27 hm28 hm29 hm30 hm31 hpres hmBm
      dsimp only
      have hilt : idx < n := by omega
      let ixf : Fin n := ⟨idx, hilt⟩
      let pkt := mkPkt w tag c idx (vals ixf) 0 0 0 0 0
      -- Body (26 steps): `pcLoop → pcLoop + 29`
      set m1 := fun a =>
        if a = SBase + 25 then BitVec.ofNat w idx
        else if a = SBase + 16 then BitVec.ofNat w (idx + 1)
        else if a = SBase + 20 then BitVec.ofNat w (arrBase + idx + 1)
        else if a = SBase + 26 then BitVec.ofNat w (vals ixf)
        else m a
      have hBody : ∃ rB, rB 7 = BitVec.ofNat w SBase ∧
          DetExec prog 26 { st with pc := pcLoop, regs := r, mem := m } { st with pc := pcLoop + 29, regs := rB, mem := m1 } := by
        have hA : ∃ rA, rA 5 = BitVec.ofNat w 1 ∧ rA 7 = BitVec.ofNat w SBase ∧
            DetExec prog 15 { st with pc := pcLoop, regs := r, mem := m }
              { st with
                pc := pcLoop + 18
                regs := rA
                mem := Function.update (Function.update m (SBase + 25) (BitVec.ofNat w idx)) (SBase + 16) (BitVec.ofNat w (idx + 1)) } := by
          have d0 := detExec_loadVar (by decide) (by decide) hH0 { st with pc := pcLoop, regs := r, mem := m } rfl hh hr7m (by omega)
          set s1 := { st with pc := pcLoop + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 16))) 0 (m (SBase + 16)), mem := m }
          have d1 := detExec_loadVar (by decide) (by decide) hH3 s1 rfl hh (by simpa [s1] using hr7m) (by omega)
          set s2 := { s1 with pc := pcLoop + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 17))) 1 (s1.mem (SBase + 17)) }
          have d2 : DetExec prog 1 s2 { s2 with pc := pcLoop + 10 } :=
            detExec_branchLt_true hh hH6 (by simp [s2, s1, hm16, hm17, bv_toNat_ofNat_lt (by omega : idx < 2 ^ w), bv_toNat_ofNat_lt (by omega : n < 2 ^ w), hilt])
          have d3 := detExec_storeVar (by decide) hH10 { s2 with pc := pcLoop + 10 } rfl hh (by simpa [s2, s1] using hr7m) (by omega)
          set s4 := { s2 with pc := pcLoop + 13, regs := Function.update s2.regs 6 (BitVec.ofNat w (SBase + 25)), mem := Function.update m (SBase + 25) (s2.regs 0) }
          have hs4r0 : s4.regs 0 = BitVec.ofNat w idx := by simp [s4, s2, s1, hm16]
          have d4 := detExec_loadImm (st := s4) hh hH13
          set s5 := { s4 with pc := pcLoop + 14, regs := Function.update s4.regs 5 (BitVec.ofNat w 1) }
          have d5 := detExec_add (st := s5) hh hH14
          set s6 := { s5 with pc := pcLoop + 15, regs := Function.update s5.regs 0 (s5.regs 0 + s5.regs 5) }
          have hs6r0 : s6.regs 0 = BitVec.ofNat w (idx + 1) := by simp [s6, s5, hs4r0, bv_ofNat_add]
          have d6 := detExec_storeVar (by decide) hH15 s6 rfl hh (by simpa [s6, s5, s4, s2, s1] using hr7m) (by omega)
          refine ⟨Function.update s6.regs 6 (BitVec.ofNat w (SBase + 16)), by simp [s6, s5], by simp [s6, s5, s4, s2, s1, hr7m], ?_⟩
          have dall := (((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6
          have hs2r0 : s2.regs 0 = BitVec.ofNat w idx := by simp [s2, s1, hm16]
          have heq : { s6 with pc := pcLoop + 18, regs := Function.update s6.regs 6 (BitVec.ofNat w (SBase + 16)), mem := Function.update s6.mem (SBase + 16) (s6.regs 0) } =
              { st with
                pc := pcLoop + 18
                regs := Function.update s6.regs 6 (BitVec.ofNat w (SBase + 16))
                mem := Function.update (Function.update m (SBase + 25) (BitVec.ofNat w idx)) (SBase + 16) (BitVec.ofNat w (idx + 1)) } := by
            cases st; dsimp only; rw [hs6r0]; dsimp only [s6, s5, s4]; rw [hs2r0]
          exact heq ▸ dall
        obtain ⟨rA, hrA5, hrA7, dA⟩ := hA
        set mA := Function.update (Function.update m (SBase + 25) (BitVec.ofNat w idx)) (SBase + 16) (BitVec.ofNat w (idx + 1))
        have d7 := detExec_loadVar (by decide) (by decide) hH18 { st with pc := pcLoop + 18, regs := rA, mem := mA } rfl hh hrA7 (by omega)
        set s8 := { st with pc := pcLoop + 21, regs := Function.update (Function.update rA 6 (BitVec.ofNat w (SBase + 20))) 2 (mA (SBase + 20)), mem := mA }
        have hs8r2 : s8.regs 2 = BitVec.ofNat w (arrBase + idx) := by simp [s8, mA, hm20]
        have d8 := detExec_loadMem (st := s8) hh hH21
        set s9 := { s8 with pc := pcLoop + 22, regs := Function.update s8.regs 3 (s8.mem (s8.regs 2).toNat) }
        have hs9r3 : s9.regs 3 = BitVec.ofNat w (vals ixf) := by
          dsimp only [s9]; rw [Function.update_self, hs8r2, bv_toNat_ofNat_lt (by omega : arrBase + idx < 2 ^ w)]
          change mA (arrBase + idx) = BitVec.ofNat w (vals ixf)
          simp only [mA, Function.update_of_ne (by omega : arrBase + idx ≠ SBase + 16),
            Function.update_of_ne (by omega : arrBase + idx ≠ SBase + 25)]
          rw [hpres (arrBase + idx) (by omega)]; exact hmArr ixf
        have d9 := detExec_add (st := s9) hh hH22
        set s10 := { s9 with pc := pcLoop + 23, regs := Function.update s9.regs 2 (s9.regs 2 + s9.regs 5) }
        have hs10r2 : s10.regs 2 = BitVec.ofNat w (arrBase + idx + 1) := by
          have h2' : s9.regs 2 = BitVec.ofNat w (arrBase + idx) := by simp [s9, hs8r2]
          have h5' : s9.regs 5 = BitVec.ofNat w 1 := by simp [s9, s8, hrA5]
          dsimp only [s10]; rw [Function.update_self, h2', h5', bv_ofNat_add]
        have d10 := detExec_storeVar (by decide) hH23 s10 rfl hh (by simpa [s10, s9, s8] using hrA7) (by omega)
        set s11 := { s10 with pc := pcLoop + 26, regs := Function.update s10.regs 6 (BitVec.ofNat w (SBase + 20)), mem := Function.update mA (SBase + 20) (s10.regs 2) }
        have d11 := detExec_storeVar (by decide) hH26 s11 rfl hh (by simpa [s11, s10, s9, s8] using hrA7) (by omega)
        have hm1Eq : Function.update s11.mem (SBase + 26) (s11.regs 3) = m1 := by
          have hs11r3 : s11.regs 3 = BitVec.ofNat w (vals ixf) := by simp [s11, s10, hs9r3]
          funext a
          by_cases h26 : a = SBase + 26
          · subst h26; simp [hs11r3, m1]
          · by_cases h20 : a = SBase + 20
            · subst h20; simp [s11, hs10r2, m1]
            · by_cases h16 : a = SBase + 16
              · subst h16; simp [s11, mA, m1]
              · by_cases h25 : a = SBase + 25
                · subst h25; simp [s11, mA, m1]
                · simp [s11, mA, m1, h26, h20, h16, h25]
        refine ⟨Function.update s11.regs 6 (BitVec.ofNat w (SBase + 26)), by simp [s11, s10, s9, s8, hrA7], ?_⟩
        have dB := (((d7.trans d8).trans d9).trans d10).trans d11
        rw [hm1Eq] at dB
        exact dA.trans dB
      obtain ⟨rB, hrB7, dBody⟩ := hBody
      have hm1Pkt : ∀ f : Fin 9, m1 (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩ := fun f => by
        fin_cases f <;> simp [m1, pkt, mkPkt, hm23, hm24, hm27, hm28, hm29, hm30, hm31]
      obtain ⟨kEP, rEP, m2, hkEP, hrEP7, hm2_10, hm2_12, hm2_eq, dEP⟩ :=
        emitPkt_step hw hEPSpec (SBase := SBase) (memBound := memBound)
          (bitPos := bitPos + idx * (10 * w)) (curPkts := curPkts + idx) hAtEP hDisj (by omega) (by
          have : idx * (10 * w) + 10 * w ≤ n * (10 * w) := by
            have : (idx + 1) * (10 * w) ≤ n * (10 * w) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at this; exact this
          omega) (by omega)
          { st with pc := pcLoop + 29, regs := rB, mem := m1 } rfl hh hrB7
          (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hmBm)
          (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hpres (memBound + 7) (by omega)]; exact hmW)
          (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hpres (memBound + 18) (by omega)]; exact hmWm1)
          (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hm12)
          (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hm10) pkt hm1Pkt
      have dJmp := detExec_jmp (by omega) hAtJ { st with pc := pcLoop + 72, regs := rEP, mem := m2 } rfl hh
      have hm2_lt : ∀ a, a < SBase + 32 → a ≠ SBase + 10 → a ≠ SBase + 12 → m2 a = m1 a := fun a ha h10 h12 => by
        rw [hm2_eq a h10 h12, emitListMem_outside (by omega)]
      have hBPnext : bitPos + idx * (10 * w) + 10 * w = bitPos + (idx + 1) * (10 * w) := by ring
      obtain ⟨kRem, rF, mF, hkRem, hrF7, hmF10, hmF12, hmF20, hmF21, hmF24, hmF27, hmF28, hmF29, hmF30, hmF31, hmF_eq, dRem⟩ :=
        ih (idx + 1) (by omega) (Function.update (Function.update rEP 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)) m2
          (by simp [hrEP7]) (by rw [hm2_10, show curPkts + idx + 1 = curPkts + (idx + 1) by omega]) (by rw [hm2_12, hBPnext])
          (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1])
          (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hm17])
          (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, show arrBase + (idx + 1) = arrBase + idx + 1 by omega])
          (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hm23])
          (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hm24])
          (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hm27])
          (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hm28])
          (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hm29])
          (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hm30])
          (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hm31])
          (fun a ha => by rw [hm2_lt a (by omega) (by omega) (by omega)]; simp [m1, show a ≠ SBase + 25 by omega, show a ≠ SBase + 16 by omega, show a ≠ SBase + 20 by omega, show a ≠ SBase + 26 by omega, hpres a ha])
          (by rw [hm2_lt SBase (by omega) (by omega) (by omega)]; simp [m1, hmBm])
      have hListEq : (List.ofFn fun k : Fin (rem + 1) => mkPkt w tag c (idx + k.1) (vals ⟨idx + k.1, by omega⟩) 0 0 0 0 0) =
          [pkt] ++ (List.ofFn fun k : Fin rem => mkPkt w tag c (idx + 1 + k.1) (vals ⟨idx + 1 + k.1, by omega⟩) 0 0 0 0 0) := by
        rw [List.ofFn_succ]; simp only [List.singleton_append, pkt, ixf, Fin.val_succ]
        congr 1; congr 1; funext k
        have heq : idx + (k.1 + 1) = idx + 1 + k.1 := by omega
        simp only [heq]
      refine ⟨26 + kEP + 3 + kRem, rF, mF, by
          have : (150 * w + 32) * (rem + 1) = (150 * w + 32) * rem + (150 * w + 32) := by ring
          omega,
        hrF7, hmF10, hmF12, hmF20,
        by rw [hmF21, hm2_lt (SBase + 21) (by omega) (by omega) (by omega)]; simp [m1],
        hmF24, hmF27, hmF28, hmF29, hmF30, hmF31, ?_,
        ((dBody.trans dEP).trans dJmp).trans dRem⟩
      intro a h10 h12 hnt
      rw [hmF_eq a h10 h12 hnt, hListEq, ← emitListMem_append (by omega)]
      simp only [List.length_singleton, one_mul, hBPnext]
      refine emitListMem_congr ?_
      rw [hm2_eq a h10 h12]
      refine emitListMem_congr ?_
      simp [m1, show a ≠ SBase + 25 by intro h; exact hnt (by simp [isCellTemp, h]),
        show a ≠ SBase + 16 by intro h; exact hnt (by simp [isCellTemp, h]),
        show a ≠ SBase + 20 by intro h; exact hnt (by simp [isCellTemp, h]),
        show a ≠ SBase + 26 by intro h; exact hnt (by simp [isCellTemp, h])]
  obtain ⟨steps, r', m', hst, hr7', hm10', hm12', hm20', hm21', hm24', hm27', hm28', hm29', hm30', hm31', hmEq, dAll⟩ :=
    hLoop n 0 (by omega) r0 m0 hr0_7 (by simpa using hm0_10) (by simpa using hm0_12)
      hm0_16 hm0_17 (by simpa using hm0_20) hm0_23 hm0_24 hm0_27 hm0_28 hm0_29 hm0_30 hm0_31 hm0_pres hm0_B
  exact ⟨steps, r', m', hst, hr7', hm10', hm12', hm20', hm21', hm24', hm27', hm28', hm29', hm30', hm31',
    fun a h10 h12 hnt => by simpa using hmEq a h10 h12 hnt, dAll⟩

/-- `phase4EmitAux` (`pcEAux .. pcEInt - 1`, len `113`): emits all `nA` Type-3 Aux packets. -/
private lemma phase4EmitAux_spec {w : ℕ} (hw : 4 ≤ w)
    {emitPktProg : ℕ → RAMProgram}
    (hEPLen : ∀ pc, (emitPktProg pc).length = 43)
    (hEPSpec : ∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
      progAt prog pc₀ (emitPktProg pc₀) →
      memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
        st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
        st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
        ∀ (pkt : Fin 10 → BitVec w),
          (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
          ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
            DetExec prog steps st
              { st with
                pc := pc₀ + 43
                regs := regs'
                mem := fun a =>
                  if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                  else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                  else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                    let d := a - bitPos
                    if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                    then BitVec.ofNat w 1 else 0
                  else st.mem a })
    {prog : RAMProgram} {pcEAux pcEInt SBase memBound cp auxBase nA c curPkts bitPos : ℕ}
    (auxType : Fin nA → ℕ)
    (hAt : progAt prog pcEAux (phase4EmitAux emitPktProg pcEAux pcEInt))
    (hDisj : memBound + 19 ≤ SBase) (hCpEnd : cp + 4 ≤ memBound) (hAuxEnd : auxBase + nA ≤ memBound)
    (hBP : SBase + 32 ≤ bitPos) (hBPLt : bitPos + nA * (10 * w) < 2 ^ w) (hCurLt : curPkts + nA < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmWm1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hmNA : st.mem (cp + 1) = BitVec.ofNat w nA)
    (hmAux : ∀ a : Fin nA, st.mem (auxBase + a.1) = BitVec.ofNat w (auxType a))
    (r0 : Fin 8 → BitVec w) (m0 : ℕ → BitVec w)
    (hr0_7 : r0 7 = BitVec.ofNat w SBase)
    (hm0_10 : m0 (SBase + 10) = BitVec.ofNat w curPkts)
    (hm0_12 : m0 (SBase + 12) = BitVec.ofNat w bitPos)
    (hm0_13 : m0 (SBase + 13) = BitVec.ofNat w c)
    (hm0_14 : m0 (SBase + 14) = BitVec.ofNat w cp)
    (hm0_20 : m0 (SBase + 20) = BitVec.ofNat w auxBase)
    (hm0_pres : ∀ a, a < SBase → m0 a = st.mem a)
    (hm0_B : m0 SBase = BitVec.ofNat w memBound) :
    let L : List (Fin 10 → BitVec w) := List.ofFn fun a : Fin nA => mkPkt w 3 c a.1 (auxType a) 0 0 0 0 0
    ∃ steps r' m',
      steps ≤ (150 * w + 32) * nA + 48 ∧
      r' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 10) = BitVec.ofNat w (curPkts + nA) ∧
      m' (SBase + 12) = BitVec.ofNat w (bitPos + nA * (10 * w)) ∧
      m' (SBase + 20) = BitVec.ofNat w (auxBase + nA) ∧
      m' (SBase + 24) = BitVec.ofNat w c ∧
      m' (SBase + 27) = BitVec.ofNat w 0 ∧
      m' (SBase + 28) = BitVec.ofNat w 0 ∧
      m' (SBase + 29) = BitVec.ofNat w 0 ∧
      m' (SBase + 30) = BitVec.ofNat w 0 ∧
      m' (SBase + 31) = BitVec.ofNat w 0 ∧
      (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m' a = emitListMem bitPos L m0 a) ∧
      DetExec prog steps { st with pc := pcEAux, regs := r0, mem := m0 }
        { st with pc := pcEInt, regs := r', mem := m' } := by
  dsimp only
  have hSBase : SBase + 32 < 2 ^ w := by omega
  obtain ⟨hAtInit, h⟩ := progAt_peel hAt phase4EmitAuxInit_len
  obtain ⟨hAtH, h⟩ := progAt_peel h (phase4EmitSimpleHead_len _ _)
  obtain ⟨hAtEP, hAtJ⟩ := progAt_peel h (hEPLen _)
  -- Init (`38` steps): sets `limit := nA`, `a := 0`, `pkt[0] := 3`, `pkt[1] := c`, `pkt[4..8] := 0`
  set m1 := fun a =>
    if a = SBase + 17 then BitVec.ofNat w nA
    else if a = SBase + 16 ∨ a = SBase + 27 ∨ a = SBase + 28 ∨ a = SBase + 29 ∨ a = SBase + 30 ∨ a = SBase + 31 then BitVec.ofNat w 0
    else if a = SBase + 23 then BitVec.ofNat w 3
    else if a = SBase + 24 then BitVec.ofNat w c
    else m0 a
  have hInit : ∃ r1, r1 7 = BitVec.ofNat w SBase ∧
      DetExec prog 38 { st with pc := pcEAux, regs := r0, mem := m0 } { st with pc := pcEAux + 38, regs := r1, mem := m1 } := by
    obtain ⟨h0, h⟩ := progAt_peel hAtInit (by rfl : (loadVar 0 14).length = 3)
    obtain ⟨h3, h⟩ := progAt_cons_peel h; obtain ⟨h4, h⟩ := progAt_cons_peel h; obtain ⟨h5, h⟩ := progAt_cons_peel h
    obtain ⟨h6, h⟩ := progAt_peel h (by rfl : (storeVar 17 1).length = 3)
    obtain ⟨h9, h⟩ := progAt_cons_peel h
    obtain ⟨h10, h⟩ := progAt_peel h (by rfl : (storeVar 16 0).length = 3)
    obtain ⟨h13, h⟩ := progAt_peel h (by rfl : (storeVar 27 0).length = 3)
    obtain ⟨h16, h⟩ := progAt_peel h (by rfl : (storeVar 28 0).length = 3)
    obtain ⟨h19, h⟩ := progAt_peel h (by rfl : (storeVar 29 0).length = 3)
    obtain ⟨h22, h⟩ := progAt_peel h (by rfl : (storeVar 30 0).length = 3)
    obtain ⟨h25, h⟩ := progAt_peel h (by rfl : (storeVar 31 0).length = 3)
    obtain ⟨h28, h⟩ := progAt_cons_peel h
    obtain ⟨h29, h⟩ := progAt_peel h (by rfl : (storeVar 23 0).length = 3)
    obtain ⟨h32, h35⟩ := progAt_peel h (by rfl : (loadVar 0 13).length = 3)
    -- Sub-chunk A (10 steps): `SBase + 17 := nA`, `r0 := 0`
    set mA := Function.update m0 (SBase + 17) (BitVec.ofNat w nA)
    have hA : ∃ rA, rA 0 = BitVec.ofNat w 0 ∧ rA 7 = BitVec.ofNat w SBase ∧
        DetExec prog 10 { st with pc := pcEAux, regs := r0, mem := m0 } { st with pc := pcEAux + 10, regs := rA, mem := mA } := by
      have d0 := detExec_loadVar (by decide) (by decide) h0 { st with pc := pcEAux, regs := r0, mem := m0 } rfl hh hr0_7 (by omega)
      set s1 := { st with pc := pcEAux + 3, regs := Function.update (Function.update r0 6 (BitVec.ofNat w (SBase + 14))) 0 (m0 (SBase + 14)), mem := m0 }
      have hs1r0 : s1.regs 0 = BitVec.ofNat w cp := by simp [s1, hm0_14]
      have d1 := detExec_loadImm (st := s1) hh h3
      set s2 := { s1 with pc := pcEAux + 4, regs := Function.update s1.regs 5 (BitVec.ofNat w 1) }
      have d2 := detExec_add (st := s2) hh h4
      set s3 := { s2 with pc := pcEAux + 5, regs := Function.update s2.regs 0 (s2.regs 0 + s2.regs 5) }
      have hs3r0 : s3.regs 0 = BitVec.ofNat w (cp + 1) := by simp [s3, s2, hs1r0, bv_ofNat_add]
      have d3 := detExec_loadMem (st := s3) hh h5
      set s4 := { s3 with pc := pcEAux + 6, regs := Function.update s3.regs 1 (s3.mem (s3.regs 0).toNat) }
      have hs4r1 : s4.regs 1 = BitVec.ofNat w nA := by
        dsimp only [s4]; rw [Function.update_self, hs3r0, bv_toNat_ofNat_lt (by omega : cp + 1 < 2 ^ w)]
        change m0 (cp + 1) = BitVec.ofNat w nA; rw [hm0_pres (cp + 1) (by omega), hmNA]
      have d4 := detExec_storeVar (by decide) h6 s4 rfl hh (by simpa [s4, s3, s2, s1] using hr0_7) (by omega)
      set s5 := { s4 with pc := pcEAux + 9, regs := Function.update s4.regs 6 (BitVec.ofNat w (SBase + 17)), mem := Function.update m0 (SBase + 17) (s4.regs 1) }
      have d5 := detExec_loadImm (st := s5) hh h9
      refine ⟨Function.update s5.regs 0 (BitVec.ofNat w 0), by simp, by simp [s5, s4, s3, s2, s1, hr0_7], ?_⟩
      have dall := ((((d0.trans d1).trans d2).trans d3).trans d4).trans d5
      have heq : { s5 with pc := pcEAux + 10, regs := Function.update s5.regs 0 (BitVec.ofNat w 0) } =
          { st with pc := pcEAux + 10, regs := Function.update s5.regs 0 (BitVec.ofNat w 0), mem := mA } := by
        cases st; dsimp only [s5, mA]; rw [hs4r1]
      exact heq ▸ dall
    obtain ⟨rA, hrA0, hrA7, dA⟩ := hA
    -- Sub-chunk B (18 steps): store 0 into 16, 27, 28, 29, 30, 31
    have d10 := detExec_storeVar (by decide) h10 { st with pc := pcEAux + 10, regs := rA, mem := mA } rfl hh hrA7 (by omega)
    set s11 := { st with pc := pcEAux + 13, regs := Function.update rA 6 (BitVec.ofNat w (SBase + 16)), mem := Function.update mA (SBase + 16) (rA 0) }
    have d11 := detExec_storeVar (by decide) h13 s11 rfl hh (by simpa [s11] using hrA7) (by omega)
    set s12 := { s11 with pc := pcEAux + 16, regs := Function.update s11.regs 6 (BitVec.ofNat w (SBase + 27)), mem := Function.update s11.mem (SBase + 27) (s11.regs 0) }
    have d12 := detExec_storeVar (by decide) h16 s12 rfl hh (by simpa [s12, s11] using hrA7) (by omega)
    set s13 := { s12 with pc := pcEAux + 19, regs := Function.update s12.regs 6 (BitVec.ofNat w (SBase + 28)), mem := Function.update s12.mem (SBase + 28) (s12.regs 0) }
    have d13 := detExec_storeVar (by decide) h19 s13 rfl hh (by simpa [s13, s12, s11] using hrA7) (by omega)
    set s14 := { s13 with pc := pcEAux + 22, regs := Function.update s13.regs 6 (BitVec.ofNat w (SBase + 29)), mem := Function.update s13.mem (SBase + 29) (s13.regs 0) }
    have d14 := detExec_storeVar (by decide) h22 s14 rfl hh (by simpa [s14, s13, s12, s11] using hrA7) (by omega)
    set s15 := { s14 with pc := pcEAux + 25, regs := Function.update s14.regs 6 (BitVec.ofNat w (SBase + 30)), mem := Function.update s14.mem (SBase + 30) (s14.regs 0) }
    have d15 := detExec_storeVar (by decide) h25 s15 rfl hh (by simpa [s15, s14, s13, s12, s11] using hrA7) (by omega)
    set s16 := { s15 with pc := pcEAux + 28, regs := Function.update s15.regs 6 (BitVec.ofNat w (SBase + 31)), mem := Function.update s15.mem (SBase + 31) (s15.regs 0) }
    -- Sub-chunk C (10 steps): `pkt[0] := 3`, `pkt[1] := c`
    have d16 := detExec_loadImm (st := s16) hh h28
    set s17 := { s16 with pc := pcEAux + 29, regs := Function.update s16.regs 0 (BitVec.ofNat w 3) }
    have d17 := detExec_storeVar (by decide) h29 s17 rfl hh (by simpa [s17, s16, s15, s14, s13, s12, s11] using hrA7) (by omega)
    set s18 := { s17 with pc := pcEAux + 32, regs := Function.update s17.regs 6 (BitVec.ofNat w (SBase + 23)), mem := Function.update s17.mem (SBase + 23) (s17.regs 0) }
    have d18 := detExec_loadVar (by decide) (by decide) h32 s18 rfl hh (by simpa [s18, s17, s16, s15, s14, s13, s12, s11] using hrA7) (by omega)
    set s19 := { s18 with pc := pcEAux + 35, regs := Function.update (Function.update s18.regs 6 (BitVec.ofNat w (SBase + 13))) 0 (s18.mem (SBase + 13)) }
    have hs19r0 : s19.regs 0 = BitVec.ofNat w c := by simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, mA, hm0_13]
    have d19 := detExec_storeVar (by decide) h35 s19 rfl hh (by simpa [s19, s18, s17, s16, s15, s14, s13, s12, s11] using hrA7) (by omega)
    have hm1Eq : Function.update s19.mem (SBase + 24) (s19.regs 0) = m1 := by
      funext a
      by_cases h24 : a = SBase + 24
      · subst h24; simp [hs19r0, m1]
      · by_cases h23 : a = SBase + 23
        · subst h23; simp [s19, s18, s17, m1]
        · by_cases h31 : a = SBase + 31
          · subst h31; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, hrA0, m1]
          · by_cases h30 : a = SBase + 30
            · subst h30; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, hrA0, m1]
            · by_cases h29 : a = SBase + 29
              · subst h29; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, hrA0, m1]
              · by_cases h28 : a = SBase + 28
                · subst h28; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, hrA0, m1]
                · by_cases h27 : a = SBase + 27
                  · subst h27; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, hrA0, m1]
                  · by_cases h16 : a = SBase + 16
                    · subst h16; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, hrA0, m1]
                    · by_cases h17 : a = SBase + 17
                      · subst h17; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, mA, m1]
                      · simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, mA, m1, h24, h23, h31, h30, h29, h28, h27, h16, h17]
    refine ⟨Function.update s19.regs 6 (BitVec.ofNat w (SBase + 24)), by simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, hrA7], ?_⟩
    have dBC := (((((((((d10.trans d11).trans d12).trans d13).trans d14).trans d15).trans d16).trans d17).trans d18).trans d19)
    rw [hm1Eq] at dBC; exact dA.trans dBC
  obtain ⟨r1, hr1_7, dInit⟩ := hInit
  obtain ⟨kL, r', m', hkL, hr7', hm10', hm12', hm20', _, hm24', hm27', hm28', hm29', hm30', hm31', hmEq, dLoop⟩ :=
    phase4EmitSimple_spec hw hEPLen hEPSpec (tag := 3) (c := c) auxType hAtH hAtEP hAtJ hDisj hAuxEnd hBP hBPLt hCurLt
      st hh hmB hmW hmWm1 hmAux r1 m1 hr1_7 (by simp [m1, hm0_10]) (by simp [m1, hm0_12])
      (by simp [m1]) (by simp [m1]) (by simp [m1, hm0_20]) (by simp [m1]) (by simp [m1])
      (by simp [m1]) (by simp [m1]) (by simp [m1]) (by simp [m1]) (by simp [m1])
      (fun a ha => by simp [m1, show a ≠ SBase + 17 by omega, show a ≠ SBase + 16 by omega,
        show a ≠ SBase + 27 by omega, show a ≠ SBase + 28 by omega, show a ≠ SBase + 29 by omega,
        show a ≠ SBase + 30 by omega, show a ≠ SBase + 31 by omega, show a ≠ SBase + 23 by omega,
        show a ≠ SBase + 24 by omega, hm0_pres a ha]) (by simp [m1, hm0_B])
  refine ⟨38 + kL, r', m', by omega, hr7', hm10', hm12', hm20', hm24', hm27', hm28', hm29', hm30', hm31', ?_, dInit.trans dLoop⟩
  intro a h10 h12 hnt
  rw [hmEq a h10 h12 hnt]
  refine emitListMem_congr ?_
  simp [m1, show a ≠ SBase + 17 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 16 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 27 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 28 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 29 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 30 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 31 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 23 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 24 by intro h; exact hnt (by simp [isCellTemp, h])]

/-- `phase4EmitInt` (`pcEInt .. pcEAtt - 1`, len `98`): saves `intWBase` into `SBase + 21` and emits all `nI` Type-6 Int packets. -/
private lemma phase4EmitInt_spec {w : ℕ} (hw : 4 ≤ w)
    {emitPktProg : ℕ → RAMProgram}
    (hEPLen : ∀ pc, (emitPktProg pc).length = 43)
    (hEPSpec : ∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
      progAt prog pc₀ (emitPktProg pc₀) →
      memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
        st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
        st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
        ∀ (pkt : Fin 10 → BitVec w),
          (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
          ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
            DetExec prog steps st
              { st with
                pc := pc₀ + 43
                regs := regs'
                mem := fun a =>
                  if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                  else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                  else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                    let d := a - bitPos
                    if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                    then BitVec.ofNat w 1 else 0
                  else st.mem a })
    {prog : RAMProgram} {pcEInt pcEAtt SBase memBound cp intWBase nI c curPkts bitPos : ℕ}
    (intW : Fin nI → ℕ)
    (hAt : progAt prog pcEInt (phase4EmitInt emitPktProg pcEInt pcEAtt))
    (hDisj : memBound + 19 ≤ SBase) (hCpEnd : cp + 4 ≤ memBound) (hIntEnd : intWBase + nI ≤ memBound)
    (hBP : SBase + 32 ≤ bitPos) (hBPLt : bitPos + nI * (10 * w) < 2 ^ w) (hCurLt : curPkts + nI < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmWm1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hmNI : st.mem (cp + 2) = BitVec.ofNat w nI)
    (hmInt : ∀ b : Fin nI, st.mem (intWBase + b.1) = BitVec.ofNat w (intW b))
    (r0 : Fin 8 → BitVec w) (m0 : ℕ → BitVec w)
    (hr0_7 : r0 7 = BitVec.ofNat w SBase)
    (hm0_10 : m0 (SBase + 10) = BitVec.ofNat w curPkts)
    (hm0_12 : m0 (SBase + 12) = BitVec.ofNat w bitPos)
    (hm0_14 : m0 (SBase + 14) = BitVec.ofNat w cp)
    (hm0_20 : m0 (SBase + 20) = BitVec.ofNat w intWBase)
    (hm0_24 : m0 (SBase + 24) = BitVec.ofNat w c)
    (hm0_27 : m0 (SBase + 27) = BitVec.ofNat w 0)
    (hm0_28 : m0 (SBase + 28) = BitVec.ofNat w 0)
    (hm0_29 : m0 (SBase + 29) = BitVec.ofNat w 0)
    (hm0_30 : m0 (SBase + 30) = BitVec.ofNat w 0)
    (hm0_31 : m0 (SBase + 31) = BitVec.ofNat w 0)
    (hm0_pres : ∀ a, a < SBase → m0 a = st.mem a)
    (hm0_B : m0 SBase = BitVec.ofNat w memBound) :
    let L : List (Fin 10 → BitVec w) := List.ofFn fun b : Fin nI => mkPkt w 6 c b.1 (intW b) 0 0 0 0 0
    ∃ steps r' m',
      steps ≤ (150 * w + 32) * nI + 33 ∧
      r' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 10) = BitVec.ofNat w (curPkts + nI) ∧
      m' (SBase + 12) = BitVec.ofNat w (bitPos + nI * (10 * w)) ∧
      m' (SBase + 20) = BitVec.ofNat w (intWBase + nI) ∧
      m' (SBase + 21) = BitVec.ofNat w intWBase ∧
      m' (SBase + 24) = BitVec.ofNat w c ∧
      (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m' a = emitListMem bitPos L m0 a) ∧
      DetExec prog steps { st with pc := pcEInt, regs := r0, mem := m0 }
        { st with pc := pcEAtt, regs := r', mem := m' } := by
  dsimp only
  have hSBase : SBase + 32 < 2 ^ w := by omega
  obtain ⟨hAtInit, h⟩ := progAt_peel hAt phase4EmitIntInit_len
  obtain ⟨hAtH, h⟩ := progAt_peel h (phase4EmitSimpleHead_len _ _)
  obtain ⟨hAtEP, hAtJ⟩ := progAt_peel h (hEPLen _)
  -- Init (`23` steps): `SBase + 21 := intWBase`, `SBase + 17 := nI`, `SBase + 16 := 0`, `SBase + 23 := 6`
  set m1 := fun a =>
    if a = SBase + 21 then BitVec.ofNat w intWBase
    else if a = SBase + 17 then BitVec.ofNat w nI
    else if a = SBase + 16 then BitVec.ofNat w 0
    else if a = SBase + 23 then BitVec.ofNat w 6
    else m0 a
  have hInit : ∃ r1, r1 7 = BitVec.ofNat w SBase ∧
      DetExec prog 23 { st with pc := pcEInt, regs := r0, mem := m0 } { st with pc := pcEInt + 23, regs := r1, mem := m1 } := by
    obtain ⟨h0, h⟩ := progAt_peel hAtInit (by rfl : (loadVar 0 20).length = 3)
    obtain ⟨h3, h⟩ := progAt_peel h (by rfl : (storeVar 21 0).length = 3)
    obtain ⟨h6, h⟩ := progAt_peel h (by rfl : (loadVar 0 14).length = 3)
    obtain ⟨h9, h⟩ := progAt_cons_peel h; obtain ⟨h10, h⟩ := progAt_cons_peel h; obtain ⟨h11, h⟩ := progAt_cons_peel h
    obtain ⟨h12, h⟩ := progAt_peel h (by rfl : (storeVar 17 1).length = 3)
    obtain ⟨h15, h⟩ := progAt_cons_peel h
    obtain ⟨h16, h⟩ := progAt_peel h (by rfl : (storeVar 16 0).length = 3)
    obtain ⟨h19, h20⟩ := progAt_cons_peel h
    set mA := Function.update m0 (SBase + 21) (BitVec.ofNat w intWBase)
    have hA : ∃ rA, rA 7 = BitVec.ofNat w SBase ∧
        DetExec prog 6 { st with pc := pcEInt, regs := r0, mem := m0 } { st with pc := pcEInt + 6, regs := rA, mem := mA } := by
      have d0 := detExec_loadVar (by decide) (by decide) h0 { st with pc := pcEInt, regs := r0, mem := m0 } rfl hh hr0_7 (by omega)
      set s1 := { st with pc := pcEInt + 3, regs := Function.update (Function.update r0 6 (BitVec.ofNat w (SBase + 20))) 0 (m0 (SBase + 20)), mem := m0 }
      have hs1r0 : s1.regs 0 = BitVec.ofNat w intWBase := by simp [s1, hm0_20]
      have d1 := detExec_storeVar (by decide) h3 s1 rfl hh (by simpa [s1] using hr0_7) (by omega)
      refine ⟨Function.update s1.regs 6 (BitVec.ofNat w (SBase + 21)), by simp [s1, hr0_7], ?_⟩
      have heq : { s1 with pc := pcEInt + 6, regs := Function.update s1.regs 6 (BitVec.ofNat w (SBase + 21)), mem := Function.update s1.mem (SBase + 21) (s1.regs 0) } =
          { st with pc := pcEInt + 6, regs := Function.update s1.regs 6 (BitVec.ofNat w (SBase + 21)), mem := mA } := by
        cases st; dsimp only; rw [hs1r0]
      exact heq ▸ (d0.trans d1)
    obtain ⟨rA, hrA7, dA⟩ := hA
    have d2 := detExec_loadVar (by decide) (by decide) h6 { st with pc := pcEInt + 6, regs := rA, mem := mA } rfl hh hrA7 (by omega)
    set s3 := { st with pc := pcEInt + 9, regs := Function.update (Function.update rA 6 (BitVec.ofNat w (SBase + 14))) 0 (mA (SBase + 14)), mem := mA }
    have hs3r0 : s3.regs 0 = BitVec.ofNat w cp := by simp [s3, mA, hm0_14]
    have d3 := detExec_loadImm (st := s3) hh h9
    set s4 := { s3 with pc := pcEInt + 10, regs := Function.update s3.regs 5 (BitVec.ofNat w 2) }
    have d4 := detExec_add (st := s4) hh h10
    set s5 := { s4 with pc := pcEInt + 11, regs := Function.update s4.regs 0 (s4.regs 0 + s4.regs 5) }
    have hs5r0 : s5.regs 0 = BitVec.ofNat w (cp + 2) := by simp [s5, s4, hs3r0, bv_ofNat_add]
    have d5 := detExec_loadMem (st := s5) hh h11
    set s6 := { s5 with pc := pcEInt + 12, regs := Function.update s5.regs 1 (s5.mem (s5.regs 0).toNat) }
    have hs6r1 : s6.regs 1 = BitVec.ofNat w nI := by
      dsimp only [s6]; rw [Function.update_self, hs5r0, bv_toNat_ofNat_lt (by omega : cp + 2 < 2 ^ w)]
      change mA (cp + 2) = BitVec.ofNat w nI
      rw [show mA (cp + 2) = m0 (cp + 2) from Function.update_of_ne (by omega) _ _, hm0_pres (cp + 2) (by omega), hmNI]
    have d6 := detExec_storeVar (by decide) h12 s6 rfl hh (by simpa [s6, s5, s4, s3] using hrA7) (by omega)
    set s7 := { s6 with pc := pcEInt + 15, regs := Function.update s6.regs 6 (BitVec.ofNat w (SBase + 17)), mem := Function.update mA (SBase + 17) (s6.regs 1) }
    have d7 := detExec_loadImm (st := s7) hh h15
    set s8 := { s7 with pc := pcEInt + 16, regs := Function.update s7.regs 0 (BitVec.ofNat w 0) }
    have d8 := detExec_storeVar (by decide) h16 s8 rfl hh (by simpa [s8, s7, s6, s5, s4, s3] using hrA7) (by omega)
    set s9 := { s8 with pc := pcEInt + 19, regs := Function.update s8.regs 6 (BitVec.ofNat w (SBase + 16)), mem := Function.update s8.mem (SBase + 16) (s8.regs 0) }
    have d9 := detExec_loadImm (st := s9) hh h19
    set s10 := { s9 with pc := pcEInt + 20, regs := Function.update s9.regs 0 (BitVec.ofNat w 6) }
    have d10 := detExec_storeVar (by decide) h20 s10 rfl hh (by simpa [s10, s9, s8, s7, s6, s5, s4, s3] using hrA7) (by omega)
    have hm1Eq : Function.update s10.mem (SBase + 23) (s10.regs 0) = m1 := by
      funext a
      by_cases h23 : a = SBase + 23
      · subst h23; simp [s10, m1]
      · by_cases h16 : a = SBase + 16
        · subst h16; simp [s10, s9, s8, m1]
        · by_cases h17 : a = SBase + 17
          · subst h17; simp [s10, s9, s8, s7, hs6r1, m1]
          · by_cases h21 : a = SBase + 21
            · subst h21; simp [s10, s9, s8, s7, mA, m1]
            · simp [s10, s9, s8, s7, mA, m1, h23, h16, h17, h21]
    refine ⟨Function.update s10.regs 6 (BitVec.ofNat w (SBase + 23)), by simp [s10, s9, s8, s7, s6, s5, s4, s3, hrA7], ?_⟩
    have dB := ((((((((d2.trans d3).trans d4).trans d5).trans d6).trans d7).trans d8).trans d9).trans d10)
    rw [hm1Eq] at dB; exact dA.trans dB
  obtain ⟨r1, hr1_7, dInit⟩ := hInit
  obtain ⟨kL, r', m', hkL, hr7', hm10', hm12', hm20', hm21', hm24', _, _, _, _, _, hmEq, dLoop⟩ :=
    phase4EmitSimple_spec hw hEPLen hEPSpec (tag := 6) (c := c) intW hAtH hAtEP hAtJ hDisj hIntEnd hBP hBPLt hCurLt
      st hh hmB hmW hmWm1 hmInt r1 m1 hr1_7 (by simp [m1, hm0_10]) (by simp [m1, hm0_12])
      (by simp [m1]) (by simp [m1]) (by simp [m1, hm0_20]) (by simp [m1]) (by simp [m1, hm0_24])
      (by simp [m1, hm0_27]) (by simp [m1, hm0_28]) (by simp [m1, hm0_29]) (by simp [m1, hm0_30]) (by simp [m1, hm0_31])
      (fun a ha => by simp [m1, show a ≠ SBase + 21 by omega, show a ≠ SBase + 17 by omega,
        show a ≠ SBase + 16 by omega, show a ≠ SBase + 23 by omega, hm0_pres a ha]) (by simp [m1, hm0_B])
  refine ⟨23 + kL, r', m', by omega, hr7', hm10', hm12', hm20', by rw [hm21']; simp [m1], hm24', ?_, dInit.trans dLoop⟩
  intro a h10 h12 hnt
  rw [hmEq a h10 h12 hnt]
  refine emitListMem_congr ?_
  simp [m1, show a ≠ SBase + 21 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 17 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 16 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 23 by intro h; exact hnt (by simp [isCellTemp, h])]

/-- Inner Type-2 loop (`pcO2 + 40`, exits to `pcEO`) emitting `rem` data words from `D_orig`. -/
private lemma phase4EmitOrigT2_spec {w : ℕ} (hw : 4 ≤ w)
    {emitPktProg : ℕ → RAMProgram}
    (hEPSpec : ∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
      progAt prog pc₀ (emitPktProg pc₀) →
      memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
        st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
        st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
        ∀ (pkt : Fin 10 → BitVec w),
          (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
          ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
            DetExec prog steps st
              { st with
                pc := pc₀ + 43
                regs := regs'
                mem := fun a =>
                  if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                  else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                  else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                    let d := a - bitPos
                    if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                    then BitVec.ofNat w 1 else 0
                  else st.mem a })
    {prog : RAMProgram} {pcEO SBase memBound R R_D : ℕ} (hRDR : R_D ≤ R)
    (D_orig : ℕ → BitVec w)
    (hAtB1 : progAt prog (pcEO + 120) (phase4EmitOrigB1 pcEO (pcEO + 120)))
    (hAtEP2 : progAt prog (pcEO + 199) (emitPktProg (pcEO + 199)))
    (hAtJ2 : progAt prog (pcEO + 242) (jmp (pcEO + 160)))
    (hDisj : memBound + 19 ≤ SBase) (hMemRD : memBound + R_D ≤ SBase)
    (st : RAMState w) (hh : st.halted = false)
    (hmRD : st.mem (memBound + 0) = BitVec.ofNat w R_D)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmWm1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hmD : ∀ a, a < R_D → st.mem (memBound + a) = D_orig a)
    (hDZero : ∀ a, R_D ≤ a → D_orig a = 0) :
    ∀ (rem baseAddr curP bp : ℕ), baseAddr + rem < 2 ^ w →
      SBase + 32 ≤ bp → bp + rem * (10 * w) < 2 ^ w → curP + rem < 2 ^ w →
      ∀ (r : Fin 8 → BitVec w) (m : ℕ → BitVec w),
        r 7 = BitVec.ofNat w SBase →
        m (SBase + 10) = BitVec.ofNat w curP →
        m (SBase + 12) = BitVec.ofNat w bp →
        m (SBase + 18) = BitVec.ofNat w rem →
        m (SBase + 22) = BitVec.ofNat w baseAddr →
        m (SBase + 23) = BitVec.ofNat w 2 →
        (∀ k : Fin 7, m (SBase + 24 + k.1) = BitVec.ofNat w 0) →
        (∀ a, a < SBase → m a = st.mem a) →
        m SBase = BitVec.ofNat w memBound →
        let Lt2 : List (Fin 10 → BitVec w) := List.ofFn fun row : Fin rem =>
          mkPkt w 2 0 0 0 0 0 0 0 (if baseAddr + row.1 < R then D_orig (baseAddr + row.1) else 0)
        ∃ steps r' m',
          steps ≤ (150 * w + 39) * rem + 8 ∧
          r' 7 = BitVec.ofNat w SBase ∧
          m' (SBase + 10) = BitVec.ofNat w (curP + rem) ∧
          m' (SBase + 12) = BitVec.ofNat w (bp + rem * (10 * w)) ∧
          m' (SBase + 16) = m (SBase + 16) ∧
          m' (SBase + 17) = m (SBase + 17) ∧
          m' (SBase + 20) = m (SBase + 20) ∧
          (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m' a = emitListMem bp Lt2 m a) ∧
          DetExec prog steps { st with pc := pcEO + 160, regs := r, mem := m }
            { st with pc := pcEO, regs := r', mem := m' } := by
  set pcO2 := pcEO + 120
  obtain ⟨_, h⟩ := progAt_peel hAtB1 (by rfl : (loadVar 0 28).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp pcEO).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 23 0).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 24 1).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 25 1).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 26 1).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 27 1).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 28 1).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 29 1).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 30 1).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadTape 0 5).length = 4)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 18 0).length = 3)
  obtain ⟨hB40, h⟩ := progAt_peel h (by rfl : (loadVar 0 18).length = 3)
  obtain ⟨hB43, h⟩ := progAt_cons_peel h; obtain ⟨hB44, h⟩ := progAt_cons_peel h
  obtain ⟨hB45, h⟩ := progAt_peel h (by rfl : (jmp pcEO).length = 3)
  obtain ⟨hB48, h⟩ := progAt_cons_peel h; obtain ⟨hB49, h⟩ := progAt_cons_peel h
  obtain ⟨hB50, h⟩ := progAt_peel h (by rfl : (storeVar 18 0).length = 3)
  obtain ⟨hB53, h⟩ := progAt_peel h (by rfl : (loadVar 2 22).length = 3)
  obtain ⟨hB56, h⟩ := progAt_cons_peel h
  obtain ⟨hB57, h⟩ := progAt_peel h (by rfl : (storeVar 22 3).length = 3)
  obtain ⟨hB60, h⟩ := progAt_peel h (by rfl : (storeVar 31 1).length = 3)
  obtain ⟨hB63, h⟩ := progAt_peel h (by rfl : (loadTape 3 0).length = 4)
  obtain ⟨hB67, h⟩ := progAt_cons_peel h
  obtain ⟨hB68, h⟩ := progAt_peel h (by rfl : (jmp (pcO2 + 79)).length = 3)
  obtain ⟨hB71, h⟩ := progAt_peel h (by rfl : (loadVar 3 0).length = 3)
  obtain ⟨hB74, h⟩ := progAt_cons_peel h; obtain ⟨hB75, hB76⟩ := progAt_cons_peel h
  intro rem
  induction rem with
  | zero =>
    intro baseAddr curP bp _ hBPge hBPLt' _ r m hr7m hm10 hm12 hm18 _ _ _ _ _
    dsimp only
    have d0 := detExec_loadVar (by decide) (by decide) hB40 { st with pc := pcO2 + 40, regs := r, mem := m } rfl hh hr7m (by omega)
    set s1 := { st with pc := pcO2 + 43, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 18))) 0 (m (SBase + 18)), mem := m }
    have d1 := detExec_loadImm (st := s1) hh hB43
    set s2 := { s1 with pc := pcO2 + 44, regs := Function.update s1.regs 1 (BitVec.ofNat w 0) }
    have d2 := detExec_branchLt_false (st := s2) hh hB44 (by simp [s2, s1, hm18])
    have d3 := detExec_jmp (by omega) hB45 { s2 with pc := pcO2 + 45 } rfl hh
    refine ⟨8, Function.update (Function.update s2.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), m,
      by omega, by simp [s2, s1, hr7m], by simpa using hm10, by simpa using hm12, rfl, rfl, rfl,
      fun a _ _ _ => by simp [emitListMem_nil], ((d0.trans d1).trans d2).trans d3⟩
  | succ rem ih =>
    intro baseAddr curP bp hAddrLt hBPge hBPLt' hCurLt' r m hr7m hm10 hm12 hm18 hm22 hm23 hm2430 hpres hmBm
    dsimp only
    have hDvalEq : (if baseAddr < R_D then D_orig baseAddr else 0) = (if baseAddr < R then D_orig baseAddr else 0) := by
      by_cases h1 : baseAddr < R_D
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1]; split_ifs
        · exact (hDZero baseAddr (by omega)).symm
        · rfl
    let wordVal : BitVec w := if baseAddr < R then D_orig baseAddr else 0
    let pkt := mkPkt w 2 0 0 0 0 0 0 0 wordVal
    set m1 := fun a =>
      if a = SBase + 18 then BitVec.ofNat w rem
      else if a = SBase + 22 then BitVec.ofNat w (baseAddr + 1)
      else if a = SBase + 31 then wordVal
      else m a
    have hBody : ∃ kB rB, kB ≤ 36 ∧ rB 7 = BitVec.ofNat w SBase ∧
        DetExec prog kB { st with pc := pcO2 + 40, regs := r, mem := m } { st with pc := pcO2 + 79, regs := rB, mem := m1 } := by
      set mA := fun a =>
        if a = SBase + 18 then BitVec.ofNat w rem
        else if a = SBase + 22 then BitVec.ofNat w (baseAddr + 1)
        else if a = SBase + 31 then BitVec.ofNat w 0
        else m a
      have hA : ∃ rA, rA 2 = BitVec.ofNat w baseAddr ∧ rA 3 = BitVec.ofNat w R_D ∧ rA 7 = BitVec.ofNat w SBase ∧
          DetExec prog 24 { st with pc := pcO2 + 40, regs := r, mem := m } { st with pc := pcO2 + 67, regs := rA, mem := mA } := by
        set mA1 := Function.update m (SBase + 18) (BitVec.ofNat w rem)
        have hA1 : ∃ r1, r1 1 = BitVec.ofNat w 0 ∧ r1 5 = BitVec.ofNat w 1 ∧ r1 7 = BitVec.ofNat w SBase ∧
            DetExec prog 10 { st with pc := pcO2 + 40, regs := r, mem := m } { st with pc := pcO2 + 53, regs := r1, mem := mA1 } := by
          have d0 := detExec_loadVar (by decide) (by decide) hB40 { st with pc := pcO2 + 40, regs := r, mem := m } rfl hh hr7m (by omega)
          set s1 := { st with pc := pcO2 + 43, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 18))) 0 (m (SBase + 18)), mem := m }
          have d1 := detExec_loadImm (st := s1) hh hB43
          set s2 := { s1 with pc := pcO2 + 44, regs := Function.update s1.regs 1 (BitVec.ofNat w 0) }
          have d2 : DetExec prog 1 s2 { s2 with pc := pcO2 + 48 } :=
            detExec_branchLt_true hh hB44 (by simp [s2, s1, hm18, bv_toNat_ofNat_lt (by omega : rem + 1 < 2 ^ w)])
          have d3 := detExec_loadImm (st := { s2 with pc := pcO2 + 48 }) hh hB48
          set s4 := { s2 with pc := pcO2 + 49, regs := Function.update s2.regs 5 (BitVec.ofNat w 1) }
          have d4 := detExec_sub (st := s4) hh hB49
          set s5 := { s4 with pc := pcO2 + 50, regs := Function.update s4.regs 0 (s4.regs 0 - s4.regs 5) }
          have hs5r0 : s5.regs 0 = BitVec.ofNat w rem := by
            have h0' : s4.regs 0 = BitVec.ofNat w (rem + 1) := by simp [s4, s2, s1, hm18]
            dsimp only [s5]; rw [Function.update_self, h0']; simp [s4]
            exact bv_ofNat_sub (by omega) (by omega)
          have d5 := detExec_storeVar (by decide) hB50 s5 rfl hh (by simpa [s5, s4, s2, s1] using hr7m) (by omega)
          refine ⟨Function.update s5.regs 6 (BitVec.ofNat w (SBase + 18)), by simp [s5, s4, s2], by simp [s5, s4], by simp [s5, s4, s2, s1, hr7m], ?_⟩
          have dall := ((((d0.trans d1).trans d2).trans d3).trans d4).trans d5
          have heq : { s5 with pc := pcO2 + 53, regs := Function.update s5.regs 6 (BitVec.ofNat w (SBase + 18)), mem := Function.update s5.mem (SBase + 18) (s5.regs 0) } =
              { st with pc := pcO2 + 53, regs := Function.update s5.regs 6 (BitVec.ofNat w (SBase + 18)), mem := mA1 } := by
            cases st; dsimp only; rw [hs5r0]
          exact heq ▸ dall
        obtain ⟨r1, hr1_1, hr1_5, hr1_7, dA1⟩ := hA1
        have d6 := detExec_loadVar (by decide) (by decide) hB53 { st with pc := pcO2 + 53, regs := r1, mem := mA1 } rfl hh hr1_7 (by omega)
        set s7 := { st with pc := pcO2 + 56, regs := Function.update (Function.update r1 6 (BitVec.ofNat w (SBase + 22))) 2 (mA1 (SBase + 22)), mem := mA1 }
        have hs7r2 : s7.regs 2 = BitVec.ofNat w baseAddr := by simp [s7, mA1, hm22]
        have d7 := detExec_add (st := s7) hh hB56
        set s8 := { s7 with pc := pcO2 + 57, regs := Function.update s7.regs 3 (s7.regs 2 + s7.regs 5) }
        have hs8r3 : s8.regs 3 = BitVec.ofNat w (baseAddr + 1) := by
          have h5' : s7.regs 5 = BitVec.ofNat w 1 := by simp [s7, hr1_5]
          dsimp only [s8]; rw [Function.update_self, hs7r2, h5', bv_ofNat_add]
        have d8 := detExec_storeVar (by decide) hB57 s8 rfl hh (by simpa [s8, s7] using hr1_7) (by omega)
        set s9 := { s8 with pc := pcO2 + 60, regs := Function.update s8.regs 6 (BitVec.ofNat w (SBase + 22)), mem := Function.update mA1 (SBase + 22) (s8.regs 3) }
        have d9 := detExec_storeVar (by decide) hB60 s9 rfl hh (by simpa [s9, s8, s7] using hr1_7) (by omega)
        set s10 := { s9 with pc := pcO2 + 63, regs := Function.update s9.regs 6 (BitVec.ofNat w (SBase + 31)), mem := Function.update s9.mem (SBase + 31) (s9.regs 1) }
        have hm10Eq : s10.mem = mA := by
          funext a
          by_cases h31 : a = SBase + 31
          · subst h31; simp [s10, s9, s8, s7, hr1_1, mA]
          · by_cases h22 : a = SBase + 22
            · subst h22; simp [s10, s9, hs8r3, mA]
            · by_cases h18 : a = SBase + 18
              · subst h18; simp [s10, s9, mA1, mA]
              · simp [s10, s9, mA1, mA, h31, h22, h18]
        have d10 := detExec_loadTape (SBase := SBase) (memBound := memBound) (by decide) (by decide) hB63 s10 rfl hh (by simpa [s10, s9, s8, s7] using hr1_7) (by omega)
          (by rw [hm10Eq]; dsimp only [mA]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hmBm) (by omega)
        refine ⟨Function.update (Function.update s10.regs 6 (BitVec.ofNat w (memBound + 0))) 3 (s10.mem (memBound + 0)),
          by simp [s10, s9, s8, hs7r2],
          by rw [Function.update_self, hm10Eq]; dsimp only [mA]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hpres (memBound + 0) (by omega)]; exact hmRD,
          by simp [s10, s9, s8, s7, hr1_7], ?_⟩
        have dA2 := (((d6.trans d7).trans d8).trans d9).trans d10
        have hseq : { s10 with pc := pcO2 + 67, regs := Function.update (Function.update s10.regs 6 (BitVec.ofNat w (memBound + 0))) 3 (s10.mem (memBound + 0)) } =
            { st with pc := pcO2 + 67, regs := Function.update (Function.update s10.regs 6 (BitVec.ofNat w (memBound + 0))) 3 (s10.mem (memBound + 0)), mem := mA } := by
          cases st; dsimp only; rw [hm10Eq]
        exact dA1.trans (hseq ▸ dA2)
      obtain ⟨rA, hrA2, hrA3, hrA7, dA⟩ := hA
      by_cases hlt : baseAddr < R_D
      · have d11 : DetExec prog 1 { st with pc := pcO2 + 67, regs := rA, mem := mA } { st with pc := pcO2 + 71, regs := rA, mem := mA } :=
          detExec_branchLt_true hh hB67 (by dsimp only; rw [hrA2, hrA3, bv_toNat_ofNat_lt (by omega : baseAddr < 2 ^ w), bv_toNat_ofNat_lt (by omega : R_D < 2 ^ w)]; exact hlt)
        have d12 := detExec_loadVar (by decide) (by decide) hB71 { st with pc := pcO2 + 71, regs := rA, mem := mA } rfl hh hrA7 (by omega)
        set s13 := { st with pc := pcO2 + 74, regs := Function.update (Function.update rA 6 (BitVec.ofNat w (SBase + 0))) 3 (mA (SBase + 0)), mem := mA }
        have hs13r3 : s13.regs 3 = BitVec.ofNat w memBound := by simp [s13, mA, hmBm]
        have d13 := detExec_add (st := s13) hh hB74
        set s14 := { s13 with pc := pcO2 + 75, regs := Function.update s13.regs 3 (s13.regs 3 + s13.regs 2) }
        have hs14r3 : s14.regs 3 = BitVec.ofNat w (memBound + baseAddr) := by
          have h2' : s13.regs 2 = BitVec.ofNat w baseAddr := by simp [s13, hrA2]
          dsimp only [s14]; rw [Function.update_self, hs13r3, h2', bv_ofNat_add]
        have d14 := detExec_loadMem (st := s14) hh hB75
        set s15 := { s14 with pc := pcO2 + 76, regs := Function.update s14.regs 0 (s14.mem (s14.regs 3).toNat) }
        have hs15r0 : s15.regs 0 = wordVal := by
          dsimp only [s15]; rw [Function.update_self, hs14r3, bv_toNat_ofNat_lt (by omega : memBound + baseAddr < 2 ^ w)]
          change mA (memBound + baseAddr) = wordVal
          simp only [mA, show memBound + baseAddr ≠ SBase + 18 by omega, show memBound + baseAddr ≠ SBase + 22 by omega,
            show memBound + baseAddr ≠ SBase + 31 by omega, ↓reduceIte]
          rw [hpres (memBound + baseAddr) (by omega), hmD baseAddr hlt]
          simp [wordVal, ← hDvalEq, hlt]
        have d15 := detExec_storeVar (by decide) hB76 s15 rfl hh (by simpa [s15, s14, s13] using hrA7) (by omega)
        have hm1Eq : Function.update mA (SBase + 31) (s15.regs 0) = m1 := by
          funext a; by_cases h31 : a = SBase + 31
          · subst h31; simp [hs15r0, m1]
          · simp [mA, m1, h31]
        refine ⟨24 + 9, Function.update s15.regs 6 (BitVec.ofNat w (SBase + 31)), by omega, by simp [s15, s14, s13, hrA7], ?_⟩
        have dB := (((d11.trans d12).trans d13).trans d14).trans d15
        have hseq : { s15 with pc := pcO2 + 79, regs := Function.update s15.regs 6 (BitVec.ofNat w (SBase + 31)), mem := Function.update mA (SBase + 31) (s15.regs 0) } =
            { st with pc := pcO2 + 79, regs := Function.update s15.regs 6 (BitVec.ofNat w (SBase + 31)), mem := m1 } := by
          cases st; dsimp only [s15, s14, s13]; rw [hm1Eq]
        exact dA.trans (hseq ▸ dB)
      · have d11 := detExec_branchLt_false (st := { st with pc := pcO2 + 67, regs := rA, mem := mA }) hh hB67
          (by dsimp only; rw [hrA2, hrA3, bv_toNat_ofNat_lt (by omega : baseAddr < 2 ^ w), bv_toNat_ofNat_lt (by omega : R_D < 2 ^ w)]; exact hlt)
        have d12 := detExec_jmp (by omega) hB68 { st with pc := pcO2 + 68, regs := rA, mem := mA } rfl hh
        have hm1Eq : mA = m1 := by
          have hw0 : wordVal = 0 := by simp [wordVal, ← hDvalEq, hlt]
          funext a; simp [mA, m1, hw0]
        refine ⟨24 + 4, Function.update (Function.update rA 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), by omega, by simp [hrA7], ?_⟩
        rw [← hm1Eq]; exact (dA.trans d11).trans d12
    obtain ⟨kB, rB, hkB, hrB7, dBody⟩ := hBody
    have hm1Pkt : ∀ f : Fin 9, m1 (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩ := fun f => by
      fin_cases f
      · simp [m1, pkt, mkPkt, hm23]
      · simpa [m1, pkt, mkPkt] using hm2430 ⟨0, by omega⟩
      · simpa [m1, pkt, mkPkt] using hm2430 ⟨1, by omega⟩
      · simpa [m1, pkt, mkPkt] using hm2430 ⟨2, by omega⟩
      · simpa [m1, pkt, mkPkt] using hm2430 ⟨3, by omega⟩
      · simpa [m1, pkt, mkPkt] using hm2430 ⟨4, by omega⟩
      · simpa [m1, pkt, mkPkt] using hm2430 ⟨5, by omega⟩
      · simpa [m1, pkt, mkPkt] using hm2430 ⟨6, by omega⟩
      · simp [m1, pkt, mkPkt]
    obtain ⟨kEP, rEP, m2, hkEP, hrEP7, hm2_10, hm2_12, hm2_eq, dEP⟩ :=
      emitPkt_step hw hEPSpec (SBase := SBase) (memBound := memBound) (bitPos := bp) (curPkts := curP) hAtEP2 hDisj hBPge (by
        have : 10 * w ≤ (rem + 1) * (10 * w) := Nat.le_mul_of_pos_left _ (by omega)
        omega) (by omega)
        { st with pc := pcO2 + 79, regs := rB, mem := m1 } rfl hh hrB7
        (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hmBm)
        (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hpres (memBound + 7) (by omega)]; exact hmW)
        (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hpres (memBound + 18) (by omega)]; exact hmWm1)
        (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hm12)
        (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hm10) pkt hm1Pkt
    have dJmp := detExec_jmp (by omega) hAtJ2 { st with pc := pcO2 + 122, regs := rEP, mem := m2 } rfl hh
    have hm2_lt : ∀ a, a < SBase + 32 → a ≠ SBase + 10 → a ≠ SBase + 12 → m2 a = m1 a := fun a ha h10 h12 => by
      rw [hm2_eq a h10 h12, emitListMem_outside (by omega)]
    obtain ⟨kRem, rF, mF, hkRem, hrF7, hmF10, hmF12, hmF16, hmF17, hmF20, hmF_eq, dRem⟩ :=
      ih (baseAddr + 1) (curP + 1) (bp + 10 * w) (by omega) (by omega)
        (by have hmul : (rem + 1) * (10 * w) = 10 * w + rem * (10 * w) := by ring
            omega) (by omega)
        (Function.update (Function.update rEP 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)) m2
        (by simp [hrEP7]) hm2_10 hm2_12
        (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1])
        (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1])
        (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hm23])
        (fun k => by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, show SBase + 24 + k.1 ≠ SBase + 18 by omega, show SBase + 24 + k.1 ≠ SBase + 22 by omega, show SBase + 24 + k.1 ≠ SBase + 31 by omega, hm2430 k])
        (fun a ha => by rw [hm2_lt a (by omega) (by omega) (by omega)]; simp [m1, show a ≠ SBase + 18 by omega, show a ≠ SBase + 22 by omega, show a ≠ SBase + 31 by omega, hpres a ha])
        (by rw [hm2_lt SBase (by omega) (by omega) (by omega)]; simp [m1, hmBm])
    have hListEq : (List.ofFn fun row : Fin (rem + 1) =>
          mkPkt w 2 0 0 0 0 0 0 0 (if baseAddr + row.1 < R then D_orig (baseAddr + row.1) else 0)) =
        [pkt] ++ (List.ofFn fun row : Fin rem =>
          mkPkt w 2 0 0 0 0 0 0 0 (if baseAddr + 1 + row.1 < R then D_orig (baseAddr + 1 + row.1) else 0)) := by
      rw [List.ofFn_succ]; simp only [List.singleton_append, pkt, wordVal, Fin.val_succ]
      congr 1; congr 1; funext row; congr 1
      have : baseAddr + (row.1 + 1) = baseAddr + 1 + row.1 := by omega
      rw [this]
    refine ⟨kB + kEP + 3 + kRem, rF, mF,
      by have hmul : (150 * w + 39) * (rem + 1) = (150 * w + 39) * rem + (150 * w + 39) := by ring
         omega,
      hrF7, by rw [hmF10]; congr 1; omega,
      by rw [hmF12]; congr 1; ring,
      by rw [hmF16, hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1],
      by rw [hmF17, hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1],
      by rw [hmF20, hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1], ?_,
      ((dBody.trans dEP).trans dJmp).trans dRem⟩
    intro a h10 h12 hnt
    rw [hmF_eq a h10 h12 hnt, hListEq, ← emitListMem_append (by omega)]
    simp only [List.length_singleton, one_mul]
    refine emitListMem_congr ?_
    rw [hm2_eq a h10 h12]
    refine emitListMem_congr ?_
    simp [m1, show a ≠ SBase + 18 by intro h; exact hnt (by simp [isCellTemp, h]),
      show a ≠ SBase + 22 by intro h; exact hnt (by simp [isCellTemp, h]),
      show a ≠ SBase + 31 by intro h; exact hnt (by simp [isCellTemp, h])]

/-- One iteration of `phase4EmitOrigA` when `q < nO` (`pcEO → pcEO + 77`, `≤ 74` steps). -/
private lemma phase4EmitOrigA_step {w : ℕ}
    {prog : RAMProgram} {pcEO pcEAux SBase memBound s_exp ν R cp nO c q origV_q origX_q : ℕ}
    (hsν : s_exp < ν) (hνw : ν < w)
    (hqlt : q < nO) (hOrigV : origV_q < 2 ^ w) (hOrigX : origX_q < 2 ^ (ν - s_exp))
    (hAtA : progAt prog pcEO (phase4EmitOrigA pcEO pcEAux))
    (hDisj : memBound + 19 ≤ SBase) (hCpEnd : cp + 4 + 2 * nO ≤ memBound) (hSBw : SBase + 32 < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmSExp : st.mem (memBound + 4) = BitVec.ofNat w s_exp)
    (hmRcap : st.mem (memBound + 6) = BitVec.ofNat w (min R (2 ^ ν)))
    (hmOrig1 : st.mem (cp + 4 + 2 * q) = BitVec.ofNat w origV_q)
    (hmOrig2 : st.mem (cp + 4 + 2 * q + 1) = BitVec.ofNat w origX_q)
    (r : Fin 8 → BitVec w) (m : ℕ → BitVec w)
    (hr7m : r 7 = BitVec.ofNat w SBase)
    (hm13 : m (SBase + 13) = BitVec.ofNat w c)
    (hm16 : m (SBase + 16) = BitVec.ofNat w q)
    (hm17 : m (SBase + 17) = BitVec.ofNat w nO)
    (hm20 : m (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * q))
    (hpres : ∀ a, a < SBase → m a = st.mem a)
    (hmBm : m SBase = BitVec.ofNat w memBound) :
    let S := 2 ^ s_exp
    let hasD : Bool := decide (origV_q = 0 ∧ origX_q * S < R)
    let m1 : ℕ → BitVec w := fun a =>
      if a = SBase + 16 then BitVec.ofNat w (q + 1)
      else if a = SBase + 20 then BitVec.ofNat w (cp + 4 + 2 * (q + 1))
      else if a = SBase + 22 then if hasD then BitVec.ofNat w (origX_q * S) else m (SBase + 22)
      else if a = SBase + 23 then BitVec.ofNat w 1
      else if a = SBase + 24 then BitVec.ofNat w c
      else if a = SBase + 25 then BitVec.ofNat w q
      else if a = SBase + 26 then BitVec.ofNat w origV_q
      else if a = SBase + 27 then BitVec.ofNat w origX_q
      else if a = SBase + 28 then BitVec.ofNat w (if hasD then 1 else 0)
      else if a = SBase + 29 ∨ a = SBase + 30 ∨ a = SBase + 31 then BitVec.ofNat w 0
      else m a
    ∃ kA rA, kA ≤ 74 ∧ rA 7 = BitVec.ofNat w SBase ∧
      DetExec prog kA { st with pc := pcEO, regs := r, mem := m }
        { st with pc := pcEO + 77, regs := rA, mem := m1 } := by
  dsimp only
  set S := 2 ^ s_exp
  set hasD : Bool := decide (origV_q = 0 ∧ origX_q * S < R)
  set m1 : ℕ → BitVec w := fun a =>
    if a = SBase + 16 then BitVec.ofNat w (q + 1)
    else if a = SBase + 20 then BitVec.ofNat w (cp + 4 + 2 * (q + 1))
    else if a = SBase + 22 then if hasD then BitVec.ofNat w (origX_q * S) else m (SBase + 22)
    else if a = SBase + 23 then BitVec.ofNat w 1
    else if a = SBase + 24 then BitVec.ofNat w c
    else if a = SBase + 25 then BitVec.ofNat w q
    else if a = SBase + 26 then BitVec.ofNat w origV_q
    else if a = SBase + 27 then BitVec.ofNat w origX_q
    else if a = SBase + 28 then BitVec.ofNat w (if hasD then 1 else 0)
    else if a = SBase + 29 ∨ a = SBase + 30 ∨ a = SBase + 31 then BitVec.ofNat w 0
    else m a
  have h2ν : 2 ^ ν < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hνw
  obtain ⟨hA0, h⟩ := progAt_peel hAtA (by rfl : (loadVar 0 16).length = 3)
  obtain ⟨hA3, h⟩ := progAt_peel h (by rfl : (loadVar 1 17).length = 3)
  obtain ⟨hA6, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp pcEAux).length = 3)
  obtain ⟨hA10, h⟩ := progAt_peel h (by rfl : (storeVar 25 0).length = 3)
  obtain ⟨hA13, h⟩ := progAt_cons_peel h
  obtain ⟨hA14, h⟩ := progAt_peel h (by rfl : (storeVar 23 5).length = 3)
  obtain ⟨hA17, h⟩ := progAt_peel h (by rfl : (loadVar 1 13).length = 3)
  obtain ⟨hA20, h⟩ := progAt_peel h (by rfl : (storeVar 24 1).length = 3)
  obtain ⟨hA23, h⟩ := progAt_cons_peel h
  obtain ⟨hA24, h⟩ := progAt_peel h (by rfl : (storeVar 16 0).length = 3)
  obtain ⟨hA27, h⟩ := progAt_peel h (by rfl : (loadVar 2 20).length = 3)
  obtain ⟨hA30, h⟩ := progAt_cons_peel h; obtain ⟨hA31, h⟩ := progAt_cons_peel h
  obtain ⟨hA32, h⟩ := progAt_cons_peel h; obtain ⟨hA33, h⟩ := progAt_cons_peel h
  obtain ⟨hA34, h⟩ := progAt_peel h (by rfl : (storeVar 20 2).length = 3)
  obtain ⟨hA37, h⟩ := progAt_peel h (by rfl : (storeVar 26 3).length = 3)
  obtain ⟨hA40, h⟩ := progAt_peel h (by rfl : (storeVar 27 4).length = 3)
  obtain ⟨hA43, h⟩ := progAt_cons_peel h
  obtain ⟨hA44, h⟩ := progAt_peel h (by rfl : (storeVar 29 0).length = 3)
  obtain ⟨hA47, h⟩ := progAt_peel h (by rfl : (storeVar 30 0).length = 3)
  obtain ⟨hA50, h⟩ := progAt_peel h (by rfl : (storeVar 31 0).length = 3)
  obtain ⟨hA53, h⟩ := progAt_peel h (by rfl : (storeVar 28 0).length = 3)
  obtain ⟨hA56, h⟩ := progAt_cons_peel h
  obtain ⟨hA57, h⟩ := progAt_peel h (by rfl : (loadTape 1 4).length = 4)
  obtain ⟨hA61, h⟩ := progAt_cons_peel h
  obtain ⟨hA62, h⟩ := progAt_peel h (by rfl : (loadTape 1 6).length = 4)
  obtain ⟨hA66, h⟩ := progAt_cons_peel h
  obtain ⟨hA67, h⟩ := progAt_peel h (by rfl : (jmp (pcEO + 77)).length = 3)
  obtain ⟨hA70, h⟩ := progAt_peel h (by rfl : (storeVar 22 4).length = 3)
  obtain ⟨hA73, hA74⟩ := progAt_cons_peel h
  -- Sub-chunk A1 (24 steps): `pcEO → pcEO + 27`
  set mA1 := fun a =>
    if a = SBase + 16 then BitVec.ofNat w (q + 1)
    else if a = SBase + 23 then BitVec.ofNat w 1
    else if a = SBase + 24 then BitVec.ofNat w c
    else if a = SBase + 25 then BitVec.ofNat w q
    else m a
  have hA1 : ∃ r1, r1 5 = BitVec.ofNat w 1 ∧ r1 7 = BitVec.ofNat w SBase ∧
      DetExec prog 24 { st with pc := pcEO, regs := r, mem := m } { st with pc := pcEO + 27, regs := r1, mem := mA1 } := by
    have d0 := detExec_loadVar (by decide) (by decide) hA0 { st with pc := pcEO, regs := r, mem := m } rfl hh hr7m (by omega)
    set s1 := { st with pc := pcEO + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 16))) 0 (m (SBase + 16)), mem := m }
    have d1 := detExec_loadVar (by decide) (by decide) hA3 s1 rfl hh (by simpa [s1] using hr7m) (by omega)
    set s2 := { s1 with pc := pcEO + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 17))) 1 (s1.mem (SBase + 17)) }
    have d2 : DetExec prog 1 s2 { s2 with pc := pcEO + 10 } :=
      detExec_branchLt_true hh hA6 (by simp [s2, s1, hm16, hm17, bv_toNat_ofNat_lt (by omega : q < 2 ^ w), bv_toNat_ofNat_lt (by omega : nO < 2 ^ w), hqlt])
    have d3 := detExec_storeVar (by decide) hA10 { s2 with pc := pcEO + 10 } rfl hh (by simpa [s2, s1] using hr7m) (by omega)
    set s4 := { s2 with pc := pcEO + 13, regs := Function.update s2.regs 6 (BitVec.ofNat w (SBase + 25)), mem := Function.update m (SBase + 25) (s2.regs 0) }
    have hs4r0 : s4.regs 0 = BitVec.ofNat w q := by simp [s4, s2, s1, hm16]
    have d4 := detExec_loadImm (st := s4) hh hA13
    set s5 := { s4 with pc := pcEO + 14, regs := Function.update s4.regs 5 (BitVec.ofNat w 1) }
    have d5 := detExec_storeVar (by decide) hA14 s5 rfl hh (by simpa [s5, s4, s2, s1] using hr7m) (by omega)
    set s6 := { s5 with pc := pcEO + 17, regs := Function.update s5.regs 6 (BitVec.ofNat w (SBase + 23)), mem := Function.update s5.mem (SBase + 23) (s5.regs 5) }
    have d6 := detExec_loadVar (by decide) (by decide) hA17 s6 rfl hh (by simpa [s6, s5, s4, s2, s1] using hr7m) (by omega)
    set s7 := { s6 with pc := pcEO + 20, regs := Function.update (Function.update s6.regs 6 (BitVec.ofNat w (SBase + 13))) 1 (s6.mem (SBase + 13)) }
    have hs7r1 : s7.regs 1 = BitVec.ofNat w c := by simp [s7, s6, s5, s4, hm13]
    have d7 := detExec_storeVar (by decide) hA20 s7 rfl hh (by simpa [s7, s6, s5, s4, s2, s1] using hr7m) (by omega)
    set s8 := { s7 with pc := pcEO + 23, regs := Function.update s7.regs 6 (BitVec.ofNat w (SBase + 24)), mem := Function.update s7.mem (SBase + 24) (s7.regs 1) }
    have d8 := detExec_add (st := s8) hh hA23
    set s9 := { s8 with pc := pcEO + 24, regs := Function.update s8.regs 0 (s8.regs 0 + s8.regs 5) }
    have hs9r0 : s9.regs 0 = BitVec.ofNat w (q + 1) := by
      have h0' : s8.regs 0 = BitVec.ofNat w q := by simp [s8, s7, s6, s5, hs4r0]
      have h5' : s8.regs 5 = BitVec.ofNat w 1 := by simp [s8, s7, s6, s5]
      dsimp only [s9]; rw [Function.update_self, h0', h5', bv_ofNat_add]
    have d9 := detExec_storeVar (by decide) hA24 s9 rfl hh (by simpa [s9, s8, s7, s6, s5, s4, s2, s1] using hr7m) (by omega)
    have hmEq : Function.update s9.mem (SBase + 16) (s9.regs 0) = mA1 := by
      funext a
      by_cases h16 : a = SBase + 16
      · subst h16; simp [hs9r0, mA1]
      · by_cases h24 : a = SBase + 24
        · subst h24; simp [s9, s8, hs7r1, mA1]
        · by_cases h23 : a = SBase + 23
          · subst h23; simp [s9, s8, s7, s6, s5, mA1]
          · by_cases h25 : a = SBase + 25
            · subst h25; simp [s9, s8, s7, s6, s5, s4, s2, s1, hm16, mA1]
            · simp [s9, s8, s7, s6, s5, s4, mA1, h16, h24, h23, h25]
    refine ⟨Function.update s9.regs 6 (BitVec.ofNat w (SBase + 16)), by simp [s9, s8, s7, s6, s5],
      by simp [s9, s8, s7, s6, s5, s4, s2, s1, hr7m], ?_⟩
    have dall := ((((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7).trans d8).trans d9
    rw [hmEq] at dall; exact dall
  obtain ⟨r1, hr1_5, hr1_7, dA1⟩ := hA1
  -- Sub-chunk A2a (16 steps): `pcEO + 27 → pcEO + 43`
  set mA2a := fun a =>
    if a = SBase + 20 then BitVec.ofNat w (cp + 4 + 2 * (q + 1))
    else if a = SBase + 26 then BitVec.ofNat w origV_q
    else if a = SBase + 27 then BitVec.ofNat w origX_q
    else mA1 a
  have hA2a : ∃ r2a, r2a 3 = BitVec.ofNat w origV_q ∧ r2a 4 = BitVec.ofNat w origX_q ∧ r2a 7 = BitVec.ofNat w SBase ∧
      DetExec prog 16 { st with pc := pcEO + 27, regs := r1, mem := mA1 } { st with pc := pcEO + 43, regs := r2a, mem := mA2a } := by
    have d10 := detExec_loadVar (by decide) (by decide) hA27 { st with pc := pcEO + 27, regs := r1, mem := mA1 } rfl hh hr1_7 (by omega)
    set s11 := { st with pc := pcEO + 30, regs := Function.update (Function.update r1 6 (BitVec.ofNat w (SBase + 20))) 2 (mA1 (SBase + 20)), mem := mA1 }
    have hs11r2 : s11.regs 2 = BitVec.ofNat w (cp + 4 + 2 * q) := by simp [s11, mA1, hm20]
    have d11 := detExec_loadMem (st := s11) hh hA30
    set s12 := { s11 with pc := pcEO + 31, regs := Function.update s11.regs 3 (s11.mem (s11.regs 2).toNat) }
    have hs12r3 : s12.regs 3 = BitVec.ofNat w origV_q := by
      dsimp only [s12]; rw [Function.update_self, hs11r2, bv_toNat_ofNat_lt (by omega : cp + 4 + 2 * q < 2 ^ w)]
      change mA1 (cp + 4 + 2 * q) = BitVec.ofNat w origV_q
      simp only [mA1, show cp + 4 + 2 * q ≠ SBase + 16 by omega, show cp + 4 + 2 * q ≠ SBase + 23 by omega,
        show cp + 4 + 2 * q ≠ SBase + 24 by omega, show cp + 4 + 2 * q ≠ SBase + 25 by omega, ↓reduceIte]
      rw [hpres (cp + 4 + 2 * q) (by omega)]; exact hmOrig1
    have d12 := detExec_add (st := s12) hh hA31
    set s13 := { s12 with pc := pcEO + 32, regs := Function.update s12.regs 2 (s12.regs 2 + s12.regs 5) }
    have hs13r2 : s13.regs 2 = BitVec.ofNat w (cp + 4 + 2 * q + 1) := by
      have h2' : s12.regs 2 = BitVec.ofNat w (cp + 4 + 2 * q) := by simp [s12, hs11r2]
      have h5' : s12.regs 5 = BitVec.ofNat w 1 := by simp [s12, s11, hr1_5]
      dsimp only [s13]; rw [Function.update_self, h2', h5', bv_ofNat_add]
    have d13 := detExec_loadMem (st := s13) hh hA32
    set s14 := { s13 with pc := pcEO + 33, regs := Function.update s13.regs 4 (s13.mem (s13.regs 2).toNat) }
    have hs14r4 : s14.regs 4 = BitVec.ofNat w origX_q := by
      dsimp only [s14]; rw [Function.update_self, hs13r2, bv_toNat_ofNat_lt (by omega : cp + 4 + 2 * q + 1 < 2 ^ w)]
      change mA1 (cp + 4 + 2 * q + 1) = BitVec.ofNat w origX_q
      simp only [mA1, show cp + 4 + 2 * q + 1 ≠ SBase + 16 by omega, show cp + 4 + 2 * q + 1 ≠ SBase + 23 by omega,
        show cp + 4 + 2 * q + 1 ≠ SBase + 24 by omega, show cp + 4 + 2 * q + 1 ≠ SBase + 25 by omega, ↓reduceIte]
      rw [hpres (cp + 4 + 2 * q + 1) (by omega)]; exact hmOrig2
    have d14 := detExec_add (st := s14) hh hA33
    set s15 := { s14 with pc := pcEO + 34, regs := Function.update s14.regs 2 (s14.regs 2 + s14.regs 5) }
    have hs15r2 : s15.regs 2 = BitVec.ofNat w (cp + 4 + 2 * (q + 1)) := by
      have h2' : s14.regs 2 = BitVec.ofNat w (cp + 4 + 2 * q + 1) := by simp [s14, hs13r2]
      have h5' : s14.regs 5 = BitVec.ofNat w 1 := by simp [s14, s13, s12, s11, hr1_5]
      dsimp only [s15]; rw [Function.update_self, h2', h5', bv_ofNat_add, show cp + 4 + 2 * q + 1 + 1 = cp + 4 + 2 * (q + 1) by omega]
    have d15 := detExec_storeVar (by decide) hA34 s15 rfl hh (by simpa [s15, s14, s13, s12, s11] using hr1_7) (by omega)
    set s16 := { s15 with pc := pcEO + 37, regs := Function.update s15.regs 6 (BitVec.ofNat w (SBase + 20)), mem := Function.update mA1 (SBase + 20) (s15.regs 2) }
    have d16 := detExec_storeVar (by decide) hA37 s16 rfl hh (by simpa [s16, s15, s14, s13, s12, s11] using hr1_7) (by omega)
    set s17 := { s16 with pc := pcEO + 40, regs := Function.update s16.regs 6 (BitVec.ofNat w (SBase + 26)), mem := Function.update s16.mem (SBase + 26) (s16.regs 3) }
    have d17 := detExec_storeVar (by decide) hA40 s17 rfl hh (by simpa [s17, s16, s15, s14, s13, s12, s11] using hr1_7) (by omega)
    have hmEq : Function.update s17.mem (SBase + 27) (s17.regs 4) = mA2a := by
      have h3' : s16.regs 3 = BitVec.ofNat w origV_q := by simp [s16, s15, s14, s13, hs12r3]
      have h4' : s17.regs 4 = BitVec.ofNat w origX_q := by simp [s17, s16, s15, hs14r4]
      funext a; by_cases h27 : a = SBase + 27
      · subst h27; simp [h4', mA2a]
      · by_cases h26 : a = SBase + 26
        · subst h26; simp [s17, h3', mA2a]
        · by_cases h20 : a = SBase + 20
          · subst h20; simp [s17, s16, hs15r2, mA2a]
          · simp [s17, s16, mA2a, h27, h26, h20]
    refine ⟨Function.update s17.regs 6 (BitVec.ofNat w (SBase + 27)),
      by simp [s17, s16, s15, s14, s13, hs12r3], by simp [s17, s16, s15, hs14r4],
      by simp [s17, s16, s15, s14, s13, s12, s11, hr1_7], ?_⟩
    have dall := ((((((d10.trans d11).trans d12).trans d13).trans d14).trans d15).trans d16).trans d17
    rw [hmEq] at dall; exact dall
  obtain ⟨r2a, hr2a3, hr2a4, hr2a7, dA2a⟩ := hA2a
  -- Sub-chunk A2b (13 steps): `pcEO + 43 → pcEO + 56`
  set mA2 := fun a =>
    if a = SBase + 20 then BitVec.ofNat w (cp + 4 + 2 * (q + 1))
    else if a = SBase + 26 then BitVec.ofNat w origV_q
    else if a = SBase + 27 then BitVec.ofNat w origX_q
    else if a = SBase + 28 ∨ a = SBase + 29 ∨ a = SBase + 30 ∨ a = SBase + 31 then BitVec.ofNat w 0
    else mA1 a
  have hA2b : ∃ r2, r2 0 = BitVec.ofNat w 0 ∧ r2 3 = BitVec.ofNat w origV_q ∧
      r2 4 = BitVec.ofNat w origX_q ∧ r2 7 = BitVec.ofNat w SBase ∧
      DetExec prog 13 { st with pc := pcEO + 43, regs := r2a, mem := mA2a } { st with pc := pcEO + 56, regs := r2, mem := mA2 } := by
    have d18 := detExec_loadImm (st := { st with pc := pcEO + 43, regs := r2a, mem := mA2a }) hh hA43
    set s19 := { st with pc := pcEO + 44, regs := Function.update r2a 0 (BitVec.ofNat w 0), mem := mA2a }
    have d19 := detExec_storeVar (by decide) hA44 s19 rfl hh (by simpa [s19] using hr2a7) (by omega)
    set s20 := { s19 with pc := pcEO + 47, regs := Function.update s19.regs 6 (BitVec.ofNat w (SBase + 29)), mem := Function.update mA2a (SBase + 29) (s19.regs 0) }
    have d20 := detExec_storeVar (by decide) hA47 s20 rfl hh (by simpa [s20, s19] using hr2a7) (by omega)
    set s21 := { s20 with pc := pcEO + 50, regs := Function.update s20.regs 6 (BitVec.ofNat w (SBase + 30)), mem := Function.update s20.mem (SBase + 30) (s20.regs 0) }
    have d21 := detExec_storeVar (by decide) hA50 s21 rfl hh (by simpa [s21, s20, s19] using hr2a7) (by omega)
    set s22 := { s21 with pc := pcEO + 53, regs := Function.update s21.regs 6 (BitVec.ofNat w (SBase + 31)), mem := Function.update s21.mem (SBase + 31) (s21.regs 0) }
    have d22 := detExec_storeVar (by decide) hA53 s22 rfl hh (by simpa [s22, s21, s20, s19] using hr2a7) (by omega)
    have hmEq : Function.update s22.mem (SBase + 28) (s22.regs 0) = mA2 := by
      funext a
      by_cases h28 : a = SBase + 28
      · subst h28; simp [s22, s21, s20, s19, mA2]
      · by_cases h31 : a = SBase + 31
        · subst h31; simp [s22, s21, s20, s19, mA2]
        · by_cases h30 : a = SBase + 30
          · subst h30; simp [s22, s21, s20, s19, mA2]
          · by_cases h29 : a = SBase + 29
            · subst h29; simp [s22, s21, s20, s19, mA2]
            · simp [s22, s21, s20, s19, mA2a, mA2, h28, h31, h30, h29]
    refine ⟨Function.update s22.regs 6 (BitVec.ofNat w (SBase + 28)),
      by simp [s22, s21, s20, s19], by simp [s22, s21, s20, s19, hr2a3],
      by simp [s22, s21, s20, s19, hr2a4], by simp [s22, s21, s20, s19, hr2a7], ?_⟩
    have dA2b := (((d18.trans d19).trans d20).trans d21).trans d22
    rw [hmEq] at dA2b; exact dA2b
  obtain ⟨r2, hr2_0, hr2_3, hr2_4, hr2_7, dA2b⟩ := hA2b
  -- Sub-chunk A3 (≤ 21 steps): `pcEO + 56 → pcEO + 77`
  have hmA2_lt : ∀ a, a < SBase → mA2 a = st.mem a := fun a ha => by
    simp [mA2, mA1, show a ≠ SBase + 20 by omega, show a ≠ SBase + 26 by omega, show a ≠ SBase + 27 by omega,
      show a ≠ SBase + 28 by omega, show a ≠ SBase + 29 by omega, show a ≠ SBase + 30 by omega, show a ≠ SBase + 31 by omega,
      show a ≠ SBase + 16 by omega, show a ≠ SBase + 23 by omega, show a ≠ SBase + 24 by omega, show a ≠ SBase + 25 by omega, hpres a ha]
  have hmA2_B : mA2 SBase = BitVec.ofNat w memBound := by simp [mA2, mA1, hmBm]
  have hmA2_m1 : ∀ a, a ≠ SBase + 22 → a ≠ SBase + 28 → mA2 a = m1 a := fun a h22 h28 => by
    dsimp only [mA2, mA1, m1]
    by_cases h16 : a = SBase + 16; · subst h16; simp
    by_cases h20 : a = SBase + 20; · subst h20; simp
    by_cases h23 : a = SBase + 23; · subst h23; simp
    by_cases h24 : a = SBase + 24; · subst h24; simp
    by_cases h25 : a = SBase + 25; · subst h25; simp
    by_cases h26 : a = SBase + 26; · subst h26; simp
    by_cases h27 : a = SBase + 27; · subst h27; simp
    simp [h16, h20, h22, h23, h24, h25, h26, h27, h28]
  have hA3 : ∃ k3 r3, k3 ≤ 21 ∧ r3 7 = BitVec.ofNat w SBase ∧
      DetExec prog k3 { st with pc := pcEO + 56, regs := r2, mem := mA2 } { st with pc := pcEO + 77, regs := r3, mem := m1 } := by
    by_cases hv : origV_q = 0
    · have d23 := detExec_branchLt_false (st := { st with pc := pcEO + 56, regs := r2, mem := mA2 }) hh hA56 (by simp [hr2_0, hr2_3, hv])
      have d24 := detExec_loadTape (by decide) (by decide) hA57 { st with pc := pcEO + 57, regs := r2, mem := mA2 } rfl hh hr2_7 (by omega) hmA2_B (by omega)
      set s25 := { st with pc := pcEO + 61, regs := Function.update (Function.update r2 6 (BitVec.ofNat w (memBound + 4))) 1 (mA2 (memBound + 4)), mem := mA2 }
      have hs25r1 : s25.regs 1 = BitVec.ofNat w s_exp := by simp [s25, hmA2_lt (memBound + 4) (by omega), hmSExp]
      have d25 := detExec_shl (st := s25) hh hA61
      set s26 := { s25 with pc := pcEO + 62, regs := Function.update s25.regs 4 (s25.regs 4 <<< (s25.regs 1).toNat) }
      have hxProdLt : origX_q * S < 2 ^ ν := by
        have hmul : 2 ^ (ν - s_exp) * 2 ^ s_exp = 2 ^ ν := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        calc origX_q * S < 2 ^ (ν - s_exp) * 2 ^ s_exp := Nat.mul_lt_mul_of_pos_right hOrigX (by positivity)
          _ = 2 ^ ν := hmul
      have hs26r4 : s26.regs 4 = BitVec.ofNat w (origX_q * S) := by
        have h4' : s25.regs 4 = BitVec.ofNat w origX_q := by simp [s25, hr2_4]
        dsimp only [s26]; rw [Function.update_self, h4', hs25r1]
        exact bv_ofNat_shl (lt_trans (by omega : s_exp < w) Nat.lt_two_pow_self)
          (lt_of_lt_of_le hOrigX (Nat.pow_le_pow_right (by norm_num) (by omega))) (lt_trans hxProdLt h2ν)
      have d26 := detExec_loadTape (by decide) (by decide) hA62 s26 rfl hh (by simpa [s26, s25] using hr2_7) (by omega) hmA2_B (by omega)
      set s27 := { s26 with pc := pcEO + 66, regs := Function.update (Function.update s26.regs 6 (BitVec.ofNat w (memBound + 6))) 1 (mA2 (memBound + 6)) }
      have hs27r1 : s27.regs 1 = BitVec.ofNat w (min R (2 ^ ν)) := by simp [s27, hmA2_lt (memBound + 6) (by omega), hmRcap]
      have hs27r4 : s27.regs 4 = BitVec.ofNat w (origX_q * S) := by simp [s27, hs26r4]
      have hRcapLt : min R (2 ^ ν) < 2 ^ w := lt_of_le_of_lt (Nat.min_le_right _ _) h2ν
      by_cases hxR : origX_q * S < R
      · have hHD : hasD = true := by simp [hasD, hv, hxR]
        have d27 : DetExec prog 1 s27 { s27 with pc := pcEO + 70 } :=
          detExec_branchLt_true hh hA66 (by rw [hs27r4, hs27r1, bv_toNat_ofNat_lt (lt_trans hxProdLt h2ν), bv_toNat_ofNat_lt hRcapLt]; omega)
        have d28 := detExec_storeVar (by decide) hA70 { s27 with pc := pcEO + 70 } rfl hh (by simpa [s27, s26, s25] using hr2_7) (by omega)
        set s29 := { s27 with pc := pcEO + 73, regs := Function.update s27.regs 6 (BitVec.ofNat w (SBase + 22)), mem := Function.update mA2 (SBase + 22) (s27.regs 4) }
        have d29 := detExec_loadImm (st := s29) hh hA73
        set s30 := { s29 with pc := pcEO + 74, regs := Function.update s29.regs 0 (BitVec.ofNat w 1) }
        have d30 := detExec_storeVar (by decide) hA74 s30 rfl hh (by simpa [s30, s29, s27, s26, s25] using hr2_7) (by omega)
        have hm1Eq : Function.update s30.mem (SBase + 28) (s30.regs 0) = m1 := by
          funext a
          by_cases h28 : a = SBase + 28
          · subst h28; simp [s30, m1, hHD]
          · by_cases h22 : a = SBase + 22
            · subst h22; simp [s30, s29, hs27r4, m1, hHD]
            · simp only [Function.update_of_ne h28, s30, s29, Function.update_of_ne h22]
              exact hmA2_m1 a h22 h28
        refine ⟨18, Function.update s30.regs 6 (BitVec.ofNat w (SBase + 28)), by omega,
          by simp [s30, s29, s27, s26, s25, hr2_7], ?_⟩
        have dall := ((((((d23.trans d24).trans d25).trans d26).trans d27).trans d28).trans d29).trans d30
        rw [hm1Eq] at dall; exact dall
      · have hHD : hasD = false := by simp [hasD, hxR]
        have d27 := detExec_branchLt_false (st := s27) hh hA66
          (by rw [hs27r4, hs27r1, bv_toNat_ofNat_lt (lt_trans hxProdLt h2ν), bv_toNat_ofNat_lt hRcapLt]; omega)
        have d28 := detExec_jmp (by omega) hA67 { s27 with pc := pcEO + 67 } rfl hh
        have hm1Eq : mA2 = m1 := by
          funext a
          by_cases h28 : a = SBase + 28
          · subst h28; simp [mA2, m1, hHD]
          · by_cases h22 : a = SBase + 22
            · subst h22; simp [mA2, mA1, m1, hHD]
            · exact hmA2_m1 a h22 h28
        refine ⟨14, Function.update (Function.update s27.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), by omega,
          by simp [s27, s26, s25, hr2_7], ?_⟩
        rw [← hm1Eq]; exact ((((d23.trans d24).trans d25).trans d26).trans d27).trans d28
    · have hHD : hasD = false := by simp [hasD, hv]
      have d23 : DetExec prog 1 { st with pc := pcEO + 56, regs := r2, mem := mA2 } { st with pc := pcEO + 77, regs := r2, mem := mA2 } :=
        detExec_branchLt_true hh hA56 (by simp [hr2_0, hr2_3, bv_toNat_ofNat_lt hOrigV]; omega)
      have hm1Eq : mA2 = m1 := by
        funext a
        by_cases h28 : a = SBase + 28
        · subst h28; simp [mA2, m1, hHD]
        · by_cases h22 : a = SBase + 22
          · subst h22; simp [mA2, mA1, m1, hHD]
          · exact hmA2_m1 a h22 h28
      exact ⟨1, r2, by omega, hr2_7, hm1Eq ▸ d23⟩
  obtain ⟨k3, r3, hk3, hr3_7, dA3⟩ := hA3
  exact ⟨24 + 16 + 13 + k3, r3, by omega, hr3_7, ((dA1.trans dA2a).trans dA2b).trans dA3⟩

/-- Prefix of `phase4EmitOrigB1` (`pcEO + 120 → pcEO + 160` if `hasD = true`, else `→ pcEO`). -/
private lemma phase4EmitOrigPrep_spec {w : ℕ} (hw : 4 ≤ w)
    {prog : RAMProgram} {pcEO SBase memBound S : ℕ}
    (hAtB1 : progAt prog (pcEO + 120) (phase4EmitOrigB1 pcEO (pcEO + 120)))
    (hDisj : memBound + 19 ≤ SBase) (hSBw : SBase + 32 < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmS : st.mem (memBound + 5) = BitVec.ofNat w S)
    (r : Fin 8 → BitVec w) (m : ℕ → BitVec w)
    (hr7 : r 7 = BitVec.ofNat w SBase)
    (hpres : ∀ a, a < SBase → m a = st.mem a)
    (hmBm : m SBase = BitVec.ofNat w memBound) :
    (m (SBase + 28) = BitVec.ofNat w 0 →
      ∃ r', r' 7 = BitVec.ofNat w SBase ∧
        DetExec prog 8 { st with pc := pcEO + 120, regs := r, mem := m } { st with pc := pcEO, regs := r', mem := m }) ∧
    (m (SBase + 28) = BitVec.ofNat w 1 →
      let mP : ℕ → BitVec w := fun a =>
        if a = SBase + 23 then BitVec.ofNat w 2
        else if SBase + 24 ≤ a ∧ a ≤ SBase + 30 then BitVec.ofNat w 0
        else if a = SBase + 18 then BitVec.ofNat w S
        else m a
      ∃ r', r' 7 = BitVec.ofNat w SBase ∧
        DetExec prog 37 { st with pc := pcEO + 120, regs := r, mem := m } { st with pc := pcEO + 160, regs := r', mem := mP }) := by
  set pcO2 := pcEO + 120
  have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt (by omega))
  obtain ⟨hB0, h⟩ := progAt_peel hAtB1 (by rfl : (loadVar 0 28).length = 3)
  obtain ⟨hB3, h⟩ := progAt_cons_peel h; obtain ⟨hB4, h⟩ := progAt_cons_peel h
  obtain ⟨hB5, h⟩ := progAt_peel h (by rfl : (jmp pcEO).length = 3)
  obtain ⟨hB8, h⟩ := progAt_cons_peel h
  obtain ⟨hB9, h⟩ := progAt_peel h (by rfl : (storeVar 23 0).length = 3)
  obtain ⟨hB12, h⟩ := progAt_peel h (by rfl : (storeVar 24 1).length = 3)
  obtain ⟨hB15, h⟩ := progAt_peel h (by rfl : (storeVar 25 1).length = 3)
  obtain ⟨hB18, h⟩ := progAt_peel h (by rfl : (storeVar 26 1).length = 3)
  obtain ⟨hB21, h⟩ := progAt_peel h (by rfl : (storeVar 27 1).length = 3)
  obtain ⟨hB24, h⟩ := progAt_peel h (by rfl : (storeVar 28 1).length = 3)
  obtain ⟨hB27, h⟩ := progAt_peel h (by rfl : (storeVar 29 1).length = 3)
  obtain ⟨hB30, h⟩ := progAt_peel h (by rfl : (storeVar 30 1).length = 3)
  obtain ⟨hB33, h⟩ := progAt_peel h (by rfl : (loadTape 0 5).length = 4)
  obtain ⟨hB37, _⟩ := progAt_peel h (by rfl : (storeVar 18 0).length = 3)
  have dB0 := detExec_loadVar (by decide) (by decide) hB0 { st with pc := pcO2, regs := r, mem := m } rfl hh hr7 (by omega)
  set sB1 := { st with pc := pcO2 + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 28))) 0 (m (SBase + 28)), mem := m }
  have dB1 := detExec_loadImm (st := sB1) hh hB3
  set sB2 := { sB1 with pc := pcO2 + 4, regs := Function.update sB1.regs 1 (BitVec.ofNat w 0) }
  constructor
  · intro hm28
    have dB2 := detExec_branchLt_false (st := sB2) hh hB4 (by simp [sB2, sB1, hm28])
    have dB3 := detExec_jmp (by omega) hB5 { sB2 with pc := pcO2 + 5 } rfl hh
    exact ⟨Function.update (Function.update sB2.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1),
      by simp [sB2, sB1, hr7], ((dB0.trans dB1).trans dB2).trans dB3⟩
  · intro hm28
    dsimp only
    set mP : ℕ → BitVec w := fun a =>
      if a = SBase + 23 then BitVec.ofNat w 2
      else if SBase + 24 ≤ a ∧ a ≤ SBase + 30 then BitVec.ofNat w 0
      else if a = SBase + 18 then BitVec.ofNat w S
      else m a
    have dB2 : DetExec prog 1 sB2 { sB2 with pc := pcO2 + 8 } :=
      detExec_branchLt_true hh hB4 (by simp [sB2, sB1, hm28, bv_toNat_ofNat_lt h1lt])
    have d0 := detExec_loadImm (st := { sB2 with pc := pcO2 + 8 }) hh hB8
    set u1 := { sB2 with pc := pcO2 + 9, regs := Function.update sB2.regs 0 (BitVec.ofNat w 2) }
    have hu1r7 : u1.regs 7 = BitVec.ofNat w SBase := by simp [u1, sB2, sB1, hr7]
    have hu1r1 : u1.regs 1 = BitVec.ofNat w 0 := by simp [u1, sB2]
    have d1 := detExec_storeVar (by decide) hB9 u1 rfl hh hu1r7 (by omega)
    set u2 := { u1 with pc := pcO2 + 12, regs := Function.update u1.regs 6 (BitVec.ofNat w (SBase + 23)), mem := Function.update m (SBase + 23) (BitVec.ofNat w 2) }
    have d2 := detExec_storeVar (by decide) hB12 u2 rfl hh (by simpa [u2] using hu1r7) (by omega)
    set u3 := { u2 with pc := pcO2 + 15, regs := Function.update u2.regs 6 (BitVec.ofNat w (SBase + 24)), mem := Function.update u2.mem (SBase + 24) (u2.regs 1) }
    have d3 := detExec_storeVar (by decide) hB15 u3 rfl hh (by simpa [u3, u2] using hu1r7) (by omega)
    set u4 := { u3 with pc := pcO2 + 18, regs := Function.update u3.regs 6 (BitVec.ofNat w (SBase + 25)), mem := Function.update u3.mem (SBase + 25) (u3.regs 1) }
    have d4 := detExec_storeVar (by decide) hB18 u4 rfl hh (by simpa [u4, u3, u2] using hu1r7) (by omega)
    set u5 := { u4 with pc := pcO2 + 21, regs := Function.update u4.regs 6 (BitVec.ofNat w (SBase + 26)), mem := Function.update u4.mem (SBase + 26) (u4.regs 1) }
    have d5 := detExec_storeVar (by decide) hB21 u5 rfl hh (by simpa [u5, u4, u3, u2] using hu1r7) (by omega)
    set u6 := { u5 with pc := pcO2 + 24, regs := Function.update u5.regs 6 (BitVec.ofNat w (SBase + 27)), mem := Function.update u5.mem (SBase + 27) (u5.regs 1) }
    have d6 := detExec_storeVar (by decide) hB24 u6 rfl hh (by simpa [u6, u5, u4, u3, u2] using hu1r7) (by omega)
    set u7 := { u6 with pc := pcO2 + 27, regs := Function.update u6.regs 6 (BitVec.ofNat w (SBase + 28)), mem := Function.update u6.mem (SBase + 28) (u6.regs 1) }
    have d7 := detExec_storeVar (by decide) hB27 u7 rfl hh (by simpa [u7, u6, u5, u4, u3, u2] using hu1r7) (by omega)
    set u8 := { u7 with pc := pcO2 + 30, regs := Function.update u7.regs 6 (BitVec.ofNat w (SBase + 29)), mem := Function.update u7.mem (SBase + 29) (u7.regs 1) }
    have d8 := detExec_storeVar (by decide) hB30 u8 rfl hh (by simpa [u8, u7, u6, u5, u4, u3, u2] using hu1r7) (by omega)
    set u9 := { u8 with pc := pcO2 + 33, regs := Function.update u8.regs 6 (BitVec.ofNat w (SBase + 30)), mem := Function.update u8.mem (SBase + 30) (u8.regs 1) }
    have hu9mB : u9.mem SBase = BitVec.ofNat w memBound := by
      simp [u9, u8, u7, u6, u5, u4, u3, u2, hmBm]
    have d9 := detExec_loadTape (by decide) (by decide) hB33 u9 rfl hh (by simpa [u9, u8, u7, u6, u5, u4, u3, u2] using hu1r7) (by omega) hu9mB (by omega)
    set u10 := { u9 with pc := pcO2 + 37, regs := Function.update (Function.update u9.regs 6 (BitVec.ofNat w (memBound + 5))) 0 (u9.mem (memBound + 5)) }
    have hu10r0 : u10.regs 0 = BitVec.ofNat w S := by
      have hne : ∀ k, SBase + k ≠ memBound + 5 := fun k => by omega
      simp [u10, u9, u8, u7, u6, u5, u4, u3, u2, Function.update_of_ne (hne _).symm, hpres (memBound + 5) (by omega), hmS]
    have d10 := detExec_storeVar (by decide) hB37 u10 rfl hh (by simpa [u10, u9, u8, u7, u6, u5, u4, u3, u2] using hu1r7) (by omega)
    have hmPEq : Function.update u10.mem (SBase + 18) (u10.regs 0) = mP := by
      funext a
      by_cases h18 : a = SBase + 18
      · subst h18; simp [hu10r0, mP]
      · by_cases h23 : a = SBase + 23
        · subst h23; simp [u10, u9, u8, u7, u6, u5, u4, u3, u2, mP]
        · by_cases h2430 : SBase + 24 ≤ a ∧ a ≤ SBase + 30
          · have hcases : a = SBase + 24 ∨ a = SBase + 25 ∨ a = SBase + 26 ∨ a = SBase + 27 ∨ a = SBase + 28 ∨ a = SBase + 29 ∨ a = SBase + 30 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [u10, u9, u8, u7, u6, u5, u4, u3, u2, hu1r1, mP]
          · simp [u10, u9, u8, u7, u6, u5, u4, u3, u2, mP, h18, h23, h2430,
              show a ≠ SBase + 24 by omega, show a ≠ SBase + 25 by omega, show a ≠ SBase + 26 by omega,
              show a ≠ SBase + 27 by omega, show a ≠ SBase + 28 by omega, show a ≠ SBase + 29 by omega, show a ≠ SBase + 30 by omega]
    refine ⟨Function.update u10.regs 6 (BitVec.ofNat w (SBase + 18)), by simp [u10, u9, u8, u7, u6, u5, u4, u3, u2, hu1r7], ?_⟩
    have dall := (((((((((((((dB0.trans dB1).trans dB2).trans d0).trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7).trans d8).trans d9).trans d10)
    have hseq : { u10 with pc := pcO2 + 40, regs := Function.update u10.regs 6 (BitVec.ofNat w (SBase + 18)), mem := Function.update u10.mem (SBase + 18) (u10.regs 0) } =
        { st with pc := pcO2 + 40, regs := Function.update u10.regs 6 (BitVec.ofNat w (SBase + 18)), mem := mP } := by
      cases st; dsimp only [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, sB2, sB1]; rw [hmPEq]
    exact hseq ▸ dall

/-- `phase4EmitOrig` (`pcEO .. pcEAux - 1`, len `245`): emits Type-1 and Type-2 packets for all `q < nO`. -/
private lemma phase4EmitOrig_spec {w : ℕ} (hw : 4 ≤ w)
    {emitPktProg : ℕ → RAMProgram}
    (hEPLen : ∀ pc, (emitPktProg pc).length = 43)
    (hEPSpec : ∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
      progAt prog pc₀ (emitPktProg pc₀) →
      memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
        st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
        st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
        ∀ (pkt : Fin 10 → BitVec w),
          (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
          ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
            DetExec prog steps st
              { st with
                pc := pc₀ + 43
                regs := regs'
                mem := fun a =>
                  if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                  else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                  else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                    let d := a - bitPos
                    if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                    then BitVec.ofNat w 1 else 0
                  else st.mem a })
    {prog : RAMProgram} {pcEO pcEAux SBase memBound s_exp ν R R_D cp nO c curPkts bitPos : ℕ}
    (hsν : s_exp < ν) (hνw : ν < w) (hRDR : R_D ≤ R)
    (D_orig : ℕ → BitVec w)
    (origV origX : Fin nO → ℕ)
    (hOrigV : ∀ q : Fin nO, origV q < 2 ^ w) (hOrigX : ∀ q : Fin nO, origX q < 2 ^ (ν - s_exp))
    (hAt : progAt prog pcEO (phase4EmitOrig emitPktProg pcEO pcEAux))
    (hDisj : memBound + 19 ≤ SBase) (hMemRD : memBound + R_D ≤ SBase)
    (hCpEnd : cp + 4 + 2 * nO ≤ memBound) (hBP : SBase + 32 ≤ bitPos)
    (st : RAMState w) (hh : st.halted = false)
    (hmRD : st.mem (memBound + 0) = BitVec.ofNat w R_D)
    (hmSExp : st.mem (memBound + 4) = BitVec.ofNat w s_exp)
    (hmS : st.mem (memBound + 5) = BitVec.ofNat w (2 ^ s_exp))
    (hmRcap : st.mem (memBound + 6) = BitVec.ofNat w (min R (2 ^ ν)))
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmWm1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hmD : ∀ a, a < R_D → st.mem (memBound + a) = D_orig a)
    (hDZero : ∀ a, R_D ≤ a → D_orig a = 0)
    (hmOrig : ∀ q : Fin nO, st.mem (cp + 4 + 2 * q.1) = BitVec.ofNat w (origV q) ∧
      st.mem (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (origX q))
    (r0 : Fin 8 → BitVec w) (m0 : ℕ → BitVec w)
    (hr0_7 : r0 7 = BitVec.ofNat w SBase)
    (hm0_10 : m0 (SBase + 10) = BitVec.ofNat w curPkts)
    (hm0_12 : m0 (SBase + 12) = BitVec.ofNat w bitPos)
    (hm0_13 : m0 (SBase + 13) = BitVec.ofNat w c)
    (hm0_16 : m0 (SBase + 16) = BitVec.ofNat w 0)
    (hm0_17 : m0 (SBase + 17) = BitVec.ofNat w nO)
    (hm0_20 : m0 (SBase + 20) = BitVec.ofNat w (cp + 4))
    (hm0_pres : ∀ a, a < SBase → m0 a = st.mem a)
    (hm0_B : m0 SBase = BitVec.ofNat w memBound) :
    let S := 2 ^ s_exp
    let L : List (Fin 10 → BitVec w) := (List.ofFn fun q : Fin nO =>
      let hasD : Bool := decide (origV q = 0 ∧ origX q * S < R)
      mkPkt w 1 c q.1 (origV q) (origX q) (if hasD then 1 else 0) 0 0 0 ::
        if hasD then List.ofFn fun row : Fin S =>
          mkPkt w 2 0 0 0 0 0 0 0 (if origX q * S + row.1 < R then D_orig (origX q * S + row.1) else 0)
        else []).flatten
    bitPos + L.length * (10 * w) < 2 ^ w → curPkts + L.length < 2 ^ w →
    ∃ steps r' m',
      steps ≤ (150 * w + 85) * L.length + 10 ∧
      r' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 10) = BitVec.ofNat w (curPkts + L.length) ∧
      m' (SBase + 12) = BitVec.ofNat w (bitPos + L.length * (10 * w)) ∧
      m' (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * nO) ∧
      (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m' a = emitListMem bitPos L m0 a) ∧
      DetExec prog steps { st with pc := pcEO, regs := r0, mem := m0 }
        { st with pc := pcEAux, regs := r', mem := m' } := by
  dsimp only
  intro hBPLt hCurLt
  set S := 2 ^ s_exp
  have hSpos : 1 ≤ S := Nat.one_le_pow _ _ (by norm_num)
  have h2ν : 2 ^ ν < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hνw
  have hSBase : SBase + 32 < 2 ^ w := by omega
  obtain ⟨hAtA, h⟩ := progAt_peel hAt (phase4EmitOrigA_len _ _)
  obtain ⟨hAtEP1, h⟩ := progAt_peel h (hEPLen _)
  obtain ⟨hAtB1, h⟩ := progAt_peel h (phase4EmitOrigB1_len _ _)
  obtain ⟨hAtEP2, hAtJ2⟩ := progAt_peel h (hEPLen _)
  obtain ⟨hA0, h⟩ := progAt_peel hAtA (by rfl : (loadVar 0 16).length = 3)
  obtain ⟨hA3, h⟩ := progAt_peel h (by rfl : (loadVar 1 17).length = 3)
  obtain ⟨hA6, h⟩ := progAt_cons_peel h
  obtain ⟨hA7, _⟩ := progAt_peel h (by rfl : (jmp pcEAux).length = 3)
  have hOrigLoop : ∀ (rem q curP bp : ℕ) (hq : q + rem = nO)
      (hBPge : SBase + 32 ≤ bp)
      (r : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      r 7 = BitVec.ofNat w SBase →
      m (SBase + 10) = BitVec.ofNat w curP →
      m (SBase + 12) = BitVec.ofNat w bp →
      m (SBase + 13) = BitVec.ofNat w c →
      m (SBase + 16) = BitVec.ofNat w q →
      m (SBase + 17) = BitVec.ofNat w nO →
      m (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * q) →
      (∀ a, a < SBase → m a = st.mem a) →
      m SBase = BitVec.ofNat w memBound →
      let Lrem : List (Fin 10 → BitVec w) := (List.ofFn fun k : Fin rem =>
        let qf : Fin nO := ⟨q + k.1, by omega⟩
        let hasD : Bool := decide (origV qf = 0 ∧ origX qf * S < R)
        mkPkt w 1 c (q + k.1) (origV qf) (origX qf) (if hasD then 1 else 0) 0 0 0 ::
          if hasD then List.ofFn fun row : Fin S =>
            mkPkt w 2 0 0 0 0 0 0 0 (if origX qf * S + row.1 < R then D_orig (origX qf * S + row.1) else 0)
          else []).flatten
      bp + Lrem.length * (10 * w) < 2 ^ w → curP + Lrem.length < 2 ^ w →
      ∃ steps r' m',
        steps ≤ (150 * w + 85) * Lrem.length + 10 ∧
        r' 7 = BitVec.ofNat w SBase ∧
        m' (SBase + 10) = BitVec.ofNat w (curP + Lrem.length) ∧
        m' (SBase + 12) = BitVec.ofNat w (bp + Lrem.length * (10 * w)) ∧
        m' (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * nO) ∧
        (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m' a = emitListMem bp Lrem m a) ∧
        DetExec prog steps { st with pc := pcEO, regs := r, mem := m } { st with pc := pcEAux, regs := r', mem := m' } := by
    intro rem
    induction rem with
    | zero =>
      intro q curP bp hq _ r m hr7m hm10 hm12 _ hm16 hm17 hm20 _ _
      dsimp only; intro _ _
      have hqn : q = nO := by omega
      have d0 := detExec_loadVar (by decide) (by decide) hA0 { st with pc := pcEO, regs := r, mem := m } rfl hh hr7m (by omega)
      set s1 := { st with pc := pcEO + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 16))) 0 (m (SBase + 16)), mem := m }
      have d1 := detExec_loadVar (by decide) (by decide) hA3 s1 rfl hh (by simpa [s1] using hr7m) (by omega)
      set s2 := { s1 with pc := pcEO + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 17))) 1 (s1.mem (SBase + 17)) }
      have d2 := detExec_branchLt_false (st := s2) hh hA6 (by simp [s2, s1, hm16, hm17, hqn, bv_toNat_ofNat_lt (by omega : nO < 2 ^ w)])
      have d3 := detExec_jmp (by omega) hA7 { s2 with pc := pcEO + 7 } rfl hh
      refine ⟨10, Function.update (Function.update s2.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), m,
        by omega, by simp [s2, s1, hr7m], by simpa using hm10, by simpa using hm12, by rw [hm20, hqn],
        fun a _ _ _ => by simp [emitListMem_nil], ((d0.trans d1).trans d2).trans d3⟩
    | succ rem ih =>
      intro q curP bp hq hBPge r m hr7m hm10 hm12 hm13 hm16 hm17 hm20 hpres hmBm
      dsimp only; intro hBPLt' hCurLt'
      have hqlt : q < nO := by omega
      let qf : Fin nO := ⟨q, hqlt⟩
      let hasD : Bool := decide (origV qf = 0 ∧ origX qf * S < R)
      let pkt1 := mkPkt w 1 c q (origV qf) (origX qf) (if hasD then 1 else 0) 0 0 0
      let L2 : List (Fin 10 → BitVec w) := if hasD then List.ofFn fun row : Fin S =>
        mkPkt w 2 0 0 0 0 0 0 0 (if origX qf * S + row.1 < R then D_orig (origX qf * S + row.1) else 0) else []
      let Ltail : List (Fin 10 → BitVec w) := (List.ofFn fun k : Fin rem =>
        let qk : Fin nO := ⟨q + 1 + k.1, by omega⟩
        let hd : Bool := decide (origV qk = 0 ∧ origX qk * S < R)
        mkPkt w 1 c (q + 1 + k.1) (origV qk) (origX qk) (if hd then 1 else 0) 0 0 0 ::
          if hd then List.ofFn fun row : Fin S =>
            mkPkt w 2 0 0 0 0 0 0 0 (if origX qk * S + row.1 < R then D_orig (origX qk * S + row.1) else 0)
          else []).flatten
      have hLsplit : (List.ofFn fun k : Fin (rem + 1) =>
            let qk : Fin nO := ⟨q + k.1, by omega⟩
            let hd : Bool := decide (origV qk = 0 ∧ origX qk * S < R)
            mkPkt w 1 c (q + k.1) (origV qk) (origX qk) (if hd then 1 else 0) 0 0 0 ::
              if hd then List.ofFn fun row : Fin S =>
                mkPkt w 2 0 0 0 0 0 0 0 (if origX qk * S + row.1 < R then D_orig (origX qk * S + row.1) else 0)
              else []).flatten = ([pkt1] ++ L2) ++ Ltail := by
        rw [List.ofFn_succ, List.flatten_cons, List.singleton_append, List.cons_append]
        simp only [Fin.val_succ, pkt1, L2, hasD, qf]
        congr 1; congr 1; congr 1; congr 1; funext k
        have heq : q + (k.1 + 1) = q + 1 + k.1 := by omega
        simp only [heq]
      have hLlen : ([pkt1] ++ L2).length = 1 + if hasD then S else 0 := by
        simp only [List.length_append, List.length_singleton, L2]; split_ifs <;> simp
      rw [hLsplit, List.length_append, hLlen] at hBPLt' hCurLt'
      -- Step 1: `phase4EmitOrigA`
      set m1 : ℕ → BitVec w := fun a =>
        if a = SBase + 16 then BitVec.ofNat w (q + 1)
        else if a = SBase + 20 then BitVec.ofNat w (cp + 4 + 2 * (q + 1))
        else if a = SBase + 22 then if hasD then BitVec.ofNat w (origX qf * S) else m (SBase + 22)
        else if a = SBase + 23 then BitVec.ofNat w 1
        else if a = SBase + 24 then BitVec.ofNat w c
        else if a = SBase + 25 then BitVec.ofNat w q
        else if a = SBase + 26 then BitVec.ofNat w (origV qf)
        else if a = SBase + 27 then BitVec.ofNat w (origX qf)
        else if a = SBase + 28 then BitVec.ofNat w (if hasD then 1 else 0)
        else if a = SBase + 29 ∨ a = SBase + 30 ∨ a = SBase + 31 then BitVec.ofNat w 0
        else m a
      obtain ⟨kA, rA, hkA, hrA7, dOrigA⟩ := phase4EmitOrigA_step hsν hνw hqlt (hOrigV qf) (hOrigX qf)
        hAtA hDisj hCpEnd hSBase st hh hmSExp hmRcap (hmOrig qf).1 (hmOrig qf).2 r m hr7m hm13 hm16 hm17 hm20 hpres hmBm
      -- Step 2: Emit Type-1 packet `pkt1`
      have hm1Pkt : ∀ f : Fin 9, m1 (SBase + 23 + f.1) = pkt1 ⟨f.1, by omega⟩ := fun f => by
        fin_cases f <;> simp [m1, pkt1, mkPkt]
      have hm1_lt : ∀ a, a < SBase → m1 a = st.mem a := fun a ha => by
        simp [m1, show a ≠ SBase + 16 by omega, show a ≠ SBase + 20 by omega, show a ≠ SBase + 22 by omega,
          show a ≠ SBase + 23 by omega, show a ≠ SBase + 24 by omega, show a ≠ SBase + 25 by omega,
          show a ≠ SBase + 26 by omega, show a ≠ SBase + 27 by omega, show a ≠ SBase + 28 by omega,
          show a ≠ SBase + 29 by omega, show a ≠ SBase + 30 by omega, show a ≠ SBase + 31 by omega, hpres a ha]
      obtain ⟨kEP1, rEP1, m2, hkEP1, hrEP1_7, hm2_10, hm2_12, hm2_eq, dEP1⟩ :=
        emitPkt_step hw hEPSpec (SBase := SBase) (memBound := memBound) (bitPos := bp) (curPkts := curP) hAtEP1 hDisj hBPge (by
          have : 10 * w ≤ (1 + (if hasD then S else 0) + Ltail.length) * (10 * w) := Nat.le_mul_of_pos_left _ (by omega)
          omega) (by omega)
          { st with pc := pcEO + 77, regs := rA, mem := m1 } rfl hh hrA7
          (by simp [m1, hmBm]) (by change m1 (memBound + 7) = _; rw [hm1_lt _ (by omega)]; exact hmW)
          (by change m1 (memBound + 18) = _; rw [hm1_lt _ (by omega)]; exact hmWm1)
          (by simp [m1, hm12]) (by simp [m1, hm10]) pkt1 hm1Pkt
      have hm2_lt : ∀ a, a < SBase + 32 → a ≠ SBase + 10 → a ≠ SBase + 12 → m2 a = m1 a := fun a ha h10 h12 => by
        rw [hm2_eq a h10 h12, emitListMem_outside (by omega)]
      -- Step 3: `phase4EmitOrigB1` + Type-2 loop (`pcEO + 120 → pcEO`)
      have hPrepBoth := phase4EmitOrigPrep_spec hw hAtB1 hDisj hSBase st hh hmS rEP1 m2 hrEP1_7
        (fun a ha => by rw [hm2_lt a (by omega) (by omega) (by omega)]; exact hm1_lt a ha)
        (by rw [hm2_lt SBase (by omega) (by omega) (by omega)]; simp [m1, hmBm])
      have hPost : ∃ kP rP m3,
          kP ≤ (if hasD then 37 + (150 * w + 39) * S + 8 else 8) ∧
          rP 7 = BitVec.ofNat w SBase ∧
          m3 (SBase + 10) = BitVec.ofNat w (curP + (1 + if hasD then S else 0)) ∧
          m3 (SBase + 12) = BitVec.ofNat w (bp + (1 + if hasD then S else 0) * (10 * w)) ∧
          m3 (SBase + 16) = BitVec.ofNat w (q + 1) ∧
          m3 (SBase + 17) = BitVec.ofNat w nO ∧
          m3 (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * (q + 1)) ∧
          (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m3 a = emitListMem (bp + 10 * w) L2 m2 a) ∧
          DetExec prog kP { st with pc := pcEO + 120, regs := rEP1, mem := m2 } { st with pc := pcEO, regs := rP, mem := m3 } := by
        cases hHD : hasD with
        | false =>
          obtain ⟨rP, hrP7, dP⟩ := hPrepBoth.1 (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hHD])
          refine ⟨8, rP, m2, by simp, hrP7, by simpa using hm2_10, by simpa using hm2_12,
            by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1],
            by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hm17],
            by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1],
            fun a _ _ _ => by simp [L2, hHD, emitListMem_nil], dP⟩
        | true =>
          obtain ⟨rPr, hrPr7, dPrep⟩ := hPrepBoth.2 (by rw [hm2_lt _ (by omega) (by omega) (by omega)]; simp [m1, hHD])
          set mP : ℕ → BitVec w := fun a =>
            if a = SBase + 23 then BitVec.ofNat w 2
            else if SBase + 24 ≤ a ∧ a ≤ SBase + 30 then BitVec.ofNat w 0
            else if a = SBase + 18 then BitVec.ofNat w S
            else m2 a
          have hAddrBound : origX qf * S + S < 2 ^ w := by
            have hmul : 2 ^ (ν - s_exp) * 2 ^ s_exp = 2 ^ ν := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have hle : (origX qf + 1) * S ≤ 2 ^ ν := by
              calc (origX qf + 1) * S ≤ 2 ^ (ν - s_exp) * 2 ^ s_exp := Nat.mul_le_mul_right _ (hOrigX qf)
                _ = 2 ^ ν := hmul
            have : (origX qf + 1) * S = origX qf * S + S := by ring
            omega
          obtain ⟨kT2, rP, m3, hkT2, hrP7, hm3_10, hm3_12, hm3_16, hm3_17, hm3_20, hm3_eq, dT2⟩ :=
            phase4EmitOrigT2_spec hw hEPSpec hRDR D_orig hAtB1 hAtEP2 hAtJ2 hDisj hMemRD st hh hmRD hmW hmWm1 hmD hDZero
              S (origX qf * S) (curP + 1) (bp + 10 * w) hAddrBound (by omega)
              (by have : (1 + S + Ltail.length) * (10 * w) = 10 * w + S * (10 * w) + Ltail.length * (10 * w) := by ring
                  simp only [hHD, ↓reduceIte] at hBPLt'; omega)
              (by simp only [hHD, ↓reduceIte] at hCurLt'; omega)
              rPr mP hrPr7 (by simp [mP, hm2_10]) (by simp [mP, hm2_12]) (by simp [mP])
              (by simp [mP, hm2_lt (SBase + 22) (by omega) (by omega) (by omega), m1, hHD])
              (by simp [mP]) (fun k => by simp [mP, show SBase + 24 + k.1 ≠ SBase + 23 by omega,
                show SBase + 24 ≤ SBase + 24 + k.1 ∧ SBase + 24 + k.1 ≤ SBase + 30 by omega])
              (fun a ha => by simp [mP, show a ≠ SBase + 23 by omega, show ¬ (SBase + 24 ≤ a ∧ a ≤ SBase + 30) by omega,
                show a ≠ SBase + 18 by omega, hm2_lt a (by omega) (by omega) (by omega), hm1_lt a ha])
              (by simp [mP, hm2_lt SBase (by omega) (by omega) (by omega), m1, hmBm])
          refine ⟨37 + kT2, rP, m3, by simp; omega, hrP7,
            by rw [hm3_10]; simp; congr 1; omega,
            by rw [hm3_12]; simp; congr 1; ring,
            by rw [hm3_16]; simp [mP, hm2_lt (SBase + 16) (by omega) (by omega) (by omega), m1],
            by rw [hm3_17]; simp [mP, hm2_lt (SBase + 17) (by omega) (by omega) (by omega), m1, hm17],
            by rw [hm3_20]; simp [mP, hm2_lt (SBase + 20) (by omega) (by omega) (by omega), m1], ?_,
            dPrep.trans dT2⟩
          intro a h10 h12 hnt
          rw [hm3_eq a h10 h12 hnt]
          simp only [L2, hHD, ↓reduceIte]
          refine emitListMem_congr ?_
          simp [mP, show a ≠ SBase + 23 by intro h; exact hnt (by simp [isCellTemp, h]),
            show ¬ (SBase + 24 ≤ a ∧ a ≤ SBase + 30) by intro h; exact hnt (by simp [isCellTemp]; omega),
            show a ≠ SBase + 18 by intro h; exact hnt (by simp [isCellTemp, h])]
      obtain ⟨kP, rP, m3, hkP, hrP7, hm3_10, hm3_12, hm3_16, hm3_17, hm3_20, hm3_eq, dPost⟩ := hPost
      have hm3_13 : m3 (SBase + 13) = BitVec.ofNat w c := by
        rw [hm3_eq (SBase + 13) (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega),
            hm2_lt (SBase + 13) (by omega) (by omega) (by omega)]; simp [m1, hm13]
      have hm3_lt : ∀ a, a < SBase → m3 a = st.mem a := fun a ha => by
        rw [hm3_eq a (by omega) (by omega) (by simp [isCellTemp]; omega), emitListMem_outside (by omega),
            hm2_lt a (by omega) (by omega) (by omega)]; exact hm1_lt a ha
      have hm3_B : m3 SBase = BitVec.ofNat w memBound := by
        rw [hm3_eq SBase (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega),
            hm2_lt SBase (by omega) (by omega) (by omega)]; simp [m1, hmBm]
      have hBPnext : bp + (1 + if hasD then S else 0) * (10 * w) = bp + ([pkt1] ++ L2).length * (10 * w) := by rw [hLlen]
      have hRemBPLt : bp + (1 + if hasD then S else 0) * (10 * w) + Ltail.length * (10 * w) < 2 ^ w := by
        have : (1 + (if hasD then S else 0) + Ltail.length) * (10 * w) =
            (1 + if hasD then S else 0) * (10 * w) + Ltail.length * (10 * w) := by ring
        omega
      have hRemCurLt : curP + (1 + if hasD then S else 0) + Ltail.length < 2 ^ w := by omega
      obtain ⟨kRem, rF, mF, hkRem, hrF7, hmF10, hmF12, hmF20, hmF_eq, dRem⟩ :=
        ih (q + 1) (curP + (1 + if hasD then S else 0)) (bp + (1 + if hasD then S else 0) * (10 * w)) (by omega) (by omega)
          rP m3 hrP7 hm3_10 hm3_12 hm3_13 hm3_16 hm3_17 hm3_20 hm3_lt hm3_B hRemBPLt hRemCurLt
      change kRem ≤ (150 * w + 85) * Ltail.length + 10 at hkRem
      change mF (SBase + 10) = BitVec.ofNat w (curP + (1 + if hasD then S else 0) + Ltail.length) at hmF10
      change mF (SBase + 12) = BitVec.ofNat w (bp + (1 + if hasD then S else 0) * (10 * w) + Ltail.length * (10 * w)) at hmF12
      refine ⟨kA + kEP1 + kP + kRem, rF, mF, ?_, hrF7,
        by rw [hmF10, hLsplit, List.length_append, hLlen]; congr 1; omega,
        by rw [hmF12, hLsplit, List.length_append, hLlen]; congr 1; ring,
        hmF20, ?_, ((dOrigA.trans dEP1).trans dPost).trans dRem⟩
      · rw [hLsplit, List.length_append, hLlen]
        have hstep : kA + kEP1 + kP ≤ (150 * w + 85) * (1 + if hasD then S else 0) := by
          by_cases hHD : hasD = true
          · simp [hHD] at hkP ⊢
            have : (150 * w + 85) * (1 + S) = 150 * w + 85 + (150 * w + 85) * S := by ring
            have : (150 * w + 39) * S + 46 * S = (150 * w + 85) * S := by ring
            have : 46 ≤ 46 * S := Nat.le_mul_of_pos_right 46 hSpos
            omega
          · simp [hHD] at hkP ⊢; omega
        have : (150 * w + 85) * (1 + (if hasD then S else 0) + Ltail.length) =
            (150 * w + 85) * (1 + if hasD then S else 0) + (150 * w + 85) * Ltail.length := by ring
        omega
      · intro a h10 h12 hnt
        rw [hmF_eq a h10 h12 hnt, hLsplit, ← emitListMem_append (by omega), ← hBPnext]
        refine emitListMem_congr ?_
        rw [hm3_eq a h10 h12 hnt, ← emitListMem_append (by omega)]
        simp only [List.length_singleton, one_mul]
        refine emitListMem_congr ?_
        rw [hm2_eq a h10 h12]
        refine emitListMem_congr ?_
        simp [m1, show a ≠ SBase + 16 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 20 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 22 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 23 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 24 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 25 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 26 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 27 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 28 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 29 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 30 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 31 by intro h; exact hnt (by simp [isCellTemp, h])]
  have hL0Eq : (List.ofFn fun k : Fin nO =>
        let qf : Fin nO := ⟨0 + k.1, by omega⟩
        let hasD : Bool := decide (origV qf = 0 ∧ origX qf * S < R)
        mkPkt w 1 c (0 + k.1) (origV qf) (origX qf) (if hasD then 1 else 0) 0 0 0 ::
          if hasD then List.ofFn fun row : Fin S =>
            mkPkt w 2 0 0 0 0 0 0 0 (if origX qf * S + row.1 < R then D_orig (origX qf * S + row.1) else 0)
          else []).flatten =
      (List.ofFn fun q : Fin nO =>
        let hasD : Bool := decide (origV q = 0 ∧ origX q * S < R)
        mkPkt w 1 c q.1 (origV q) (origX q) (if hasD then 1 else 0) 0 0 0 ::
          if hasD then List.ofFn fun row : Fin S =>
            mkPkt w 2 0 0 0 0 0 0 0 (if origX q * S + row.1 < R then D_orig (origX q * S + row.1) else 0)
          else []).flatten := by
    congr 1; congr 1; funext k; simp only [zero_add]
  obtain ⟨steps, r', m', hst, hr7', hm10', hm12', hm20', hmEq, dAll⟩ :=
    hOrigLoop nO 0 curPkts bitPos (by omega) hBP r0 m0 hr0_7 hm0_10 hm0_12 hm0_13 hm0_16 hm0_17
      (by simpa using hm0_20) hm0_pres hm0_B (by rw [hL0Eq]; exact hBPLt) (by rw [hL0Eq]; exact hCurLt)
  rw [hL0Eq] at hst hm10' hm12' hmEq
  exact ⟨steps, r', m', hst, hr7', hm10', hm12', hm20', hmEq, dAll⟩

/-- `phase4EmitInit` (`pcEmit → pcEmit + 16`, `16` steps): loads `nO`, sets `curPtr := cp + 4`, `idx := 0`. -/
private lemma phase4EmitInit_spec {w : ℕ}
    {prog : RAMProgram} {pcEmit SBase cp nO : ℕ}
    (hAt : progAt prog pcEmit phase4EmitInit)
    (hSBw : SBase + 32 < 2 ^ w) (hCpLt : cp < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pcEmit) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hm14 : st.mem (SBase + 14) = BitVec.ofNat w cp)
    (hmCp0 : st.mem (cp + 0) = BitVec.ofNat w nO) :
    let m1 : ℕ → BitVec w := fun a =>
      if a = SBase + 16 then BitVec.ofNat w 0
      else if a = SBase + 17 then BitVec.ofNat w nO
      else if a = SBase + 20 then BitVec.ofNat w (cp + 4)
      else st.mem a
    ∃ r1, r1 7 = BitVec.ofNat w SBase ∧
      DetExec prog 16 st { st with pc := pcEmit + 16, regs := r1, mem := m1 } := by
  dsimp only
  set m1 : ℕ → BitVec w := fun a =>
    if a = SBase + 16 then BitVec.ofNat w 0
    else if a = SBase + 17 then BitVec.ofNat w nO
    else if a = SBase + 20 then BitVec.ofNat w (cp + 4)
    else st.mem a
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 14).length = 3)
  obtain ⟨h3, h⟩ := progAt_cons_peel h
  obtain ⟨h4, h⟩ := progAt_peel h (by rfl : (storeVar 17 1).length = 3)
  obtain ⟨h7, h⟩ := progAt_cons_peel h; obtain ⟨h8, h⟩ := progAt_cons_peel h
  obtain ⟨h9, h⟩ := progAt_peel h (by rfl : (storeVar 20 0).length = 3)
  obtain ⟨h12, h13⟩ := progAt_cons_peel h
  have d0 := detExec_loadVar (by decide) (by decide) h0 st hpc hh hr7 (by omega)
  set s1 := { st with pc := pcEmit + 3, regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 14))) 0 (st.mem (SBase + 14)) }
  have hs1r0 : s1.regs 0 = BitVec.ofNat w cp := by simp [s1, hm14]
  have d1 := detExec_loadMem (st := s1) hh h3
  set s2 := { s1 with pc := pcEmit + 4, regs := Function.update s1.regs 1 (s1.mem (s1.regs 0).toNat) }
  have hs2r1 : s2.regs 1 = BitVec.ofNat w nO := by
    dsimp only [s2]; rw [Function.update_self, hs1r0, bv_toNat_ofNat_lt hCpLt]; exact hmCp0
  have d2 := detExec_storeVar (by decide) h4 s2 rfl hh (by simpa [s2, s1] using hr7) (by omega)
  set s3 := { s2 with pc := pcEmit + 7, regs := Function.update s2.regs 6 (BitVec.ofNat w (SBase + 17)), mem := Function.update st.mem (SBase + 17) (s2.regs 1) }
  have d3 := detExec_loadImm (st := s3) hh h7
  set s4 := { s3 with pc := pcEmit + 8, regs := Function.update s3.regs 5 (BitVec.ofNat w 4) }
  have d4 := detExec_add (st := s4) hh h8
  set s5 := { s4 with pc := pcEmit + 9, regs := Function.update s4.regs 0 (s4.regs 0 + s4.regs 5) }
  have hs5r0 : s5.regs 0 = BitVec.ofNat w (cp + 4) := by
    have h0' : s4.regs 0 = BitVec.ofNat w cp := by simp [s4, s3, s2, hs1r0]
    dsimp only [s5]; rw [Function.update_self, h0']; simp [s4, bv_ofNat_add]
  have d5 := detExec_storeVar (by decide) h9 s5 rfl hh (by simpa [s5, s4, s3, s2, s1] using hr7) (by omega)
  set s6 := { s5 with pc := pcEmit + 12, regs := Function.update s5.regs 6 (BitVec.ofNat w (SBase + 20)), mem := Function.update s5.mem (SBase + 20) (s5.regs 0) }
  have d6 := detExec_loadImm (st := s6) hh h12
  set s7 := { s6 with pc := pcEmit + 13, regs := Function.update s6.regs 0 (BitVec.ofNat w 0) }
  have d7 := detExec_storeVar (by decide) h13 s7 rfl hh (by simpa [s7, s6, s5, s4, s3, s2, s1] using hr7) (by omega)
  have hm1Eq : Function.update s7.mem (SBase + 16) (s7.regs 0) = m1 := by
    funext a
    by_cases h16 : a = SBase + 16
    · subst h16; simp [s7, m1]
    · by_cases h20 : a = SBase + 20
      · subst h20; simp [s7, s6, hs5r0, m1]
      · by_cases h17 : a = SBase + 17
        · subst h17; simp [s7, s6, s5, s4, s3, hs2r1, m1]
        · simp [s7, s6, s5, s4, s3, m1, h16, h20, h17]
  refine ⟨Function.update s7.regs 6 (BitVec.ofNat w (SBase + 16)),
    by simp [s7, s6, s5, s4, s3, s2, s1, hr7], ?_⟩
  have dall := ((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7
  have hseq : { s7 with pc := pcEmit + 16, regs := Function.update s7.regs 6 (BitVec.ofNat w (SBase + 16)), mem := Function.update s7.mem (SBase + 16) (s7.regs 0) } =
      { st with pc := pcEmit + 16, regs := Function.update s7.regs 6 (BitVec.ofNat w (SBase + 16)), mem := m1 } := by
    cases st; dsimp only [s7, s6, s5, s4, s3, s2, s1]; rw [hm1Eq]
  exact hseq ▸ dall

/-- Full Phase 4b prefix (`phase4EmitPrefixProg`, len `472`): emits Types 1, 2, 3, 6 packets. -/
private lemma phase4EmitPrefix_spec {w : ℕ} (hw : 4 ≤ w)
    {emitPktProg : ℕ → RAMProgram}
    (hEPLen : ∀ pc, (emitPktProg pc).length = 43)
    (hEPSpec : ∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
      progAt prog pc₀ (emitPktProg pc₀) →
      memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
        st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
        st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
        ∀ (pkt : Fin 10 → BitVec w),
          (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
          ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
            DetExec prog steps st
              { st with
                pc := pc₀ + 43
                regs := regs'
                mem := fun a =>
                  if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                  else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                  else if _h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                    let d := a - bitPos
                    if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                    then BitVec.ofNat w 1 else 0
                  else st.mem a })
    {prog : RAMProgram} {pcEmit SBase memBound s_exp ν R R_D cp nO nA nI c curPkts bitPos : ℕ}
    (hsν : s_exp < ν) (hνw : ν < w) (hRDR : R_D ≤ R)
    (D_orig : ℕ → BitVec w)
    (origV origX : Fin nO → ℕ) (auxT : Fin nA → ℕ) (intW : Fin nI → ℕ)
    (hOrigV : ∀ q : Fin nO, origV q < 2 ^ w)
    (hOrigX : ∀ q : Fin nO, origX q < 2 ^ (ν - s_exp))
    (hAt : progAt prog pcEmit (phase4EmitPrefixProg emitPktProg pcEmit))
    (hDisj : memBound + 19 ≤ SBase) (hMemRD : memBound + R_D ≤ SBase)
    (hCpEnd : cp + 4 + 2 * nO + nA + nI ≤ memBound) (hBP : SBase + 32 ≤ bitPos)
    (st : RAMState w) (hpc : st.pc = pcEmit) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmRD : st.mem (memBound + 0) = BitVec.ofNat w R_D)
    (hmSExp : st.mem (memBound + 4) = BitVec.ofNat w s_exp)
    (hmS : st.mem (memBound + 5) = BitVec.ofNat w (2 ^ s_exp))
    (hmRcap : st.mem (memBound + 6) = BitVec.ofNat w (min R (2 ^ ν)))
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmWm1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hmD : ∀ a, a < R_D → st.mem (memBound + a) = D_orig a)
    (hDZero : ∀ a, R_D ≤ a → D_orig a = 0)
    (hmCp0 : st.mem (cp + 0) = BitVec.ofNat w nO)
    (hmCp1 : st.mem (cp + 1) = BitVec.ofNat w nA)
    (hmCp2 : st.mem (cp + 2) = BitVec.ofNat w nI)
    (hmOrig : ∀ q : Fin nO, st.mem (cp + 4 + 2 * q.1) = BitVec.ofNat w (origV q) ∧
      st.mem (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (origX q))
    (hmAux : ∀ a : Fin nA, st.mem (cp + 4 + 2 * nO + a.1) = BitVec.ofNat w (auxT a))
    (hmInt : ∀ b : Fin nI, st.mem (cp + 4 + 2 * nO + nA + b.1) = BitVec.ofNat w (intW b))
    (hm10 : st.mem (SBase + 10) = BitVec.ofNat w curPkts)
    (hm12 : st.mem (SBase + 12) = BitVec.ofNat w bitPos)
    (hm13 : st.mem (SBase + 13) = BitVec.ofNat w c)
    (hm14 : st.mem (SBase + 14) = BitVec.ofNat w cp) :
    let S := 2 ^ s_exp
    let L_orig : List (Fin 10 → BitVec w) := (List.ofFn fun q : Fin nO =>
      let hasD : Bool := decide (origV q = 0 ∧ origX q * S < R)
      mkPkt w 1 c q.1 (origV q) (origX q) (if hasD then 1 else 0) 0 0 0 ::
        if hasD then List.ofFn fun row : Fin S =>
          mkPkt w 2 0 0 0 0 0 0 0
            (if origX q * S + row.1 < R then D_orig (origX q * S + row.1) else 0)
        else []).flatten
    let L_aux : List (Fin 10 → BitVec w) :=
      List.ofFn fun a : Fin nA => mkPkt w 3 c a.1 (auxT a) 0 0 0 0 0
    let L_int : List (Fin 10 → BitVec w) :=
      List.ofFn fun b : Fin nI => mkPkt w 6 c b.1 (intW b) 0 0 0 0 0
    let L_pre : List (Fin 10 → BitVec w) := L_orig ++ L_aux ++ L_int
    bitPos + L_pre.length * (10 * w) < 2 ^ w → curPkts + L_pre.length < 2 ^ w →
    ∃ steps r' m',
      steps ≤ (150 * w + 85) * L_pre.length + 110 ∧
      r' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 10) = BitVec.ofNat w (curPkts + L_pre.length) ∧
      m' (SBase + 12) = BitVec.ofNat w (bitPos + L_pre.length * (10 * w)) ∧
      m' (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * nO + nA + nI) ∧
      m' (SBase + 21) = BitVec.ofNat w (cp + 4 + 2 * nO + nA) ∧
      m' (SBase + 24) = BitVec.ofNat w c ∧
      (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a →
        m' a = emitListMem bitPos L_pre st.mem a) ∧
      DetExec prog steps st { st with pc := pcEmit + 472, regs := r', mem := m' } := by
  dsimp only
  intro hBPLt hCurLt
  set S := 2 ^ s_exp
  set L_orig : List (Fin 10 → BitVec w) := (List.ofFn fun q : Fin nO =>
    let hasD : Bool := decide (origV q = 0 ∧ origX q * S < R)
    mkPkt w 1 c q.1 (origV q) (origX q) (if hasD then 1 else 0) 0 0 0 ::
      if hasD then List.ofFn fun row : Fin S =>
        mkPkt w 2 0 0 0 0 0 0 0
          (if origX q * S + row.1 < R then D_orig (origX q * S + row.1) else 0)
      else []).flatten
  set L_aux : List (Fin 10 → BitVec w) :=
    List.ofFn fun a : Fin nA => mkPkt w 3 c a.1 (auxT a) 0 0 0 0 0
  set L_int : List (Fin 10 → BitVec w) :=
    List.ofFn fun b : Fin nI => mkPkt w 6 c b.1 (intW b) 0 0 0 0 0
  have hLenAux : L_aux.length = nA := by simp [L_aux]
  have hLenInt : L_int.length = nI := by simp [L_int]
  have hLenPre : (L_orig ++ L_aux ++ L_int).length = L_orig.length + nA + nI := by
    simp only [List.length_append, hLenAux, hLenInt]
  rw [hLenPre] at hBPLt hCurLt
  obtain ⟨hAtInit, h⟩ := progAt_peel hAt phase4EmitInit_len
  obtain ⟨hAtOrig, h⟩ := progAt_peel h (phase4EmitOrig_len _ hEPLen _ _)
  obtain ⟨hAtAux, hAtInt⟩ := progAt_peel h (phase4EmitAux_len _ hEPLen _ _)
  -- Step 1: `phase4EmitInit` (`pcEmit → pcEmit + 16`)
  set m1 : ℕ → BitVec w := fun a =>
    if a = SBase + 16 then BitVec.ofNat w 0
    else if a = SBase + 17 then BitVec.ofNat w nO
    else if a = SBase + 20 then BitVec.ofNat w (cp + 4)
    else st.mem a
  obtain ⟨r1, hr1_7, dInit⟩ := phase4EmitInit_spec hAtInit (by omega) (by omega) st hpc hh hr7 hm14 hmCp0
  -- Step 2: `phase4EmitOrig` (`pcEmit + 16 → pcEmit + 261`)
  obtain ⟨kO, r2, m2, hkO, hr2_7, hm2_10, hm2_12, hm2_20, hm2_eq, dOrig⟩ :=
    phase4EmitOrig_spec hw hEPLen hEPSpec hsν hνw hRDR D_orig origV origX hOrigV hOrigX hAtOrig
      hDisj hMemRD (by omega) hBP st hh hmRD hmSExp hmS hmRcap hmW hmWm1 hmD hDZero hmOrig
      r1 m1 hr1_7
      (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hm10)
      (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hm12)
      (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hm13)
      (by simp [m1]) (by simp [m1]) (by simp [m1])
      (fun a ha => by simp [m1, show a ≠ SBase + 16 by omega, show a ≠ SBase + 17 by omega, show a ≠ SBase + 20 by omega])
      (by dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hmB)
      (by change bitPos + L_orig.length * (10 * w) < 2 ^ w
          have : L_orig.length * (10 * w) ≤ (L_orig.length + nA + nI) * (10 * w) := Nat.mul_le_mul_right _ (by omega)
          omega)
      (by change curPkts + L_orig.length < 2 ^ w; omega)
  change kO ≤ (150 * w + 85) * L_orig.length + 10 at hkO
  change m2 (SBase + 10) = BitVec.ofNat w (curPkts + L_orig.length) at hm2_10
  change m2 (SBase + 12) = BitVec.ofNat w (bitPos + L_orig.length * (10 * w)) at hm2_12
  have hm2_13 : m2 (SBase + 13) = BitVec.ofNat w c := by
    rw [hm2_eq (SBase + 13) (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega)]
    dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hm13
  have hm2_14 : m2 (SBase + 14) = BitVec.ofNat w cp := by
    rw [hm2_eq (SBase + 14) (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega)]
    dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hm14
  have hm2_pres : ∀ a, a < SBase → m2 a = st.mem a := fun a ha => by
    rw [hm2_eq a (by omega) (by omega) (by simp [isCellTemp]; omega), emitListMem_outside (by omega)]
    simp [m1, show a ≠ SBase + 16 by omega, show a ≠ SBase + 17 by omega, show a ≠ SBase + 20 by omega]
  have hm2_B : m2 SBase = BitVec.ofNat w memBound := by
    rw [hm2_eq SBase (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega)]
    dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hmB
  -- Step 3: `phase4EmitAux` (`pcEmit + 261 → pcEmit + 374`)
  obtain ⟨kA, r3, m3, hkA, hr3_7, hm3_10, hm3_12, hm3_20, hm3_24, hm3_27, hm3_28, hm3_29, hm3_30, hm3_31, hm3_eq, dAux⟩ :=
    phase4EmitAux_spec hw hEPLen hEPSpec (cp := cp) (auxBase := cp + 4 + 2 * nO) (nA := nA) (c := c)
      (curPkts := curPkts + L_orig.length) (bitPos := bitPos + L_orig.length * (10 * w))
      auxT hAtAux hDisj (by omega) (by omega) (by omega)
      (by have : (L_orig.length + nA + nI) * (10 * w) = L_orig.length * (10 * w) + nA * (10 * w) + nI * (10 * w) := by ring
          omega)
      (by omega)
      st hh hmB hmW hmWm1 hmCp1 hmAux r2 m2 hr2_7 hm2_10 hm2_12 hm2_13 hm2_14 hm2_20 hm2_pres hm2_B
  have hm3_14 : m3 (SBase + 14) = BitVec.ofNat w cp := by
    rw [hm3_eq (SBase + 14) (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega)]; exact hm2_14
  have hm3_pres : ∀ a, a < SBase → m3 a = st.mem a := fun a ha => by
    rw [hm3_eq a (by omega) (by omega) (by simp [isCellTemp]; omega), emitListMem_outside (by omega)]; exact hm2_pres a ha
  have hm3_B : m3 SBase = BitVec.ofNat w memBound := by
    rw [hm3_eq SBase (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega)]; exact hm2_B
  -- Step 4: `phase4EmitInt` (`pcEmit + 374 → pcEmit + 472`)
  obtain ⟨kI, r4, m4, hkI, hr4_7, hm4_10, hm4_12, hm4_20, hm4_21, hm4_24, hm4_eq, dInt⟩ :=
    phase4EmitInt_spec hw hEPLen hEPSpec (cp := cp) (intWBase := cp + 4 + 2 * nO + nA) (nI := nI) (c := c)
      (curPkts := curPkts + L_orig.length + nA) (bitPos := bitPos + L_orig.length * (10 * w) + nA * (10 * w))
      intW hAtInt hDisj (by omega) hCpEnd (by omega)
      (by have : (L_orig.length + nA + nI) * (10 * w) = L_orig.length * (10 * w) + nA * (10 * w) + nI * (10 * w) := by ring
          omega)
      (by omega)
      st hh hmB hmW hmWm1 hmCp2 hmInt r3 m3 hr3_7 hm3_10 hm3_12 hm3_14 hm3_20 hm3_24
      hm3_27 hm3_28 hm3_29 hm3_30 hm3_31 hm3_pres hm3_B
  refine ⟨16 + kO + kA + kI, r4, m4, ?_, hr4_7,
    by rw [hm4_10, hLenPre]; congr 1; omega,
    by rw [hm4_12, hLenPre]; congr 1; ring,
    hm4_20, hm4_21, hm4_24, ?_, ((dInit.trans dOrig).trans dAux).trans dInt⟩
  · rw [hLenPre]
    have hmulA : (150 * w + 32) * nA ≤ (150 * w + 85) * nA := Nat.mul_le_mul_right _ (by omega)
    have hmulI : (150 * w + 32) * nI ≤ (150 * w + 85) * nI := Nat.mul_le_mul_right _ (by omega)
    have hsum : (150 * w + 85) * (L_orig.length + nA + nI) =
        (150 * w + 85) * L_orig.length + (150 * w + 85) * nA + (150 * w + 85) * nI := by ring
    omega
  · intro a h10 h12 hnt
    rw [hm4_eq a h10 h12 hnt]
    have hbp12 : bitPos + L_orig.length * (10 * w) + nA * (10 * w) =
        bitPos + (L_orig ++ L_aux).length * (10 * w) := by
      simp only [List.length_append, hLenAux]; ring
    rw [hbp12, ← emitListMem_append (by omega)]
    refine emitListMem_congr ?_
    rw [hm3_eq a h10 h12 hnt, ← emitListMem_append (by omega)]
    refine emitListMem_congr ?_
    rw [hm2_eq a h10 h12 hnt]
    refine emitListMem_congr ?_
    simp [m1, show a ≠ SBase + 16 by intro h; exact hnt (by simp [isCellTemp, h]),
      show a ≠ SBase + 17 by intro h; exact hnt (by simp [isCellTemp, h]),
      show a ≠ SBase + 20 by intro h; exact hnt (by simp [isCellTemp, h])]

end SimpleOmega94.SpeedupRAMP4b

open SimpleOmega94 in
theorem solution :
    let progAt : RAMProgram → ℕ → RAMProgram → Prop := fun prog pc₀ sub =>
      ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]
    let detExec : ∀ {w : ℕ}, RAMProgram → ℕ → RAMState w → RAMState w → Prop :=
      fun {w} prog k =>
        Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
          (fun s₁ s₂ => s₁ = s₂)
          (fun _ ih s₁ s₂ =>
            s₁.halted = false ∧
            (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
            ih (ramStep prog s₁ false).1 s₂) k
    let mkPkt : (w : ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → BitVec w → (Fin 10 → BitVec w) :=
      fun w a0 a1 a2 a3 a4 a5 a6 a7 w8 f =>
        match f.1 with
        | 0 => BitVec.ofNat w a0 | 1 => BitVec.ofNat w a1 | 2 => BitVec.ofNat w a2
        | 3 => BitVec.ofNat w a3 | 4 => BitVec.ofNat w a4 | 5 => BitVec.ofNat w a5
        | 6 => BitVec.ofNat w a6 | 7 => BitVec.ofNat w a7 | 8 => w8 | _ => 0
    let isCellTemp : ℕ → ℕ → Prop := fun SBase a =>
      a = SBase + 16 ∨ a = SBase + 17 ∨ a = SBase + 18 ∨ (SBase + 20 ≤ a ∧ a ≤ SBase + 31)
    let emitListMem : ∀ {w : ℕ}, ℕ → List (Fin 10 → BitVec w) → (ℕ → BitVec w) → (ℕ → BitVec w) :=
      fun {w} bitPos L m a =>
        if _h : bitPos ≤ a ∧ a < bitPos + L.length * (10 * w) then
          let d := a - bitPos
          let k := d / (10 * w)
          let rem := d % (10 * w)
          if _h9 : rem < 9 * w then
            if ((L.getD k (fun _ => 0)) ⟨rem / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (rem % w)
            then BitVec.ofNat w 1 else 0
          else m a
        else m a
    ∃ phase4EmitPrefixProg : (ℕ → RAMProgram) → ℕ → RAMProgram,
      (∀ (emitPktProg : ℕ → RAMProgram),
        (∀ pc, (emitPktProg pc).length = 43) →
        ∀ pcEmit, (phase4EmitPrefixProg emitPktProg pcEmit).length = 472) ∧
      (∀ {w : ℕ} (_hw : 4 ≤ w)
        {emitPktProg : ℕ → RAMProgram},
        (∀ pc, (emitPktProg pc).length = 43) →
        (∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
          progAt prog pc₀ (emitPktProg pc₀) →
          memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
          ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
            st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
            st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
            st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
            ∀ (pkt : Fin 10 → BitVec w),
              (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
              ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
                detExec prog steps st
                  { st with
                    pc := pc₀ + 43
                    regs := regs'
                    mem := fun a =>
                      if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                      else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                      else if _h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                        let d := a - bitPos
                        if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                        then BitVec.ofNat w 1 else 0
                      else st.mem a }) →
        ∀ {prog : RAMProgram} {pcEmit SBase memBound s_exp ν R R_D cp nO nA nI c curPkts bitPos : ℕ},
          s_exp < ν → ν < w → R_D ≤ R →
          ∀ (D_orig : ℕ → BitVec w)
            (origV origX : Fin nO → ℕ) (auxT : Fin nA → ℕ) (intW : Fin nI → ℕ),
            (∀ q : Fin nO, origV q < 2 ^ w) →
            (∀ q : Fin nO, origX q < 2 ^ (ν - s_exp)) →
            progAt prog pcEmit (phase4EmitPrefixProg emitPktProg pcEmit) →
            memBound + 19 ≤ SBase → memBound + R_D ≤ SBase →
            cp + 4 + 2 * nO + nA + nI ≤ memBound → SBase + 32 ≤ bitPos →
            ∀ (st : RAMState w), st.pc = pcEmit → st.halted = false →
              st.regs 7 = BitVec.ofNat w SBase →
              st.mem SBase = BitVec.ofNat w memBound →
              st.mem (memBound + 0) = BitVec.ofNat w R_D →
              st.mem (memBound + 4) = BitVec.ofNat w s_exp →
              st.mem (memBound + 5) = BitVec.ofNat w (2 ^ s_exp) →
              st.mem (memBound + 6) = BitVec.ofNat w (min R (2 ^ ν)) →
              st.mem (memBound + 7) = BitVec.ofNat w w →
              st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
              (∀ a, a < R_D → st.mem (memBound + a) = D_orig a) →
              (∀ a, R_D ≤ a → D_orig a = 0) →
              st.mem (cp + 0) = BitVec.ofNat w nO →
              st.mem (cp + 1) = BitVec.ofNat w nA →
              st.mem (cp + 2) = BitVec.ofNat w nI →
              (∀ q : Fin nO,
                st.mem (cp + 4 + 2 * q.1) = BitVec.ofNat w (origV q) ∧
                st.mem (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (origX q)) →
              (∀ a : Fin nA, st.mem (cp + 4 + 2 * nO + a.1) = BitVec.ofNat w (auxT a)) →
              (∀ b : Fin nI, st.mem (cp + 4 + 2 * nO + nA + b.1) = BitVec.ofNat w (intW b)) →
              st.mem (SBase + 10) = BitVec.ofNat w curPkts →
              st.mem (SBase + 12) = BitVec.ofNat w bitPos →
              st.mem (SBase + 13) = BitVec.ofNat w c →
              st.mem (SBase + 14) = BitVec.ofNat w cp →
              let S := 2 ^ s_exp
              let L_orig : List (Fin 10 → BitVec w) := (List.ofFn fun q : Fin nO =>
                let hasD : Bool := decide (origV q = 0 ∧ origX q * S < R)
                mkPkt w 1 c q.1 (origV q) (origX q) (if hasD then 1 else 0) 0 0 0 ::
                  if hasD then List.ofFn fun row : Fin S =>
                    mkPkt w 2 0 0 0 0 0 0 0
                      (if origX q * S + row.1 < R then D_orig (origX q * S + row.1) else 0)
                  else []).flatten
              let L_aux : List (Fin 10 → BitVec w) :=
                List.ofFn fun a : Fin nA => mkPkt w 3 c a.1 (auxT a) 0 0 0 0 0
              let L_int : List (Fin 10 → BitVec w) :=
                List.ofFn fun b : Fin nI => mkPkt w 6 c b.1 (intW b) 0 0 0 0 0
              let L_pre : List (Fin 10 → BitVec w) := L_orig ++ L_aux ++ L_int
              bitPos + L_pre.length * (10 * w) < 2 ^ w → curPkts + L_pre.length < 2 ^ w →
              ∃ steps r' m',
                steps ≤ (150 * w + 85) * L_pre.length + 110 ∧
                r' 7 = BitVec.ofNat w SBase ∧
                m' (SBase + 10) = BitVec.ofNat w (curPkts + L_pre.length) ∧
                m' (SBase + 12) = BitVec.ofNat w (bitPos + L_pre.length * (10 * w)) ∧
                m' (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * nO + nA + nI) ∧
                m' (SBase + 21) = BitVec.ofNat w (cp + 4 + 2 * nO + nA) ∧
                m' (SBase + 24) = BitVec.ofNat w c ∧
                (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a →
                  m' a = emitListMem bitPos L_pre st.mem a) ∧
                detExec prog steps st { st with pc := pcEmit + 472, regs := r', mem := m' }) := by
  refine ⟨SpeedupRAMP4b.phase4EmitPrefixProg, SpeedupRAMP4b.phase4EmitPrefixProg_len, ?_⟩
  intro w hw emitPktProg hEPLen hEPSpec prog pcEmit SBase memBound s_exp ν R R_D cp nO nA nI c curPkts bitPos
    hsν hνw hRDR D_orig origV origX auxT intW hOrigV hOrigX hAt hDisj hMemRD hCpEnd hBP st hpc hh hr7 hmB
    hmRD hmSExp hmS hmRcap hmW hmWm1 hmD hDZero hmCp0 hmCp1 hmCp2 hmOrig hmAux hmInt hm10 hm12 hm13 hm14
  dsimp only
  intro hBPLt hCurLt
  exact SpeedupRAMP4b.phase4EmitPrefix_spec hw hEPLen hEPSpec hsν hνw hRDR D_orig origV origX auxT intW
    hOrigV hOrigX hAt hDisj hMemRD hCpEnd hBP st hpc hh hr7 hmB hmRD hmSExp hmS hmRcap hmW hmWm1 hmD hDZero
    hmCp0 hmCp1 hmCp2 hmOrig hmAux hmInt hm10 hm12 hm13 hm14 hBPLt hCurLt
