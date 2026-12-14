-- Prove2me | solution 1 for SimpleOmega94.speedup_ram_p4a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T19:08:56.945649+00:00
-- url     : https://prove2.me/submissions/c1cdd0be-09b3-46b9-bc38-20f3fa556660

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.SpeedupRAMP4a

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

/-! ## Section 2: Phase 4 Program Definitions, Lengths, and Splits -/

/-- Phase 4 cell loop header (`pc4 .. pc4 + 31`, len `32`):
if `c < numCells` loads `cp := mem[cellRecPtr + c]` into `SBase + 14` and falls through to `pc4 + 32`;
if `c = numCells` and `0 < slot + curPkts` sets `isFinal := 1` and jumps to `pc5`; else jumps to `pc6`. -/
private def phase4HeadProg (pc4 pc5 pc6 : ℕ) : RAMProgram :=
  loadVar 0 13 ++
  (loadVar 1 1 ++
  (.branchLt 0 1 (pc4 + 24) ::
  (loadVar 0 9 ++
  (loadVar 1 10 ++
  (.add 0 0 1 :: .loadImm 1 0 :: .branchLt 1 0 (pc4 + 19) ::
  (jmp pc6 ++
  (.loadImm 0 1 ::
  (storeVar 19 0 ++
  (.branchLt 1 0 pc5 ::
  (loadVar 1 4 ++
  (.add 1 1 0 :: .loadMem 0 1 ::
  storeVar 14 0)))))))))))

/-- Phase 4 size init (len `25`): `limit := nO`, `sz_c := nA + nI`, `curPtr := cp + 4`, `q := 0`. -/
private def phase4SizeInit : RAMProgram :=
  loadVar 0 14 ++
  (.loadMem 1 0 ::
  (storeVar 17 1 ++
  (.loadImm 5 1 :: .add 0 0 5 :: .loadMem 2 0 :: .add 0 0 5 :: .loadMem 3 0 :: .add 2 2 3 ::
  (storeVar 15 2 ++
  (.loadImm 5 2 :: .add 0 0 5 ::
  (storeVar 20 0 ++
  (.loadImm 0 0 ::
  storeVar 16 0)))))))

/-- Phase 4 size Orig loop (len `55`): adds `∑ q < nO, (1 + if hasD then S else 0)` to `sz_c`. -/
private def phase4SizeOrig (pcSizeO : ℕ) : RAMProgram :=
  loadVar 0 16 ++
  (loadVar 1 17 ++
  (.branchLt 0 1 (pcSizeO + 10) ::
  (jmp (pcSizeO + 55) ++
  (loadVar 2 20 ++
  (.loadMem 3 2 :: .loadImm 5 1 :: .add 2 2 5 :: .loadMem 4 2 :: .add 2 2 5 ::
  (storeVar 20 2 ++
  (.add 0 0 5 ::
  (storeVar 16 0 ++
  (loadVar 0 15 ++
  (.add 0 0 5 :: .loadImm 1 0 :: .branchLt 1 3 (pcSizeO + 49) ::
  (loadTape 1 4 ++
  (.shl 4 4 1 ::
  (loadTape 1 6 ++
  (.branchLt 4 1 (pcSizeO + 44) ::
  (jmp (pcSizeO + 49) ++
  (loadTape 1 5 ++
  (.add 0 0 1 ::
  (storeVar 15 0 ++
  jmp pcSizeO))))))))))))))))))

/-- Phase 4 size mid (len `25`): sets `limit := nT`, `curPtr := attBase`, `j' := 0`. -/
private def phase4SizeMid : RAMProgram :=
  loadVar 0 14 ++
  (.loadImm 5 1 :: .add 0 0 5 :: .loadMem 1 0 :: .add 0 0 5 :: .loadMem 2 0 ::
   .add 0 0 5 :: .loadMem 3 0 ::
  (storeVar 17 3 ++
  (loadVar 4 20 ++
  (.add 4 4 1 :: .add 4 4 2 ::
  (storeVar 20 4 ++
  (.loadImm 0 0 ::
  storeVar 16 0))))))

/-- Phase 4 size Att loop (len `63`): adds `∑ j' < nT, (if f5 = 0 then 1 else (aw + w - 1) / w)` to `sz_c`. -/
private def phase4SizeAtt (pcSizeA : ℕ) : RAMProgram :=
  loadVar 0 16 ++
  (loadVar 1 17 ++
  (.branchLt 0 1 (pcSizeA + 10) ::
  (jmp (pcSizeA + 63) ++
  (.loadImm 5 1 :: .add 0 0 5 ::
  (storeVar 16 0 ++
  (loadVar 2 20 ++
  (.loadImm 5 5 :: .add 3 2 5 :: .loadMem 4 3 :: .loadImm 5 1 :: .add 3 3 5 ::
   .loadMem 1 3 :: .add 3 3 5 ::
  (storeVar 20 3 ++
  (loadVar 0 15 ++
  (.loadImm 3 0 :: .branchLt 3 4 (pcSizeA + 37) :: .add 0 0 5 ::
  (jmp (pcSizeA + 57) ++
  (loadVar 2 3 ++
  (.add 2 2 1 :: .loadMem 1 2 ::
  (loadTape 2 7 ++
  (.loadImm 4 1 :: .branchLt 3 1 (pcSizeA + 51) ::
  (jmp (pcSizeA + 57) ++
  (.add 0 0 4 :: .branchLt 1 2 (pcSizeA + 57) :: .sub 1 1 2 ::
  (jmp (pcSizeA + 47) ++
  (storeVar 15 0 ++
  jmp pcSizeA)))))))))))))))))))

private def phase4SizeProg (pcSize : ℕ) : RAMProgram :=
  phase4SizeInit ++
  (phase4SizeOrig (pcSize + 25) ++
  (phase4SizeMid ++
  phase4SizeAtt (pcSize + 105)))

/-- Phase 4 bin-packing check (len `72`): fits → `pcBin + 72`; next slot → `pcBin + 72`;
full batch → `isFinal := 0`, `jmp pc5` (returning to `pcBin + 56`, resetting batch pointers). -/
private def phase4BinCheckProg (pcBin pc5 : ℕ) : RAMProgram :=
  loadVar 0 10 ++
  (loadVar 1 15 ++
  (.add 0 0 1 ::
  (loadTape 2 9 ++
  (.branchLt 2 0 (pcBin + 15) ::
  (jmp (pcBin + 72) ++
  (loadVar 0 9 ++
  (.loadImm 1 1 :: .add 0 0 1 ::
  (loadTape 2 10 ++
  (.branchLt 0 2 (pcBin + 32) :: .loadImm 0 0 ::
  (storeVar 19 0 ++
  (jmp pc5 ++
  (storeVar 9 0 ++
  (loadVar 1 11 ++
  (loadTape 2 8 ++
  (.add 1 1 2 ::
  (storeVar 11 1 ++
  (storeVar 12 1 ++
  (.loadImm 0 0 ::
  (storeVar 10 0 ++
  (jmp (pcBin + 72) ++
  (.loadImm 0 0 ::
  (storeVar 9 0 ++
  (storeVar 10 0 ++
  (loadVar 1 6 ++
  (storeVar 11 1 ++
  storeVar 12 1)))))))))))))))))))))))))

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

private def phase4EmitAttInit : RAMProgram :=
  loadVar 0 14 ++
  (.loadImm 5 3 :: .add 0 0 5 :: .loadMem 1 0 ::
  (storeVar 17 1 ++
  (.loadImm 0 0 ::
  storeVar 16 0)))

private def phase4EmitAttHead (pcTLoop pcT5 pcDone : ℕ) : RAMProgram :=
  loadVar 0 16 ++
  (loadVar 1 17 ++
  (.branchLt 0 1 (pcTLoop + 10) ::
  (jmp pcDone ++
  (.loadImm 5 1 :: .add 0 0 5 ::
  (storeVar 16 0 ++
  (loadVar 2 20 ++
  (.loadMem 0 2 ::
  (storeVar 25 0 ++
  (.add 2 2 5 :: .loadMem 0 2 ::
  (storeVar 26 0 ++
  (.add 2 2 5 :: .loadMem 0 2 ::
  (storeVar 27 0 ++
  (.add 2 2 5 :: .loadMem 0 2 ::
  (storeVar 28 0 ++
  (.add 2 2 5 :: .loadMem 0 2 ::
  (storeVar 29 0 ++
  (.add 2 2 5 :: .loadMem 3 2 :: .add 2 2 5 :: .loadMem 4 2 :: .add 2 2 5 ::
  (storeVar 20 2 ++
  (.loadImm 0 0 :: .branchLt 0 3 pcT5 :: .loadImm 0 4 ::
  (storeVar 23 0 ++
  (storeVar 30 4 ++
  (loadVar 1 21 ++
  (.add 1 1 4 :: .loadMem 0 1 ::
  storeVar 31 0)))))))))))))))))))))))

private def phase4EmitT5A (pcTLoop pcT5 : ℕ) : RAMProgram :=
  .loadImm 0 5 ::
  (storeVar 23 0 ++
  (loadVar 1 3 ++
  (.add 1 1 4 :: .loadMem 0 1 ::
  (storeVar 18 0 ++
  (.loadImm 2 32 :: .add 2 7 2 :: .add 2 2 4 :: .loadMem 1 2 ::
  (loadVar 2 5 ++
  (.add 2 2 1 ::
  (storeVar 22 2 ++
  (loadVar 0 18 ++
  (.loadImm 1 0 :: .branchLt 1 0 (pcT5 + 31) ::
  (jmp pcTLoop ++
  (loadTape 2 7 ++
  (.branchLt 0 2 (pcT5 + 40) :: .add 3 2 1 ::
  (jmp (pcT5 + 41) ++
  (.add 3 0 1 ::
  (storeVar 30 3 ++
  (loadVar 2 22 ++
  (.loadMem 0 2 ::
  storeVar 31 0))))))))))))))))))

private def phase4EmitT5B (pcT5 : ℕ) : RAMProgram :=
  loadVar 3 30 ++
  (loadVar 0 18 ++
  (.sub 0 0 3 ::
  (storeVar 18 0 ++
  (loadVar 0 29 ++
  (.add 0 0 3 ::
  (storeVar 29 0 ++
  (loadVar 2 22 ++
  (.loadImm 5 1 :: .add 2 2 5 ::
  (storeVar 22 2 ++
  jmp (pcT5 + 23))))))))))

private def phase4CellDone (pc4 : ℕ) : RAMProgram :=
  loadVar 0 13 ++
  (.loadImm 5 1 :: .add 0 0 5 ::
  (storeVar 13 0 ++
  jmp pc4))

private def phase4EmitAtt (emitPktProg : ℕ → RAMProgram) (pcEAtt pc4 : ℕ) : RAMProgram :=
  let pcTLoop := pcEAtt + 13
  let pcT5 := pcTLoop + 113
  let pcDone := pcT5 + 122
  phase4EmitAttInit ++
  (phase4EmitAttHead pcTLoop pcT5 pcDone ++
  (emitPktProg (pcTLoop + 67) ++
  (jmp pcTLoop ++
  (phase4EmitT5A pcTLoop pcT5 ++
  (emitPktProg (pcT5 + 51) ++
  (phase4EmitT5B pcT5 ++
  phase4CellDone pc4))))))

private def phase4EmitProg (emitPktProg : ℕ → RAMProgram) (pcEmit pc4 : ℕ) : RAMProgram :=
  let pcEO := pcEmit + 16
  let pcEAux := pcEO + 245
  let pcEInt := pcEAux + 113
  let pcEAtt := pcEInt + 98
  phase4EmitInit ++
  (phase4EmitOrig emitPktProg pcEO pcEAux ++
  (phase4EmitAux emitPktProg pcEAux pcEInt ++
  (phase4EmitInt emitPktProg pcEInt pcEAtt ++
  phase4EmitAtt emitPktProg pcEAtt pc4)))

/-- Complete Phase 4 program (`pc4 .. pc4 + 1002`, length `1003`). -/
private def phase4Prog (emitPktProg : ℕ → RAMProgram) (pc4 pc5 pc6 : ℕ) : RAMProgram :=
  phase4HeadProg pc4 pc5 pc6 ++
  (phase4SizeProg (pc4 + 32) ++
  (phase4BinCheckProg (pc4 + 200) pc5 ++
  phase4EmitProg emitPktProg (pc4 + 272) pc4))

private lemma phase4HeadProg_len (pc4 pc5 pc6 : ℕ) : (phase4HeadProg pc4 pc5 pc6).length = 32 := by
  simp only [phase4HeadProg, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, jmp]
private lemma phase4SizeInit_len : phase4SizeInit.length = 25 := by
  simp only [phase4SizeInit, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar]
private lemma phase4SizeOrig_len (pc : ℕ) : (phase4SizeOrig pc).length = 55 := by
  simp only [phase4SizeOrig, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, loadTape, jmp]
private lemma phase4SizeMid_len : phase4SizeMid.length = 25 := by
  simp only [phase4SizeMid, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar]
private lemma phase4SizeAtt_len (pc : ℕ) : (phase4SizeAtt pc).length = 63 := by
  simp only [phase4SizeAtt, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, loadTape, jmp]
private lemma phase4SizeProg_len (pc : ℕ) : (phase4SizeProg pc).length = 168 := by
  simp only [phase4SizeProg, List.length_append, phase4SizeInit_len, phase4SizeOrig_len, phase4SizeMid_len, phase4SizeAtt_len]
private lemma phase4BinCheckProg_len (pcBin pc5 : ℕ) : (phase4BinCheckProg pcBin pc5).length = 72 := by
  simp only [phase4BinCheckProg, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, loadTape, jmp]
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
private lemma phase4EmitAttInit_len : phase4EmitAttInit.length = 13 := by
  simp only [phase4EmitAttInit, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar]
private lemma phase4EmitAttHead_len (pc1 pc2 pc3 : ℕ) : (phase4EmitAttHead pc1 pc2 pc3).length = 67 := by
  simp only [phase4EmitAttHead, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, jmp]
private lemma phase4EmitT5A_len (pc1 pc2 : ℕ) : (phase4EmitT5A pc1 pc2).length = 51 := by
  simp only [phase4EmitT5A, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, loadTape, jmp]
private lemma phase4EmitT5B_len (pc : ℕ) : (phase4EmitT5B pc).length = 28 := by
  simp only [phase4EmitT5B, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, jmp]
private lemma phase4CellDone_len (pc : ℕ) : (phase4CellDone pc).length = 11 := by
  simp only [phase4CellDone, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, jmp]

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

private lemma phase4EmitAtt_len (emitPktProg : ℕ → RAMProgram) (hEP : ∀ pc, (emitPktProg pc).length = 43)
    (pcEAtt pc4 : ℕ) : (phase4EmitAtt emitPktProg pcEAtt pc4).length = 259 := by
  simp only [phase4EmitAtt, List.length_append, phase4EmitAttInit_len, phase4EmitAttHead_len,
    phase4EmitT5A_len, phase4EmitT5B_len, phase4CellDone_len, hEP, jmp, List.length_cons, List.length_nil]

private lemma phase4EmitProg_len (emitPktProg : ℕ → RAMProgram) (hEP : ∀ pc, (emitPktProg pc).length = 43)
    (pcEmit pc4 : ℕ) : (phase4EmitProg emitPktProg pcEmit pc4).length = 731 := by
  simp only [phase4EmitProg, List.length_append, phase4EmitInit_len, phase4EmitOrig_len _ hEP,
    phase4EmitAux_len _ hEP, phase4EmitInt_len _ hEP, phase4EmitAtt_len _ hEP]

private lemma phase4Prog_len (emitPktProg : ℕ → RAMProgram) (hEP : ∀ pc, (emitPktProg pc).length = 43)
    (pc4 pc5 pc6 : ℕ) : (phase4Prog emitPktProg pc4 pc5 pc6).length = 1003 := by
  simp only [phase4Prog, List.length_append, phase4HeadProg_len, phase4SizeProg_len,
    phase4BinCheckProg_len, phase4EmitProg_len _ hEP]

/-! ## Section 3: Deterministic Specs for `phase4Head`, `phase4Size`, and `phase4BinCheck` -/

/-- `phase4HeadProg` case `c < numCells`: loads `cp = mem[cellRecPtr + c]` into `SBase + 14` in `15` steps. -/
private lemma phase4Head_lt {w : ℕ} {prog : RAMProgram}
    {pc4 pc5 pc6 SBase c numCells cellRecPtr cp : ℕ}
    (hAt : progAt prog pc4 (phase4HeadProg pc4 pc5 pc6))
    (hSBase : SBase + 32 < 2 ^ w) (hc : c < numCells) (hNC : numCells < 2 ^ w)
    (hCRP : cellRecPtr + numCells < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pc4) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmC : st.mem (SBase + 13) = BitVec.ofNat w c)
    (hmNC : st.mem (SBase + 1) = BitVec.ofNat w numCells)
    (hmCRP : st.mem (SBase + 4) = BitVec.ofNat w cellRecPtr)
    (hmCp : st.mem (cellRecPtr + c) = BitVec.ofNat w cp) :
    ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog 15 st
        { st with pc := pc4 + 32, regs := regs', mem := Function.update st.mem (SBase + 14) (BitVec.ofNat w cp) } := by
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 13).length = 3)
  obtain ⟨h1, h⟩ := progAt_peel h (by rfl : (loadVar 1 1).length = 3)
  obtain ⟨hbr, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadVar 0 9).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadVar 1 10).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp pc6).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 19 0).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨h24, h⟩ := progAt_peel h (by rfl : (loadVar 1 4).length = 3)
  obtain ⟨h27, h⟩ := progAt_cons_peel h; obtain ⟨h28, h29⟩ := progAt_cons_peel h
  have d0 := detExec_loadVar (by decide) (by decide) h0 st hpc hh hr7 (by omega)
  set s1 := { st with pc := pc4 + 3, regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 13))) 0 (st.mem (SBase + 13)) }
  have hs1r7 : s1.regs 7 = BitVec.ofNat w SBase := by simp [s1, hr7]
  have d1 := detExec_loadVar (by decide) (by decide) h1 s1 rfl hh hs1r7 (by omega)
  set s2 := { s1 with pc := pc4 + 3 + 3, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 1))) 1 (s1.mem (SBase + 1)) }
  have hs2r0 : s2.regs 0 = BitVec.ofNat w c := by simp [s2, s1, hmC]
  have hs2r1 : s2.regs 1 = BitVec.ofNat w numCells := by simp [s2, s1, hmNC]
  have hs2r7 : s2.regs 7 = BitVec.ofNat w SBase := by simp [s2, hs1r7]
  have d2 : DetExec prog 1 s2 { s2 with pc := pc4 + 24 } :=
    detExec_branchLt_true hh (by simpa [s2, add_assoc] using hbr)
      (by rw [hs2r0, hs2r1, bv_toNat_ofNat_lt (by omega), bv_toNat_ofNat_lt hNC]; exact hc)
  have h24' : progAt prog (pc4 + 24) (loadVar 1 4) := by simpa [add_assoc] using h24
  have d3 := detExec_loadVar (by decide) (by decide) h24' { s2 with pc := pc4 + 24 } rfl hh hs2r7 (by omega)
  set s4 := { s2 with pc := pc4 + 24 + 3, regs := Function.update (Function.update s2.regs 6 (BitVec.ofNat w (SBase + 4))) 1 (s2.mem (SBase + 4)) }
  have hs4r0 : s4.regs 0 = BitVec.ofNat w c := by simp [s4, hs2r0]
  have hs4r1 : s4.regs 1 = BitVec.ofNat w cellRecPtr := by simp [s4, s2, s1, hmCRP]
  have hs4r7 : s4.regs 7 = BitVec.ofNat w SBase := by simp [s4, hs2r7]
  have d4 := detExec_add (st := s4) hh (by simpa [s4, add_assoc] using h27)
  set s5 := { s4 with pc := pc4 + 24 + 3 + 1, regs := Function.update s4.regs 1 (s4.regs 1 + s4.regs 0) }
  have hs5r1 : s5.regs 1 = BitVec.ofNat w (cellRecPtr + c) := by simp [s5, hs4r1, hs4r0, bv_ofNat_add]
  have hs5r7 : s5.regs 7 = BitVec.ofNat w SBase := by simp [s5, hs4r7]
  have d5 := detExec_loadMem (st := s5) hh (by simpa [s5, add_assoc] using h28)
  set s6 := { s5 with pc := pc4 + 24 + 3 + 1 + 1, regs := Function.update s5.regs 0 (s5.mem (s5.regs 1).toNat) }
  have hs6r0 : s6.regs 0 = BitVec.ofNat w cp := by
    simp only [s6, Function.update_self, hs5r1, bv_toNat_ofNat_lt (by omega : cellRecPtr + c < 2 ^ w)]
    exact hmCp
  have hs6r7 : s6.regs 7 = BitVec.ofNat w SBase := by simp [s6, hs5r7]
  have h29' : progAt prog (pc4 + 24 + 3 + 1 + 1) (storeVar 14 0) := progAt_rw _ h29 (by omega)
  have d6 := detExec_storeVar (by decide) h29' s6 rfl hh hs6r7 (by omega)
  refine ⟨Function.update s6.regs 6 (BitVec.ofNat w (SBase + 14)), by simp [hs6r7], ?_⟩
  have dall := (((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6
  have heq : { s6 with pc := pc4 + 24 + 3 + 1 + 1 + 3, regs := Function.update s6.regs 6 (BitVec.ofNat w (SBase + 14)), mem := Function.update s6.mem (SBase + 14) (s6.regs 0) } =
      { st with pc := pc4 + 32, regs := Function.update s6.regs 6 (BitVec.ofNat w (SBase + 14)), mem := Function.update st.mem (SBase + 14) (BitVec.ofNat w cp) } := by
    cases st; dsimp only; rw [hs6r0]
  exact heq ▸ dall

/-- `phase4HeadProg` case `c = numCells` and `slot = 0 ∧ curPkts = 0`: jumps to `pc6` in `19` steps. -/
private lemma phase4Head_done_empty {w : ℕ} (hw : 1 ≤ w) {prog : RAMProgram}
    {pc4 pc5 pc6 SBase numCells : ℕ}
    (hAt : progAt prog pc4 (phase4HeadProg pc4 pc5 pc6))
    (hSBase : SBase + 32 < 2 ^ w) (hNC : numCells < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pc4) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmC : st.mem (SBase + 13) = BitVec.ofNat w numCells)
    (hmNC : st.mem (SBase + 1) = BitVec.ofNat w numCells)
    (hmSlot : st.mem (SBase + 9) = BitVec.ofNat w 0)
    (hmCur : st.mem (SBase + 10) = BitVec.ofNat w 0) :
    ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog 19 st { st with pc := pc6, regs := regs' } := by
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 13).length = 3)
  obtain ⟨h1, h⟩ := progAt_peel h (by rfl : (loadVar 1 1).length = 3)
  obtain ⟨hbr1, h⟩ := progAt_cons_peel h
  obtain ⟨h7, h⟩ := progAt_peel h (by rfl : (loadVar 0 9).length = 3)
  obtain ⟨h10, h⟩ := progAt_peel h (by rfl : (loadVar 1 10).length = 3)
  obtain ⟨h13, h⟩ := progAt_cons_peel h; obtain ⟨h14, h⟩ := progAt_cons_peel h
  obtain ⟨hbr2, h⟩ := progAt_cons_peel h
  obtain ⟨h16, _⟩ := progAt_peel h (by rfl : (jmp pc6).length = 3)
  have d0 := detExec_loadVar (by decide) (by decide) h0 st hpc hh hr7 (by omega)
  set s1 := { st with pc := pc4 + 3, regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 13))) 0 (st.mem (SBase + 13)) }
  have d1 := detExec_loadVar (by decide) (by decide) h1 s1 rfl hh (by simpa [s1] using hr7) (by omega)
  set s2 := { s1 with pc := pc4 + 3 + 3, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 1))) 1 (s1.mem (SBase + 1)) }
  have d2 := detExec_branchLt_false (st := s2) hh (by simpa [s2, add_assoc] using hbr1)
    (by simp [s2, s1, hmC, hmNC, bv_toNat_ofNat_lt hNC])
  have d3 := detExec_loadVar (by decide) (by decide) h7 { s2 with pc := pc4 + 3 + 3 + 1 } rfl hh (by simpa [s2, s1] using hr7) (by omega)
  set s4 := { s2 with pc := pc4 + 3 + 3 + 1 + 3, regs := Function.update (Function.update s2.regs 6 (BitVec.ofNat w (SBase + 9))) 0 (s2.mem (SBase + 9)) }
  have d4 := detExec_loadVar (by decide) (by decide) h10 s4 rfl hh (by simpa [s4, s2, s1] using hr7) (by omega)
  set s5 := { s4 with pc := pc4 + 3 + 3 + 1 + 3 + 3, regs := Function.update (Function.update s4.regs 6 (BitVec.ofNat w (SBase + 10))) 1 (s4.mem (SBase + 10)) }
  have d5 := detExec_add (st := s5) hh (by simpa [s5] using h13)
  set s6 := { s5 with pc := pc4 + 3 + 3 + 1 + 3 + 3 + 1, regs := Function.update s5.regs 0 (s5.regs 0 + s5.regs 1) }
  have d6 := detExec_loadImm (st := s6) hh (by simpa [s6] using h14)
  set s7 := { s6 with pc := pc4 + 3 + 3 + 1 + 3 + 3 + 1 + 1, regs := Function.update s6.regs 1 (BitVec.ofNat w 0) }
  have hs7r0 : s7.regs 0 = BitVec.ofNat w 0 := by simp [s7, s6, s5, s4, s2, s1, hmSlot, hmCur]
  have d7 := detExec_branchLt_false (st := s7) hh (by simpa [s7] using hbr2)
    (by rw [hs7r0]; simp [s7])
  have d8 := detExec_jmp hw h16 { s7 with pc := pc4 + 3 + 3 + 1 + 3 + 3 + 1 + 1 + 1 } rfl hh
  refine ⟨Function.update (Function.update s7.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), by simp [s7, s6, s5, s4, s2, s1, hr7], ?_⟩
  have dall := (((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7).trans d8
  have heq : { s7 with pc := pc6, regs := Function.update (Function.update s7.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } =
      { st with pc := pc6, regs := Function.update (Function.update s7.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } := by
    cases st; simp [s7, s6, s5, s4, s2, s1]
  exact heq ▸ dall

/-- `phase4HeadProg` case `c = numCells` and `0 < slot + curPkts`: sets `isFinal := 1` and jumps to `pc5` in `21` steps. -/
private lemma phase4Head_done_flush {w : ℕ} (hw : 1 ≤ w) {prog : RAMProgram}
    {pc4 pc5 pc6 SBase numCells slot curPkts : ℕ}
    (hAt : progAt prog pc4 (phase4HeadProg pc4 pc5 pc6))
    (hSBase : SBase + 32 < 2 ^ w) (hNC : numCells < 2 ^ w)
    (hpos : 0 < slot + curPkts) (hsum : slot + curPkts < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pc4) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmC : st.mem (SBase + 13) = BitVec.ofNat w numCells)
    (hmNC : st.mem (SBase + 1) = BitVec.ofNat w numCells)
    (hmSlot : st.mem (SBase + 9) = BitVec.ofNat w slot)
    (hmCur : st.mem (SBase + 10) = BitVec.ofNat w curPkts) :
    ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog 21 st
        { st with pc := pc5, regs := regs', mem := Function.update st.mem (SBase + 19) (BitVec.ofNat w 1) } := by
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 13).length = 3)
  obtain ⟨h1, h⟩ := progAt_peel h (by rfl : (loadVar 1 1).length = 3)
  obtain ⟨hbr1, h⟩ := progAt_cons_peel h
  obtain ⟨h7, h⟩ := progAt_peel h (by rfl : (loadVar 0 9).length = 3)
  obtain ⟨h10, h⟩ := progAt_peel h (by rfl : (loadVar 1 10).length = 3)
  obtain ⟨h13, h⟩ := progAt_cons_peel h; obtain ⟨h14, h⟩ := progAt_cons_peel h
  obtain ⟨hbr2, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp pc6).length = 3)
  obtain ⟨h19, h⟩ := progAt_cons_peel h
  obtain ⟨h20, h⟩ := progAt_peel h (by rfl : (storeVar 19 0).length = 3)
  obtain ⟨h23, _⟩ := progAt_cons_peel h
  have d0 := detExec_loadVar (by decide) (by decide) h0 st hpc hh hr7 (by omega)
  set s1 := { st with pc := pc4 + 3, regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 13))) 0 (st.mem (SBase + 13)) }
  have d1 := detExec_loadVar (by decide) (by decide) h1 s1 rfl hh (by simpa [s1] using hr7) (by omega)
  set s2 := { s1 with pc := pc4 + 3 + 3, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 1))) 1 (s1.mem (SBase + 1)) }
  have d2 := detExec_branchLt_false (st := s2) hh (by simpa [s2, add_assoc] using hbr1)
    (by simp [s2, s1, hmC, hmNC, bv_toNat_ofNat_lt hNC])
  have d3 := detExec_loadVar (by decide) (by decide) h7 { s2 with pc := pc4 + 3 + 3 + 1 } rfl hh (by simpa [s2, s1] using hr7) (by omega)
  set s4 := { s2 with pc := pc4 + 3 + 3 + 1 + 3, regs := Function.update (Function.update s2.regs 6 (BitVec.ofNat w (SBase + 9))) 0 (s2.mem (SBase + 9)) }
  have d4 := detExec_loadVar (by decide) (by decide) h10 s4 rfl hh (by simpa [s4, s2, s1] using hr7) (by omega)
  set s5 := { s4 with pc := pc4 + 3 + 3 + 1 + 3 + 3, regs := Function.update (Function.update s4.regs 6 (BitVec.ofNat w (SBase + 10))) 1 (s4.mem (SBase + 10)) }
  have d5 := detExec_add (st := s5) hh (by simpa [s5] using h13)
  set s6 := { s5 with pc := pc4 + 3 + 3 + 1 + 3 + 3 + 1, regs := Function.update s5.regs 0 (s5.regs 0 + s5.regs 1) }
  have d6 := detExec_loadImm (st := s6) hh (by simpa [s6] using h14)
  set s7 := { s6 with pc := pc4 + 3 + 3 + 1 + 3 + 3 + 1 + 1, regs := Function.update s6.regs 1 (BitVec.ofNat w 0) }
  have hs7r0 : s7.regs 0 = BitVec.ofNat w (slot + curPkts) := by simp [s7, s6, s5, s4, s2, s1, hmSlot, hmCur, bv_ofNat_add]
  have hs7r1 : s7.regs 1 = BitVec.ofNat w 0 := by simp [s7]
  have d7 : DetExec prog 1 s7 { s7 with pc := pc4 + 19 } :=
    detExec_branchLt_true hh (by simpa [s7] using hbr2)
      (by rw [hs7r0, hs7r1, bv_toNat_ofNat_lt hsum, bv_toNat_ofNat_lt (Nat.pos_of_ne_zero (by positivity))]; exact hpos)
  have h19' : prog[pc4 + 19]? = some (.loadImm 0 1) := getElem_rw h19 (by omega)
  have d8 := detExec_loadImm (st := { s7 with pc := pc4 + 19 }) hh h19'
  set s9 := { s7 with pc := pc4 + 19 + 1, regs := Function.update s7.regs 0 (BitVec.ofNat w 1) }
  have h20' : progAt prog (pc4 + 19 + 1) (storeVar 19 0) := progAt_rw _ h20 (by omega)
  have d9 := detExec_storeVar (by decide) h20' s9 rfl hh (by simpa [s9, s7, s6, s5, s4, s2, s1] using hr7) (by omega)
  set s10 := { s9 with pc := pc4 + 19 + 1 + 3, regs := Function.update s9.regs 6 (BitVec.ofNat w (SBase + 19)), mem := Function.update s9.mem (SBase + 19) (s9.regs 0) }
  have h23' : prog[pc4 + 19 + 1 + 3]? = some (.branchLt 1 0 pc5) := getElem_rw h23 (by omega)
  have d10 : DetExec prog 1 s10 { s10 with pc := pc5 } :=
    detExec_branchLt_true hh h23' (by
      have h01 : (s10.regs 0).toNat = 1 := by simp [s10, s9, bv_toNat_ofNat_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))]
      have h10 : (s10.regs 1).toNat = 0 := by simp [s10, s9, hs7r1]
      omega)
  refine ⟨s10.regs, by simp [s10, s9, s7, s6, s5, s4, s2, s1, hr7], ?_⟩
  have dall := (((((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7).trans d8).trans d9).trans d10
  have heq : { s10 with pc := pc5 } =
      { st with pc := pc5, regs := s10.regs, mem := Function.update st.mem (SBase + 19) (BitVec.ofNat w 1) } := by
    cases st; simp [s10, s9, s7, s6, s5, s4, s2, s1]
  exact heq ▸ dall

/-- Helper: `phase4SizeInit` (len `25`, `25` steps). -/
private lemma phase4SizeInit_spec {w : ℕ} {prog : RAMProgram}
    {pcSize SBase memBound cp nO nA nI : ℕ}
    (hAt : progAt prog pcSize phase4SizeInit)
    (hDisj : memBound + 19 ≤ SBase) (hCpEnd : cp + 4 ≤ memBound) (hSBase : SBase + 32 < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pcSize) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmCp : st.mem (SBase + 14) = BitVec.ofNat w cp)
    (hmNO : st.mem (cp + 0) = BitVec.ofNat w nO)
    (hmNA : st.mem (cp + 1) = BitVec.ofNat w nA)
    (hmNI : st.mem (cp + 2) = BitVec.ofNat w nI) :
    ∃ r1 m1, r1 7 = BitVec.ofNat w SBase ∧
      m1 (SBase + 15) = BitVec.ofNat w (nA + nI) ∧
      m1 (SBase + 16) = BitVec.ofNat w 0 ∧
      m1 (SBase + 17) = BitVec.ofNat w nO ∧
      m1 (SBase + 20) = BitVec.ofNat w (cp + 4) ∧
      (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m1 a = st.mem a) ∧
      DetExec prog 25 st { st with pc := pcSize + 25, regs := r1, mem := m1 } := by
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 14).length = 3)
  obtain ⟨h3, h⟩ := progAt_cons_peel h
  obtain ⟨h4, h⟩ := progAt_peel h (by rfl : (storeVar 17 1).length = 3)
  obtain ⟨h7, h⟩ := progAt_cons_peel h; obtain ⟨h8, h⟩ := progAt_cons_peel h
  obtain ⟨h9, h⟩ := progAt_cons_peel h; obtain ⟨h10, h⟩ := progAt_cons_peel h
  obtain ⟨h11, h⟩ := progAt_cons_peel h; obtain ⟨h12, h⟩ := progAt_cons_peel h
  obtain ⟨h13, h⟩ := progAt_peel h (by rfl : (storeVar 15 2).length = 3)
  obtain ⟨h16, h⟩ := progAt_cons_peel h; obtain ⟨h17, h⟩ := progAt_cons_peel h
  obtain ⟨h18, h⟩ := progAt_peel h (by rfl : (storeVar 20 0).length = 3)
  obtain ⟨h21, h22⟩ := progAt_cons_peel h
  -- Chunk A (7 steps): `r0 := cp`, `SBase + 17 := nO`
  have hA : ∃ rA, rA 0 = BitVec.ofNat w cp ∧ rA 7 = BitVec.ofNat w SBase ∧
      DetExec prog 7 st { st with pc := pcSize + 7, regs := rA, mem := Function.update st.mem (SBase + 17) (BitVec.ofNat w nO) } := by
    have d0 := detExec_loadVar (by decide) (by decide) h0 st hpc hh hr7 (by omega)
    set s1 := { st with pc := pcSize + 3, regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 14))) 0 (st.mem (SBase + 14)) }
    have hs1r0 : s1.regs 0 = BitVec.ofNat w cp := by simp [s1, hmCp]
    have d1 := detExec_loadMem (st := s1) hh h3
    set s2 := { s1 with pc := pcSize + 4, regs := Function.update s1.regs 1 (s1.mem (s1.regs 0).toNat) }
    have hs2r1 : s2.regs 1 = BitVec.ofNat w nO := by
      dsimp only [s2]; rw [Function.update_self, hs1r0, bv_toNat_ofNat_lt (by omega : cp < 2 ^ w)]
      simpa [s1] using hmNO
    have d2 := detExec_storeVar (by decide) h4 s2 rfl hh (by simpa [s2, s1] using hr7) (by omega)
    refine ⟨Function.update s2.regs 6 (BitVec.ofNat w (SBase + 17)), by simp [s2, hs1r0], by simp [s2, s1, hr7], ?_⟩
    have dall := (d0.trans d1).trans d2
    have heq : { s2 with pc := pcSize + 7, regs := Function.update s2.regs 6 (BitVec.ofNat w (SBase + 17)), mem := Function.update s2.mem (SBase + 17) (s2.regs 1) } =
        { st with pc := pcSize + 7, regs := Function.update s2.regs 6 (BitVec.ofNat w (SBase + 17)), mem := Function.update st.mem (SBase + 17) (BitVec.ofNat w nO) } := by
      cases st; dsimp only; rw [hs2r1]
    exact heq ▸ dall
  obtain ⟨rA, hrA0, hrA7, dA⟩ := hA
  set mA := Function.update st.mem (SBase + 17) (BitVec.ofNat w nO)
  have hmA : ∀ a, a ≠ SBase + 17 → mA a = st.mem a := fun a ha => Function.update_of_ne ha _ _
  -- Chunk B (9 steps): `r0 := cp + 2`, `SBase + 15 := nA + nI`
  have hB : ∃ rB, rB 0 = BitVec.ofNat w (cp + 2) ∧ rB 7 = BitVec.ofNat w SBase ∧
      DetExec prog 9 { st with pc := pcSize + 7, regs := rA, mem := mA }
        { st with pc := pcSize + 16, regs := rB, mem := Function.update mA (SBase + 15) (BitVec.ofNat w (nA + nI)) } := by
    have d3 := detExec_loadImm (st := { st with pc := pcSize + 7, regs := rA, mem := mA }) hh h7
    set s4 := { st with pc := pcSize + 8, regs := Function.update rA 5 (BitVec.ofNat w 1), mem := mA }
    have d4 := detExec_add (st := s4) hh h8
    set s5 := { s4 with pc := pcSize + 9, regs := Function.update s4.regs 0 (s4.regs 0 + s4.regs 5) }
    have hs5r0 : s5.regs 0 = BitVec.ofNat w (cp + 1) := by simp [s5, s4, hrA0, bv_ofNat_add]
    have d5 := detExec_loadMem (st := s5) hh h9
    set s6 := { s5 with pc := pcSize + 10, regs := Function.update s5.regs 2 (s5.mem (s5.regs 0).toNat) }
    have hs6r2 : s6.regs 2 = BitVec.ofNat w nA := by
      dsimp only [s6]; rw [Function.update_self, hs5r0, bv_toNat_ofNat_lt (by omega : cp + 1 < 2 ^ w)]
      change mA (cp + 1) = BitVec.ofNat w nA; rw [hmA (cp + 1) (by omega), hmNA]
    have d6 := detExec_add (st := s6) hh h10
    set s7 := { s6 with pc := pcSize + 11, regs := Function.update s6.regs 0 (s6.regs 0 + s6.regs 5) }
    have hs7r0 : s7.regs 0 = BitVec.ofNat w (cp + 2) := by
      have h0' : s6.regs 0 = BitVec.ofNat w (cp + 1) := by simp [s6, hs5r0]
      have h5' : s6.regs 5 = BitVec.ofNat w 1 := by simp [s6, s5, s4]
      dsimp only [s7]; rw [Function.update_self, h0', h5', bv_ofNat_add, show cp + 1 + 1 = cp + 2 by omega]
    have d7 := detExec_loadMem (st := s7) hh h11
    set s8 := { s7 with pc := pcSize + 12, regs := Function.update s7.regs 3 (s7.mem (s7.regs 0).toNat) }
    have hs8r3 : s8.regs 3 = BitVec.ofNat w nI := by
      dsimp only [s8]; rw [Function.update_self, hs7r0, bv_toNat_ofNat_lt (by omega : cp + 2 < 2 ^ w)]
      change mA (cp + 2) = BitVec.ofNat w nI; rw [hmA (cp + 2) (by omega), hmNI]
    have d8 := detExec_add (st := s8) hh h12
    set s9 := { s8 with pc := pcSize + 13, regs := Function.update s8.regs 2 (s8.regs 2 + s8.regs 3) }
    have hs9r2 : s9.regs 2 = BitVec.ofNat w (nA + nI) := by
      have h2' : s8.regs 2 = BitVec.ofNat w nA := by simp [s8, s7, hs6r2]
      dsimp only [s9]; rw [Function.update_self, h2', hs8r3, bv_ofNat_add]
    have d9 := detExec_storeVar (by decide) h13 s9 rfl hh (by simpa [s9, s8, s7, s6, s5, s4] using hrA7) (by omega)
    refine ⟨Function.update s9.regs 6 (BitVec.ofNat w (SBase + 15)), by simp [s9, s8, hs7r0], by simp [s9, s8, s7, s6, s5, s4, hrA7], ?_⟩
    have dall := (((((d3.trans d4).trans d5).trans d6).trans d7).trans d8).trans d9
    have heq : { s9 with pc := pcSize + 16, regs := Function.update s9.regs 6 (BitVec.ofNat w (SBase + 15)), mem := Function.update s9.mem (SBase + 15) (s9.regs 2) } =
        { st with pc := pcSize + 16, regs := Function.update s9.regs 6 (BitVec.ofNat w (SBase + 15)), mem := Function.update mA (SBase + 15) (BitVec.ofNat w (nA + nI)) } := by
      cases st; dsimp only; rw [hs9r2]
    exact heq ▸ dall
  obtain ⟨rB, hrB0, hrB7, dB⟩ := hB
  set mB := Function.update mA (SBase + 15) (BitVec.ofNat w (nA + nI))
  -- Chunk C (9 steps): `SBase + 20 := cp + 4`, `SBase + 16 := 0`
  have d10 := detExec_loadImm (st := { st with pc := pcSize + 16, regs := rB, mem := mB }) hh h16
  set s11 := { st with pc := pcSize + 17, regs := Function.update rB 5 (BitVec.ofNat w 2), mem := mB }
  have d11 := detExec_add (st := s11) hh h17
  set s12 := { s11 with pc := pcSize + 18, regs := Function.update s11.regs 0 (s11.regs 0 + s11.regs 5) }
  have hs12r0 : s12.regs 0 = BitVec.ofNat w (cp + 4) := by simp [s12, s11, hrB0, bv_ofNat_add, show cp + 2 + 2 = cp + 4 by omega]
  have d12 := detExec_storeVar (by decide) h18 s12 rfl hh (by simpa [s12, s11] using hrB7) (by omega)
  set s13 := { s12 with pc := pcSize + 21, regs := Function.update s12.regs 6 (BitVec.ofNat w (SBase + 20)), mem := Function.update mB (SBase + 20) (s12.regs 0) }
  have d13 := detExec_loadImm (st := s13) hh h21
  set s14 := { s13 with pc := pcSize + 22, regs := Function.update s13.regs 0 (BitVec.ofNat w 0) }
  have d14 := detExec_storeVar (by decide) h22 s14 rfl hh (by simpa [s14, s13, s12, s11] using hrB7) (by omega)
  set mC := Function.update s14.mem (SBase + 16) (s14.regs 0)
  refine ⟨Function.update s14.regs 6 (BitVec.ofNat w (SBase + 16)), mC, by simp [s14, s13, s12, s11, hrB7],
    by simp [mC, s14, s13, mB, Function.update_of_ne (by omega : SBase + 15 ≠ SBase + 16), Function.update_of_ne (by omega : SBase + 15 ≠ SBase + 20)],
    by simp [mC, s14],
    by simp [mC, s14, s13, mB, mA, Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 16), Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 20), Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 15)],
    by simp [mC, s14, s13, hs12r0, Function.update_of_ne (by omega : SBase + 20 ≠ SBase + 16)],
    fun a h15 h16 h17 h20 => by simp [mC, s14, s13, mB, mA, Function.update_of_ne h16, Function.update_of_ne h20, Function.update_of_ne h15, Function.update_of_ne h17],
    ?_⟩
  have dC := (((d10.trans d11).trans d12).trans d13).trans d14
  have hseq : { s14 with pc := pcSize + 25, regs := Function.update s14.regs 6 (BitVec.ofNat w (SBase + 16)), mem := mC } =
      { st with pc := pcSize + 25, regs := Function.update s14.regs 6 (BitVec.ofNat w (SBase + 16)), mem := mC } := by
    cases st; rfl
  exact (dA.trans dB).trans (hseq ▸ dC)

/-- Helper: `phase4SizeOrig` loop (`pcSO .. pcSO + 54`, exits to `pcSO + 55`). -/
private lemma phase4SizeOrig_spec {w : ℕ} (hw : 4 ≤ w) {prog : RAMProgram}
    {pcSO SBase memBound s_exp ν R cp nO initSz : ℕ}
    (hsν : s_exp < ν) (hνw : ν < w)
    (origV : Fin nO → ℕ) (origX : Fin nO → ℕ)
    (hOrigV : ∀ q : Fin nO, origV q < 2 ^ w) (hOrigX : ∀ q : Fin nO, origX q < 2 ^ (ν - s_exp))
    (hAt : progAt prog pcSO (phase4SizeOrig pcSO))
    (hDisj : memBound + 19 ≤ SBase) (hCpEnd : cp + 4 + 2 * nO ≤ memBound) (hSBase : SBase + 32 < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmSExp : st.mem (memBound + 4) = BitVec.ofNat w s_exp)
    (hmS : st.mem (memBound + 5) = BitVec.ofNat w (2 ^ s_exp))
    (hmRcap : st.mem (memBound + 6) = BitVec.ofNat w (min R (2 ^ ν)))
    (hmOrig : ∀ q : Fin nO, st.mem (cp + 4 + 2 * q.1) = BitVec.ofNat w (origV q) ∧
      st.mem (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (origX q))
    (r0 : Fin 8 → BitVec w) (m0 : ℕ → BitVec w)
    (hr0_7 : r0 7 = BitVec.ofNat w SBase)
    (hm0_15 : m0 (SBase + 15) = BitVec.ofNat w initSz)
    (hm0_16 : m0 (SBase + 16) = BitVec.ofNat w 0)
    (hm0_17 : m0 (SBase + 17) = BitVec.ofNat w nO)
    (hm0_20 : m0 (SBase + 20) = BitVec.ofNat w (cp + 4))
    (hm0_pres : ∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m0 a = st.mem a) :
    let szOrig := ∑ q : Fin nO, (1 + if origV q = 0 ∧ origX q * 2 ^ s_exp < R then 2 ^ s_exp else 0)
    ∃ steps r' m',
      steps ≤ 52 * nO + 10 ∧
      r' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 15) = BitVec.ofNat w (initSz + szOrig) ∧
      m' (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * nO) ∧
      (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m' a = st.mem a) ∧
      DetExec prog steps { st with pc := pcSO, regs := r0, mem := m0 }
        { st with pc := pcSO + 55, regs := r', mem := m' } := by
  dsimp only
  set S := 2 ^ s_exp
  set szOrig := ∑ q : Fin nO, (1 + if origV q = 0 ∧ origX q * S < R then S else 0)
  have h2ν : 2 ^ ν < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hνw
  obtain ⟨hO0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 16).length = 3)
  obtain ⟨hO3, h⟩ := progAt_peel h (by rfl : (loadVar 1 17).length = 3)
  obtain ⟨hO6, h⟩ := progAt_cons_peel h
  obtain ⟨hO7, h⟩ := progAt_peel h (by rfl : (jmp (pcSO + 55)).length = 3)
  obtain ⟨hO10, h⟩ := progAt_peel h (by rfl : (loadVar 2 20).length = 3)
  obtain ⟨hO13, h⟩ := progAt_cons_peel h; obtain ⟨hO14, h⟩ := progAt_cons_peel h
  obtain ⟨hO15, h⟩ := progAt_cons_peel h; obtain ⟨hO16, h⟩ := progAt_cons_peel h
  obtain ⟨hO17, h⟩ := progAt_cons_peel h
  obtain ⟨hO18, h⟩ := progAt_peel h (by rfl : (storeVar 20 2).length = 3)
  obtain ⟨hO21, h⟩ := progAt_cons_peel h
  obtain ⟨hO22, h⟩ := progAt_peel h (by rfl : (storeVar 16 0).length = 3)
  obtain ⟨hO25, h⟩ := progAt_peel h (by rfl : (loadVar 0 15).length = 3)
  obtain ⟨hO28, h⟩ := progAt_cons_peel h; obtain ⟨hO29, h⟩ := progAt_cons_peel h
  obtain ⟨hO30, h⟩ := progAt_cons_peel h
  obtain ⟨hO31, h⟩ := progAt_peel h (by rfl : (loadTape 1 4).length = 4)
  obtain ⟨hO35, h⟩ := progAt_cons_peel h
  obtain ⟨hO36, h⟩ := progAt_peel h (by rfl : (loadTape 1 6).length = 4)
  obtain ⟨hO40, h⟩ := progAt_cons_peel h
  obtain ⟨hO41, h⟩ := progAt_peel h (by rfl : (jmp (pcSO + 49)).length = 3)
  obtain ⟨hO44, h⟩ := progAt_peel h (by rfl : (loadTape 1 5).length = 4)
  obtain ⟨hO48, h⟩ := progAt_cons_peel h
  obtain ⟨hO49, hO52⟩ := progAt_peel h (by rfl : (storeVar 15 0).length = 3)
  have hLoop : ∀ (rem q acc : ℕ) (hq : q + rem = nO)
      (hacc : acc = initSz + ∑ i : Fin nO, if i.1 < q then (1 + if origV i = 0 ∧ origX i * S < R then S else 0) else 0)
      (r : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      r 7 = BitVec.ofNat w SBase →
      m (SBase + 15) = BitVec.ofNat w acc →
      m (SBase + 16) = BitVec.ofNat w q →
      m (SBase + 17) = BitVec.ofNat w nO →
      m (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * q) →
      (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m a = st.mem a) →
      ∃ steps r' m',
        steps ≤ 52 * rem + 10 ∧
        r' 7 = BitVec.ofNat w SBase ∧
        m' (SBase + 15) = BitVec.ofNat w (initSz + szOrig) ∧
        m' (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * nO) ∧
        (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m' a = st.mem a) ∧
        DetExec prog steps { st with pc := pcSO, regs := r, mem := m }
          { st with pc := pcSO + 55, regs := r', mem := m' } := by
    intro rem
    induction rem with
    | zero =>
      intro q acc hq hacc r m hr7m hm15 hm16 hm17 hm20 hpres
      have hqn : q = nO := by omega
      have haccEq : acc = initSz + szOrig := by
        rw [hacc, hqn]; congr 1; exact Finset.sum_congr rfl fun i _ => by simp [i.2]
      have d0 := detExec_loadVar (by decide) (by decide) hO0 { st with pc := pcSO, regs := r, mem := m } rfl hh hr7m (by omega)
      set s1 := { st with pc := pcSO + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 16))) 0 (m (SBase + 16)), mem := m }
      have d1 := detExec_loadVar (by decide) (by decide) hO3 s1 rfl hh (by simpa [s1] using hr7m) (by omega)
      set s2 := { s1 with pc := pcSO + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 17))) 1 (s1.mem (SBase + 17)) }
      have d2 := detExec_branchLt_false (st := s2) hh hO6
        (by simp [s2, s1, hm16, hm17, hqn, bv_toNat_ofNat_lt (by omega : nO < 2 ^ w)])
      have d3 := detExec_jmp (by omega) hO7 { s2 with pc := pcSO + 7 } rfl hh
      refine ⟨10, Function.update (Function.update s2.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), m,
        by omega, by simp [s2, s1, hr7m], by rw [hm15, haccEq], by rw [hm20, hqn], hpres, ?_⟩
      exact ((d0.trans d1).trans d2).trans d3
    | succ rem ih =>
      intro q acc hq hacc r m hr7m hm15 hm16 hm17 hm20 hpres
      have hqlt : q < nO := by omega
      let qf : Fin nO := ⟨q, hqlt⟩
      -- Chunk 1 (18 steps): `pcSO → pcSO + 21`, loads `v_q` (`r3`), `x_q` (`r4`), `r5 = 1`, `r0 = q`, updates `curPtr := cp + 4 + 2*(q+1)`
      set m1 := Function.update m (SBase + 20) (BitVec.ofNat w (cp + 4 + 2 * (q + 1)))
      have hC1 : ∃ rA, rA 0 = BitVec.ofNat w q ∧ rA 3 = BitVec.ofNat w (origV qf) ∧
          rA 4 = BitVec.ofNat w (origX qf) ∧ rA 5 = BitVec.ofNat w 1 ∧ rA 7 = BitVec.ofNat w SBase ∧
          DetExec prog 18 { st with pc := pcSO, regs := r, mem := m } { st with pc := pcSO + 21, regs := rA, mem := m1 } := by
        have d0 := detExec_loadVar (by decide) (by decide) hO0 { st with pc := pcSO, regs := r, mem := m } rfl hh hr7m (by omega)
        set s1 := { st with pc := pcSO + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 16))) 0 (m (SBase + 16)), mem := m }
        have d1 := detExec_loadVar (by decide) (by decide) hO3 s1 rfl hh (by simpa [s1] using hr7m) (by omega)
        set s2 := { s1 with pc := pcSO + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 17))) 1 (s1.mem (SBase + 17)) }
        have d2 : DetExec prog 1 s2 { s2 with pc := pcSO + 10 } :=
          detExec_branchLt_true hh hO6 (by simp [s2, s1, hm16, hm17, bv_toNat_ofNat_lt (by omega : q < 2 ^ w), bv_toNat_ofNat_lt (by omega : nO < 2 ^ w), hqlt])
        have d3 := detExec_loadVar (by decide) (by decide) hO10 { s2 with pc := pcSO + 10 } rfl hh (by simpa [s2, s1] using hr7m) (by omega)
        set s4 := { s2 with pc := pcSO + 13, regs := Function.update (Function.update s2.regs 6 (BitVec.ofNat w (SBase + 20))) 2 (s2.mem (SBase + 20)) }
        have hs4r0 : s4.regs 0 = BitVec.ofNat w q := by simp [s4, s2, s1, hm16]
        have hs4r2 : s4.regs 2 = BitVec.ofNat w (cp + 4 + 2 * q) := by simp [s4, s2, s1, hm20]
        have hs4r7 : s4.regs 7 = BitVec.ofNat w SBase := by simp [s4, s2, s1, hr7m]
        have d4 := detExec_loadMem (st := s4) hh hO13
        set s5 := { s4 with pc := pcSO + 14, regs := Function.update s4.regs 3 (s4.mem (s4.regs 2).toNat) }
        have hs5r3 : s5.regs 3 = BitVec.ofNat w (origV qf) := by
          dsimp only [s5]; rw [Function.update_self, hs4r2, bv_toNat_ofNat_lt (by omega : cp + 4 + 2 * q < 2 ^ w)]
          change m (cp + 4 + 2 * q) = BitVec.ofNat w (origV qf)
          rw [hpres (cp + 4 + 2 * q) (by omega) (by omega) (by omega) (by omega), (hmOrig qf).1]
        have d5 := detExec_loadImm (st := s5) hh hO14
        set s6 := { s5 with pc := pcSO + 15, regs := Function.update s5.regs 5 (BitVec.ofNat w 1) }
        have d6 := detExec_add (st := s6) hh hO15
        set s7 := { s6 with pc := pcSO + 16, regs := Function.update s6.regs 2 (s6.regs 2 + s6.regs 5) }
        have hs7r2 : s7.regs 2 = BitVec.ofNat w (cp + 4 + 2 * q + 1) := by
          have h2' : s6.regs 2 = BitVec.ofNat w (cp + 4 + 2 * q) := by simp [s6, s5, hs4r2]
          dsimp only [s7]; rw [Function.update_self, h2']; simp [s6, bv_ofNat_add]
        have d7 := detExec_loadMem (st := s7) hh hO16
        set s8 := { s7 with pc := pcSO + 17, regs := Function.update s7.regs 4 (s7.mem (s7.regs 2).toNat) }
        have hs8r4 : s8.regs 4 = BitVec.ofNat w (origX qf) := by
          dsimp only [s8]; rw [Function.update_self, hs7r2, bv_toNat_ofNat_lt (by omega : cp + 4 + 2 * q + 1 < 2 ^ w)]
          change m (cp + 4 + 2 * q + 1) = BitVec.ofNat w (origX qf)
          rw [hpres (cp + 4 + 2 * q + 1) (by omega) (by omega) (by omega) (by omega), (hmOrig qf).2]
        have d8 := detExec_add (st := s8) hh hO17
        set s9 := { s8 with pc := pcSO + 18, regs := Function.update s8.regs 2 (s8.regs 2 + s8.regs 5) }
        have hs9r2 : s9.regs 2 = BitVec.ofNat w (cp + 4 + 2 * (q + 1)) := by
          have h2' : s8.regs 2 = BitVec.ofNat w (cp + 4 + 2 * q + 1) := by simp [s8, hs7r2]
          have h5' : s8.regs 5 = BitVec.ofNat w 1 := by simp [s8, s7, s6]
          dsimp only [s9]; rw [Function.update_self, h2', h5', bv_ofNat_add, show cp + 4 + 2 * q + 1 + 1 = cp + 4 + 2 * (q + 1) by omega]
        have d9 := detExec_storeVar (by decide) hO18 s9 rfl hh (by simpa [s9, s8, s7, s6, s5] using hs4r7) (by omega)
        refine ⟨Function.update s9.regs 6 (BitVec.ofNat w (SBase + 20)),
          by simp [s9, s8, s7, s6, s5, hs4r0], by simp [s9, s8, s7, s6, hs5r3],
          by simp [s9, hs8r4], by simp [s9, s8, s7, s6], by simp [s9, s8, s7, s6, s5, hs4r7], ?_⟩
        have dall := ((((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7).trans d8).trans d9
        have heq : { s9 with pc := pcSO + 21, regs := Function.update s9.regs 6 (BitVec.ofNat w (SBase + 20)), mem := Function.update s9.mem (SBase + 20) (s9.regs 2) } =
            { st with pc := pcSO + 21, regs := Function.update s9.regs 6 (BitVec.ofNat w (SBase + 20)), mem := m1 } := by
          cases st; dsimp only; rw [hs9r2]
        exact heq ▸ dall
      obtain ⟨rA, hrA0, hrA3, hrA4, hrA5, hrA7, dC1⟩ := hC1
      -- Chunk 2 (9 steps): `pcSO + 21 → pcSO + 30`, updates `q := q + 1`, loads `r0 := acc + 1`, `r1 := 0`
      set m2 := Function.update m1 (SBase + 16) (BitVec.ofNat w (q + 1))
      have hm2Pres : ∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m2 a = st.mem a :=
        fun a h15 h16 h17 h20 => by simp [m2, m1, Function.update_of_ne h16, Function.update_of_ne h20, hpres a h15 h16 h17 h20]
      have hC2 : ∃ rB, rB 0 = BitVec.ofNat w (acc + 1) ∧ rB 1 = BitVec.ofNat w 0 ∧
          rB 3 = BitVec.ofNat w (origV qf) ∧ rB 4 = BitVec.ofNat w (origX qf) ∧ rB 7 = BitVec.ofNat w SBase ∧
          DetExec prog 9 { st with pc := pcSO + 21, regs := rA, mem := m1 } { st with pc := pcSO + 30, regs := rB, mem := m2 } := by
        have d10 := detExec_add (st := { st with pc := pcSO + 21, regs := rA, mem := m1 }) hh hO21
        set s11 := { st with pc := pcSO + 22, regs := Function.update rA 0 (rA 0 + rA 5), mem := m1 }
        have hs11r0 : s11.regs 0 = BitVec.ofNat w (q + 1) := by simp [s11, hrA0, hrA5, bv_ofNat_add]
        have d11 := detExec_storeVar (by decide) hO22 s11 rfl hh (by simpa [s11] using hrA7) (by omega)
        set s12 := { s11 with pc := pcSO + 25, regs := Function.update s11.regs 6 (BitVec.ofNat w (SBase + 16)), mem := Function.update m1 (SBase + 16) (s11.regs 0) }
        have d12 := detExec_loadVar (by decide) (by decide) hO25 s12 rfl hh (by simpa [s12, s11] using hrA7) (by omega)
        set s13 := { s12 with pc := pcSO + 28, regs := Function.update (Function.update s12.regs 6 (BitVec.ofNat w (SBase + 15))) 0 (s12.mem (SBase + 15)) }
        have hs13r0 : s13.regs 0 = BitVec.ofNat w acc := by
          simp [s13, s12, m1, Function.update_of_ne (by omega : SBase + 15 ≠ SBase + 16), Function.update_of_ne (by omega : SBase + 15 ≠ SBase + 20), hm15]
        have d13 := detExec_add (st := s13) hh hO28
        set s14 := { s13 with pc := pcSO + 29, regs := Function.update s13.regs 0 (s13.regs 0 + s13.regs 5) }
        have hs14r0 : s14.regs 0 = BitVec.ofNat w (acc + 1) := by
          have h5' : s13.regs 5 = BitVec.ofNat w 1 := by simp [s13, s12, s11, hrA5]
          dsimp only [s14]; rw [Function.update_self, hs13r0, h5', bv_ofNat_add]
        have d14 := detExec_loadImm (st := s14) hh hO29
        refine ⟨Function.update s14.regs 1 (BitVec.ofNat w 0), by simp [hs14r0], by simp,
          by simp [s14, s13, s12, s11, hrA3], by simp [s14, s13, s12, s11, hrA4], by simp [s14, s13, s12, s11, hrA7], ?_⟩
        have dall := (((d10.trans d11).trans d12).trans d13).trans d14
        have heq : { s14 with pc := pcSO + 30, regs := Function.update s14.regs 1 (BitVec.ofNat w 0) } =
            { st with pc := pcSO + 30, regs := Function.update s14.regs 1 (BitVec.ofNat w 0), mem := m2 } := by
          cases st; dsimp only [s14, s13, s12, m2]; rw [hs11r0]
        exact heq ▸ dall
      obtain ⟨rB, hrB0, hrB1, hrB3, hrB4, hrB7, dC2⟩ := hC2
      -- Chunk 3 (≤ 19 steps): `pcSO + 30 → pcSO + 49`
      set acc' := acc + (1 + if origV qf = 0 ∧ origX qf * S < R then S else 0)
      have hC3 : ∃ kB rC, kB ≤ 19 ∧ rC 0 = BitVec.ofNat w acc' ∧ rC 7 = BitVec.ofNat w SBase ∧
          DetExec prog kB { st with pc := pcSO + 30, regs := rB, mem := m2 } { st with pc := pcSO + 49, regs := rC, mem := m2 } := by
        by_cases hv : origV qf = 0
        · have d15 := detExec_branchLt_false (st := { st with pc := pcSO + 30, regs := rB, mem := m2 }) hh hO30 (by simp [hrB1, hrB3, hv])
          have d16 := detExec_loadTape (by decide) (by decide) hO31 { st with pc := pcSO + 31, regs := rB, mem := m2 } rfl hh hrB7 (by omega)
            (by change m2 SBase = _; rw [hm2Pres SBase (by omega) (by omega) (by omega) (by omega)]; exact hmB) (by omega)
          set s17 := { st with pc := pcSO + 35, regs := Function.update (Function.update rB 6 (BitVec.ofNat w (memBound + 4))) 1 (m2 (memBound + 4)), mem := m2 }
          have hs17r1 : s17.regs 1 = BitVec.ofNat w s_exp := by simp [s17, hm2Pres (memBound + 4) (by omega) (by omega) (by omega) (by omega), hmSExp]
          have d17 := detExec_shl (st := s17) hh hO35
          set s18 := { s17 with pc := pcSO + 36, regs := Function.update s17.regs 4 (s17.regs 4 <<< (s17.regs 1).toNat) }
          have hxProdLt : origX qf * S < 2 ^ ν := by
            have hmul : 2 ^ (ν - s_exp) * 2 ^ s_exp = 2 ^ ν := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
            calc origX qf * S < 2 ^ (ν - s_exp) * 2 ^ s_exp := Nat.mul_lt_mul_of_pos_right (hOrigX qf) (by positivity)
              _ = 2 ^ ν := hmul
          have hs18r4 : s18.regs 4 = BitVec.ofNat w (origX qf * S) := by
            have h4' : s17.regs 4 = BitVec.ofNat w (origX qf) := by simp [s17, hrB4]
            dsimp only [s18]; rw [Function.update_self, h4', hs17r1]
            exact bv_ofNat_shl (lt_trans (by omega : s_exp < w) Nat.lt_two_pow_self)
              (lt_of_lt_of_le (hOrigX qf) (Nat.pow_le_pow_right (by norm_num) (by omega))) (lt_trans hxProdLt h2ν)
          have d18 := detExec_loadTape (by decide) (by decide) hO36 s18 rfl hh (by simpa [s18, s17] using hrB7) (by omega)
            (by change m2 SBase = _; rw [hm2Pres SBase (by omega) (by omega) (by omega) (by omega)]; exact hmB) (by omega)
          set s19 := { s18 with pc := pcSO + 40, regs := Function.update (Function.update s18.regs 6 (BitVec.ofNat w (memBound + 6))) 1 (m2 (memBound + 6)) }
          have hs19r1 : s19.regs 1 = BitVec.ofNat w (min R (2 ^ ν)) := by simp [s19, hm2Pres (memBound + 6) (by omega) (by omega) (by omega) (by omega), hmRcap]
          have hs19r4 : s19.regs 4 = BitVec.ofNat w (origX qf * S) := by simp [s19, hs18r4]
          have hRcapLt : min R (2 ^ ν) < 2 ^ w := lt_of_le_of_lt (Nat.min_le_right _ _) h2ν
          by_cases hxR : origX qf * S < R
          · have d19 : DetExec prog 1 s19 { s19 with pc := pcSO + 44 } :=
              detExec_branchLt_true hh hO40 (by rw [hs19r4, hs19r1, bv_toNat_ofNat_lt (lt_trans hxProdLt h2ν), bv_toNat_ofNat_lt hRcapLt]; omega)
            have d20 := detExec_loadTape (by decide) (by decide) hO44 { s19 with pc := pcSO + 44 } rfl hh (by simpa [s19, s18, s17] using hrB7) (by omega)
              (by change m2 SBase = _; rw [hm2Pres SBase (by omega) (by omega) (by omega) (by omega)]; exact hmB) (by omega)
            set s21 := { s19 with pc := pcSO + 48, regs := Function.update (Function.update s19.regs 6 (BitVec.ofNat w (memBound + 5))) 1 (m2 (memBound + 5)) }
            have hs21r1 : s21.regs 1 = BitVec.ofNat w S := by simp [s21, hm2Pres (memBound + 5) (by omega) (by omega) (by omega) (by omega), hmS]
            have d21 := detExec_add (st := s21) hh hO48
            refine ⟨16, Function.update s21.regs 0 (s21.regs 0 + s21.regs 1), by omega, ?_, by simp [s21, s19, s18, s17, hrB7],
              (((((d15.trans d16).trans d17).trans d18).trans d19).trans d20).trans d21⟩
            have h0' : s21.regs 0 = BitVec.ofNat w (acc + 1) := by simp [s21, s19, s18, s17, hrB0]
            rw [Function.update_self, h0', hs21r1, bv_ofNat_add]; simp [acc', hv, hxR, add_assoc]
          · have d19 := detExec_branchLt_false (st := s19) hh hO40
              (by rw [hs19r4, hs19r1, bv_toNat_ofNat_lt (lt_trans hxProdLt h2ν), bv_toNat_ofNat_lt hRcapLt]; omega)
            have d20 := detExec_jmp (by omega) hO41 { s19 with pc := pcSO + 41 } rfl hh
            refine ⟨14, Function.update (Function.update s19.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), by omega,
              by simp [s19, s18, s17, hrB0, acc', hxR], by simp [s19, s18, s17, hrB7],
              ((((d15.trans d16).trans d17).trans d18).trans d19).trans d20⟩
        · have d15 : DetExec prog 1 { st with pc := pcSO + 30, regs := rB, mem := m2 } { st with pc := pcSO + 49, regs := rB, mem := m2 } :=
            detExec_branchLt_true hh hO30 (by simp [hrB1, hrB3, bv_toNat_ofNat_lt (hOrigV qf)]; omega)
          exact ⟨1, rB, by omega, by simp [hrB0, acc', hv], hrB7, d15⟩
      obtain ⟨kB, rC, hkB, hrC0, hrC7, dC3⟩ := hC3
      -- Chunk 4 (6 steps): store `acc'` to `SBase + 15` and `jmp pcSO`
      have dStore := detExec_storeVar (by decide) hO49 { st with pc := pcSO + 49, regs := rC, mem := m2 } rfl hh hrC7 (by omega)
      set m3 := Function.update m2 (SBase + 15) (BitVec.ofNat w acc')
      have dJmp := detExec_jmp (by omega) hO52 { st with pc := pcSO + 52, regs := Function.update rC 6 (BitVec.ofNat w (SBase + 15)), mem := m3 } rfl hh
      have hacc' : acc' = initSz + ∑ i : Fin nO, if i.1 < q + 1 then (1 + if origV i = 0 ∧ origX i * S < R then S else 0) else 0 := by
        rw [show acc' = acc + (1 + if origV qf = 0 ∧ origX qf * S < R then S else 0) from rfl, hacc, add_assoc]
        congr 1
        have hsp : ∀ i : Fin nO, (if i.1 < q + 1 then (1 + if origV i = 0 ∧ origX i * S < R then S else 0) else 0) =
            (if i.1 < q then (1 + if origV i = 0 ∧ origX i * S < R then S else 0) else 0) +
            (if i = qf then (1 + if origV i = 0 ∧ origX i * S < R then S else 0) else 0) := fun i => by
          by_cases h1 : i.1 < q
          · have hne : i ≠ qf := fun heq => by subst heq; dsimp [qf] at h1; omega
            simp [h1, hne, show i.1 < q + 1 by omega]
          · by_cases heq : i = qf
            · subst heq; simp [qf]
            · have h2 : ¬ i.1 < q + 1 := by intro hlt; exact heq (Fin.ext (by dsimp [qf]; omega))
              simp [h1, heq, h2]
        rw [Finset.sum_congr rfl fun i _ => hsp i, Finset.sum_add_distrib]; simp
      obtain ⟨kRem, rF, mF, hkRem, hrF7, hmF15, hmF20, hmFpres, dRem⟩ :=
        ih (q + 1) acc' (by omega) hacc' (Function.update (Function.update (Function.update rC 6 (BitVec.ofNat w (SBase + 15))) 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)) m3
          (by simp [hrC7]) (by simp [m3])
          (by simp [m3, m2, Function.update_of_ne (by omega : SBase + 16 ≠ SBase + 15)])
          (by simp [m3, m2, m1, Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 15), Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 16), Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 20), hm17])
          (by simp [m3, m2, m1, Function.update_of_ne (by omega : SBase + 20 ≠ SBase + 15), Function.update_of_ne (by omega : SBase + 20 ≠ SBase + 16)])
          (fun a h15 h16 h17 h20 => by simp [m3, Function.update_of_ne h15, hm2Pres a h15 h16 h17 h20])
      have dStep : DetExec prog (18 + 9 + kB + 3 + 3) { st with pc := pcSO, regs := r, mem := m }
          { st with pc := pcSO, regs := Function.update (Function.update (Function.update rC 6 (BitVec.ofNat w (SBase + 15))) 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), mem := m3 } := by
        dsimp only at dStore; rw [hrC0] at dStore
        exact (((dC1.trans dC2).trans dC3).trans dStore).trans dJmp
      exact ⟨18 + 9 + kB + 3 + 3 + kRem, rF, mF, by omega, hrF7, hmF15, hmF20, hmFpres, dStep.trans dRem⟩
  exact hLoop nO 0 initSz (by omega) (by simp) r0 m0 hr0_7 hm0_15 hm0_16 hm0_17 (by simpa using hm0_20) hm0_pres

/-- Helper: `phase4SizeMid` (len `25`, `25` steps). -/
private lemma phase4SizeMid_spec {w : ℕ} {prog : RAMProgram}
    {pcSM SBase memBound cp nO nA nI nT curSz : ℕ}
    (hAt : progAt prog pcSM phase4SizeMid)
    (hDisj : memBound + 19 ≤ SBase) (hCpEnd : cp + 4 + 2 * nO + nA + nI ≤ memBound) (hSBase : SBase + 32 < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmCp : st.mem (SBase + 14) = BitVec.ofNat w cp)
    (hmNA : st.mem (cp + 1) = BitVec.ofNat w nA)
    (hmNI : st.mem (cp + 2) = BitVec.ofNat w nI)
    (hmNT : st.mem (cp + 3) = BitVec.ofNat w nT)
    (r0 : Fin 8 → BitVec w) (m0 : ℕ → BitVec w)
    (hr0_7 : r0 7 = BitVec.ofNat w SBase)
    (hm0_15 : m0 (SBase + 15) = BitVec.ofNat w curSz)
    (hm0_20 : m0 (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * nO))
    (hm0_pres : ∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m0 a = st.mem a) :
    ∃ r1 m1, r1 7 = BitVec.ofNat w SBase ∧
      m1 (SBase + 15) = BitVec.ofNat w curSz ∧
      m1 (SBase + 16) = BitVec.ofNat w 0 ∧
      m1 (SBase + 17) = BitVec.ofNat w nT ∧
      m1 (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * nO + nA + nI) ∧
      (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m1 a = st.mem a) ∧
      DetExec prog 25 { st with pc := pcSM, regs := r0, mem := m0 } { st with pc := pcSM + 25, regs := r1, mem := m1 } := by
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 14).length = 3)
  obtain ⟨h3, h⟩ := progAt_cons_peel h; obtain ⟨h4, h⟩ := progAt_cons_peel h
  obtain ⟨h5, h⟩ := progAt_cons_peel h; obtain ⟨h6, h⟩ := progAt_cons_peel h
  obtain ⟨h7, h⟩ := progAt_cons_peel h; obtain ⟨h8, h⟩ := progAt_cons_peel h
  obtain ⟨h9, h⟩ := progAt_cons_peel h
  obtain ⟨h10, h⟩ := progAt_peel h (by rfl : (storeVar 17 3).length = 3)
  obtain ⟨h13, h⟩ := progAt_peel h (by rfl : (loadVar 4 20).length = 3)
  obtain ⟨h16, h⟩ := progAt_cons_peel h; obtain ⟨h17, h⟩ := progAt_cons_peel h
  obtain ⟨h18, h⟩ := progAt_peel h (by rfl : (storeVar 20 4).length = 3)
  obtain ⟨h21, h22⟩ := progAt_cons_peel h
  -- Chunk A (13 steps): loads `nA` (`r1`), `nI` (`r2`), stores `nT` to `SBase + 17`
  set mA := Function.update m0 (SBase + 17) (BitVec.ofNat w nT)
  have hA : ∃ rA, rA 1 = BitVec.ofNat w nA ∧ rA 2 = BitVec.ofNat w nI ∧ rA 7 = BitVec.ofNat w SBase ∧
      DetExec prog 13 { st with pc := pcSM, regs := r0, mem := m0 } { st with pc := pcSM + 13, regs := rA, mem := mA } := by
    have d0 := detExec_loadVar (by decide) (by decide) h0 { st with pc := pcSM, regs := r0, mem := m0 } rfl hh hr0_7 (by omega)
    set s1 := { st with pc := pcSM + 3, regs := Function.update (Function.update r0 6 (BitVec.ofNat w (SBase + 14))) 0 (m0 (SBase + 14)), mem := m0 }
    have hs1r0 : s1.regs 0 = BitVec.ofNat w cp := by simp [s1, hm0_pres (SBase + 14) (by omega) (by omega) (by omega) (by omega), hmCp]
    have d1 := detExec_loadImm (st := s1) hh h3
    set s2 := { s1 with pc := pcSM + 4, regs := Function.update s1.regs 5 (BitVec.ofNat w 1) }
    have d2 := detExec_add (st := s2) hh h4
    set s3 := { s2 with pc := pcSM + 5, regs := Function.update s2.regs 0 (s2.regs 0 + s2.regs 5) }
    have hs3r0 : s3.regs 0 = BitVec.ofNat w (cp + 1) := by simp [s3, s2, hs1r0, bv_ofNat_add]
    have d3 := detExec_loadMem (st := s3) hh h5
    set s4 := { s3 with pc := pcSM + 6, regs := Function.update s3.regs 1 (s3.mem (s3.regs 0).toNat) }
    have hs4r1 : s4.regs 1 = BitVec.ofNat w nA := by
      dsimp only [s4]; rw [Function.update_self, hs3r0, bv_toNat_ofNat_lt (by omega : cp + 1 < 2 ^ w)]
      change m0 (cp + 1) = BitVec.ofNat w nA; rw [hm0_pres (cp + 1) (by omega) (by omega) (by omega) (by omega), hmNA]
    have d4 := detExec_add (st := s4) hh h6
    set s5 := { s4 with pc := pcSM + 7, regs := Function.update s4.regs 0 (s4.regs 0 + s4.regs 5) }
    have hs5r0 : s5.regs 0 = BitVec.ofNat w (cp + 2) := by
      have h0' : s4.regs 0 = BitVec.ofNat w (cp + 1) := by simp [s4, hs3r0]
      have h5' : s4.regs 5 = BitVec.ofNat w 1 := by simp [s4, s3, s2]
      dsimp only [s5]; rw [Function.update_self, h0', h5', bv_ofNat_add, show cp + 1 + 1 = cp + 2 by omega]
    have d5 := detExec_loadMem (st := s5) hh h7
    set s6 := { s5 with pc := pcSM + 8, regs := Function.update s5.regs 2 (s5.mem (s5.regs 0).toNat) }
    have hs6r2 : s6.regs 2 = BitVec.ofNat w nI := by
      dsimp only [s6]; rw [Function.update_self, hs5r0, bv_toNat_ofNat_lt (by omega : cp + 2 < 2 ^ w)]
      change m0 (cp + 2) = BitVec.ofNat w nI; rw [hm0_pres (cp + 2) (by omega) (by omega) (by omega) (by omega), hmNI]
    have d6 := detExec_add (st := s6) hh h8
    set s7 := { s6 with pc := pcSM + 9, regs := Function.update s6.regs 0 (s6.regs 0 + s6.regs 5) }
    have hs7r0 : s7.regs 0 = BitVec.ofNat w (cp + 3) := by
      have h0' : s6.regs 0 = BitVec.ofNat w (cp + 2) := by simp [s6, hs5r0]
      have h5' : s6.regs 5 = BitVec.ofNat w 1 := by simp [s6, s5, s4, s3, s2]
      dsimp only [s7]; rw [Function.update_self, h0', h5', bv_ofNat_add, show cp + 2 + 1 = cp + 3 by omega]
    have d7 := detExec_loadMem (st := s7) hh h9
    set s8 := { s7 with pc := pcSM + 10, regs := Function.update s7.regs 3 (s7.mem (s7.regs 0).toNat) }
    have hs8r3 : s8.regs 3 = BitVec.ofNat w nT := by
      dsimp only [s8]; rw [Function.update_self, hs7r0, bv_toNat_ofNat_lt (by omega : cp + 3 < 2 ^ w)]
      change m0 (cp + 3) = BitVec.ofNat w nT; rw [hm0_pres (cp + 3) (by omega) (by omega) (by omega) (by omega), hmNT]
    have d8 := detExec_storeVar (by decide) h10 s8 rfl hh (by simpa [s8, s7, s6, s5, s4, s3, s2, s1] using hr0_7) (by omega)
    refine ⟨Function.update s8.regs 6 (BitVec.ofNat w (SBase + 17)), by simp [s8, s7, s6, s5, hs4r1],
      by simp [s8, s7, hs6r2], by simp [s8, s7, s6, s5, s4, s3, s2, s1, hr0_7], ?_⟩
    have dall := (((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7).trans d8
    have heq : { s8 with pc := pcSM + 13, regs := Function.update s8.regs 6 (BitVec.ofNat w (SBase + 17)), mem := Function.update s8.mem (SBase + 17) (s8.regs 3) } =
        { st with pc := pcSM + 13, regs := Function.update s8.regs 6 (BitVec.ofNat w (SBase + 17)), mem := mA } := by
      cases st; dsimp only; rw [hs8r3]
    exact heq ▸ dall
  obtain ⟨rA, hrA1, hrA2, hrA7, dA⟩ := hA
  -- Chunk B (12 steps): `SBase + 20 := attBase`, `SBase + 16 := 0`
  have d9 := detExec_loadVar (by decide) (by decide) h13 { st with pc := pcSM + 13, regs := rA, mem := mA } rfl hh hrA7 (by omega)
  set s10 := { st with pc := pcSM + 16, regs := Function.update (Function.update rA 6 (BitVec.ofNat w (SBase + 20))) 4 (mA (SBase + 20)), mem := mA }
  have hs10r4 : s10.regs 4 = BitVec.ofNat w (cp + 4 + 2 * nO) := by simp [s10, mA, Function.update_of_ne (by omega : SBase + 20 ≠ SBase + 17), hm0_20]
  have d10 := detExec_add (st := s10) hh h16
  set s11 := { s10 with pc := pcSM + 17, regs := Function.update s10.regs 4 (s10.regs 4 + s10.regs 1) }
  have d11 := detExec_add (st := s11) hh h17
  set s12 := { s11 with pc := pcSM + 18, regs := Function.update s11.regs 4 (s11.regs 4 + s11.regs 2) }
  have hs12r4 : s12.regs 4 = BitVec.ofNat w (cp + 4 + 2 * nO + nA + nI) := by
    have h4' : s11.regs 4 = BitVec.ofNat w (cp + 4 + 2 * nO + nA) := by
      have h1' : s10.regs 1 = BitVec.ofNat w nA := by simp [s10, hrA1]
      dsimp only [s11]; rw [Function.update_self, hs10r4, h1', bv_ofNat_add]
    have h2' : s11.regs 2 = BitVec.ofNat w nI := by simp [s11, s10, hrA2]
    dsimp only [s12]; rw [Function.update_self, h4', h2', bv_ofNat_add]
  have d12 := detExec_storeVar (by decide) h18 s12 rfl hh (by simpa [s12, s11, s10] using hrA7) (by omega)
  set s13 := { s12 with pc := pcSM + 21, regs := Function.update s12.regs 6 (BitVec.ofNat w (SBase + 20)), mem := Function.update mA (SBase + 20) (s12.regs 4) }
  have d13 := detExec_loadImm (st := s13) hh h21
  set s14 := { s13 with pc := pcSM + 22, regs := Function.update s13.regs 0 (BitVec.ofNat w 0) }
  have d14 := detExec_storeVar (by decide) h22 s14 rfl hh (by simpa [s14, s13, s12, s11, s10] using hrA7) (by omega)
  set mB := Function.update s14.mem (SBase + 16) (s14.regs 0)
  refine ⟨Function.update s14.regs 6 (BitVec.ofNat w (SBase + 16)), mB, by simp [s14, s13, s12, s11, s10, hrA7],
    by simp [mB, s14, s13, mA, Function.update_of_ne (by omega : SBase + 15 ≠ SBase + 16), Function.update_of_ne (by omega : SBase + 15 ≠ SBase + 20), Function.update_of_ne (by omega : SBase + 15 ≠ SBase + 17), hm0_15],
    by simp [mB, s14],
    by simp [mB, s14, s13, mA, Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 16), Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 20)],
    by simp [mB, s14, s13, hs12r4, Function.update_of_ne (by omega : SBase + 20 ≠ SBase + 16)],
    fun a h15 h16 h17 h20 => by simp [mB, s14, s13, mA, Function.update_of_ne h16, Function.update_of_ne h20, Function.update_of_ne h17, hm0_pres a h15 h16 h17 h20],
    ?_⟩
  have dB := ((((d9.trans d10).trans d11).trans d12).trans d13).trans d14
  have hseq : { s14 with pc := pcSM + 25, regs := Function.update s14.regs 6 (BitVec.ofNat w (SBase + 16)), mem := mB } =
      { st with pc := pcSM + 25, regs := Function.update s14.regs 6 (BitVec.ofNat w (SBase + 16)), mem := mB } := by
    cases st; rfl
  exact dA.trans (hseq ▸ dB)

/-- Helper: `phase4SizeAtt` loop (`pcSA .. pcSA + 62`, exits to `pcSA + 63`). -/
private lemma phase4SizeAtt_spec {w : ℕ} (hw : 4 ≤ w) {prog : RAMProgram}
    {pcSA SBase memBound outerWPtr numOuter attBase nT initSz : ℕ}
    (outerW : Fin numOuter → ℕ) (attF5 attF6 : Fin nT → ℕ)
    (hAttF5 : ∀ j' : Fin nT, attF5 j' ≤ 1) (hAttF6 : ∀ j' : Fin nT, attF5 j' = 1 → attF6 j' < numOuter)
    (hAt : progAt prog pcSA (phase4SizeAtt pcSA))
    (hDisj : memBound + 19 ≤ SBase) (hOWP : outerWPtr + numOuter ≤ memBound)
    (hAttEnd : attBase + 7 * nT ≤ memBound) (hSBase : SBase + 32 < 2 ^ w)
    (hOWlt : ∀ b : Fin numOuter, outerW b < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmOWP : st.mem (SBase + 3) = BitVec.ofNat w outerWPtr)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmAtt : ∀ j' : Fin nT,
      st.mem (attBase + 7 * j'.1 + 5) = BitVec.ofNat w (attF5 j') ∧
      st.mem (attBase + 7 * j'.1 + 6) = BitVec.ofNat w (attF6 j'))
    (hmOW : ∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b))
    (r0 : Fin 8 → BitVec w) (m0 : ℕ → BitVec w)
    (hr0_7 : r0 7 = BitVec.ofNat w SBase)
    (hm0_15 : m0 (SBase + 15) = BitVec.ofNat w initSz)
    (hm0_16 : m0 (SBase + 16) = BitVec.ofNat w 0)
    (hm0_17 : m0 (SBase + 17) = BitVec.ofNat w nT)
    (hm0_20 : m0 (SBase + 20) = BitVec.ofNat w attBase)
    (hm0_pres : ∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m0 a = st.mem a) :
    let szAtt := ∑ j' : Fin nT, if attF5 j' = 0 then 1 else
      let b := attF6 j'
      let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
      (aw + w - 1) / w
    ∃ steps r' m',
      steps ≤ 60 * nT + 7 * szAtt + 10 ∧
      r' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 15) = BitVec.ofNat w (initSz + szAtt) ∧
      (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m' a = st.mem a) ∧
      DetExec prog steps { st with pc := pcSA, regs := r0, mem := m0 }
        { st with pc := pcSA + 63, regs := r', mem := m' } := by
  dsimp only
  set szAtt := ∑ j' : Fin nT, if attF5 j' = 0 then 1 else
    let b := attF6 j'
    let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
    (aw + w - 1) / w
  have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
  have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨hA0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 16).length = 3)
  obtain ⟨hA3, h⟩ := progAt_peel h (by rfl : (loadVar 1 17).length = 3)
  obtain ⟨hA6, h⟩ := progAt_cons_peel h
  obtain ⟨hA7, h⟩ := progAt_peel h (by rfl : (jmp (pcSA + 63)).length = 3)
  obtain ⟨hA10, h⟩ := progAt_cons_peel h; obtain ⟨hA11, h⟩ := progAt_cons_peel h
  obtain ⟨hA12, h⟩ := progAt_peel h (by rfl : (storeVar 16 0).length = 3)
  obtain ⟨hA15, h⟩ := progAt_peel h (by rfl : (loadVar 2 20).length = 3)
  obtain ⟨hA18, h⟩ := progAt_cons_peel h; obtain ⟨hA19, h⟩ := progAt_cons_peel h
  obtain ⟨hA20, h⟩ := progAt_cons_peel h; obtain ⟨hA21, h⟩ := progAt_cons_peel h
  obtain ⟨hA22, h⟩ := progAt_cons_peel h; obtain ⟨hA23, h⟩ := progAt_cons_peel h
  obtain ⟨hA24, h⟩ := progAt_cons_peel h
  obtain ⟨hA25, h⟩ := progAt_peel h (by rfl : (storeVar 20 3).length = 3)
  obtain ⟨hA28, h⟩ := progAt_peel h (by rfl : (loadVar 0 15).length = 3)
  obtain ⟨hA31, h⟩ := progAt_cons_peel h; obtain ⟨hA32, h⟩ := progAt_cons_peel h
  obtain ⟨hA33, h⟩ := progAt_cons_peel h
  obtain ⟨hA34, h⟩ := progAt_peel h (by rfl : (jmp (pcSA + 57)).length = 3)
  obtain ⟨hA37, h⟩ := progAt_peel h (by rfl : (loadVar 2 3).length = 3)
  obtain ⟨hA40, h⟩ := progAt_cons_peel h; obtain ⟨hA41, h⟩ := progAt_cons_peel h
  obtain ⟨hA42, h⟩ := progAt_peel h (by rfl : (loadTape 2 7).length = 4)
  obtain ⟨hA46, h⟩ := progAt_cons_peel h; obtain ⟨hA47, h⟩ := progAt_cons_peel h
  obtain ⟨hA48, h⟩ := progAt_peel h (by rfl : (jmp (pcSA + 57)).length = 3)
  obtain ⟨hA51, h⟩ := progAt_cons_peel h; obtain ⟨hA52, h⟩ := progAt_cons_peel h
  obtain ⟨hA53, h⟩ := progAt_cons_peel h
  obtain ⟨hA54, h⟩ := progAt_peel h (by rfl : (jmp (pcSA + 47)).length = 3)
  obtain ⟨hA57, hA60⟩ := progAt_peel h (by rfl : (storeVar 15 0).length = 3)
  -- Inner `ceilDivW` loop (`pcSA + 47 .. pcSA + 56`, exits to `pcSA + 57`)
  have hDivLoop : ∀ (qCnt aw cur : ℕ) (hq : (aw + w - 1) / w = qCnt) (hawLt : aw < 2 ^ w)
      (r : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      r 0 = BitVec.ofNat w cur → r 1 = BitVec.ofNat w aw → r 2 = BitVec.ofNat w w →
      r 3 = BitVec.ofNat w 0 → r 4 = BitVec.ofNat w 1 → r 7 = BitVec.ofNat w SBase →
      ∃ kD rD, kD ≤ 7 * qCnt + 4 ∧ rD 0 = BitVec.ofNat w (cur + qCnt) ∧ rD 7 = BitVec.ofNat w SBase ∧
        DetExec prog kD { st with pc := pcSA + 47, regs := r, mem := m }
          { st with pc := pcSA + 57, regs := rD, mem := m } := by
    intro qCnt
    induction qCnt with
    | zero =>
      intro aw cur hq hawLt r m hr0 hr1 hr2 hr3 hr4 hr7d
      have haw0 : aw = 0 := by
        by_contra hne
        have : 1 ≤ (aw + w - 1) / w := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      have d0 := detExec_branchLt_false (st := { st with pc := pcSA + 47, regs := r, mem := m }) hh hA47 (by simp [hr3, hr1, haw0])
      have d1 := detExec_jmp (by omega) hA48 { st with pc := pcSA + 48, regs := r, mem := m } rfl hh
      exact ⟨4, Function.update (Function.update r 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), by omega, by simp [hr0], by simp [hr7d], d0.trans d1⟩
    | succ qCnt ih =>
      intro aw cur hq hawLt r m hr0 hr1 hr2 hr3 hr4 hr7d
      have hawPos : 0 < aw := by
        by_contra h0; push_neg at h0; have haw0 : aw = 0 := by omega
        rw [haw0] at hq; have : (0 + w - 1) / w = 0 := Nat.div_eq_of_lt (by omega); omega
      have d0 : DetExec prog 1 { st with pc := pcSA + 47, regs := r, mem := m } { st with pc := pcSA + 51, regs := r, mem := m } :=
        detExec_branchLt_true hh hA47 (by simp [hr3, hr1, bv_toNat_ofNat_lt hawLt]; exact hawPos)
      have d1 := detExec_add (st := { st with pc := pcSA + 51, regs := r, mem := m }) hh hA51
      set r1' := Function.update r 0 (r 0 + r 4)
      have hr1'0 : r1' 0 = BitVec.ofNat w (cur + 1) := by simp [r1', hr0, hr4, bv_ofNat_add]
      by_cases hltW : aw < w
      · have hq0 : qCnt = 0 := by
          have : (aw + w - 1) / w < 2 := Nat.div_lt_of_lt_mul (by omega : aw + w - 1 < w * 2); omega
        have d2 : DetExec prog 1 { st with pc := pcSA + 52, regs := r1', mem := m } { st with pc := pcSA + 57, regs := r1', mem := m } :=
          detExec_branchLt_true hh hA52 (by simp [r1', hr1, hr2, bv_toNat_ofNat_lt hawLt, bv_toNat_ofNat_lt hwlt]; exact hltW)
        exact ⟨3, r1', by omega, by rw [hr1'0, hq0], by simp [r1', hr7d], (d0.trans d1).trans d2⟩
      · have d2 := detExec_branchLt_false (st := { st with pc := pcSA + 52, regs := r1', mem := m }) hh hA52
          (by simp [r1', hr1, hr2, bv_toNat_ofNat_lt hawLt, bv_toNat_ofNat_lt hwlt]; omega)
        have d3 := detExec_sub (st := { st with pc := pcSA + 53, regs := r1', mem := m }) hh hA53
        set r2' := Function.update r1' 1 (r1' 1 - r1' 2)
        have hr2'1 : r2' 1 = BitVec.ofNat w (aw - w) := by
          simp only [r2', Function.update_self, r1', Function.update_of_ne (by decide : (1 : Fin 8) ≠ 0),
            Function.update_of_ne (by decide : (2 : Fin 8) ≠ 0), hr1, hr2]
          exact bv_ofNat_sub (by omega) hawLt
        have d4 := detExec_jmp (by omega) hA54 { st with pc := pcSA + 54, regs := r2', mem := m } rfl hh
        have hq' : (aw - w + w - 1) / w = qCnt := by
          have heq : aw + w - 1 = (aw - w + w - 1) + w := by omega
          rw [heq, Nat.add_div_right _ (by omega)] at hq; omega
        obtain ⟨kR, rF, hkR, hrF0, hrF7, dR⟩ :=
          ih (aw - w) (cur + 1) hq' (by omega) (Function.update (Function.update r2' 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)) m
            (by simp [r2', hr1'0]) (by simp [hr2'1]) (by simp [r2', r1', hr2])
            (by simp [r2', r1', hr3]) (by simp [r2', r1', hr4]) (by simp [r2', r1', hr7d])
        exact ⟨7 + kR, rF, by omega, by rw [hrF0, show cur + 1 + qCnt = cur + (qCnt + 1) by omega], hrF7,
          ((((d0.trans d1).trans d2).trans d3).trans d4).trans dR⟩
  -- Outer Att loop
  have hLoop : ∀ (rem j' acc : ℕ) (hj : j' + rem = nT)
      (hacc : acc = initSz + ∑ i : Fin nT, if i.1 < j' then
        if attF5 i = 0 then 1 else let b := attF6 i; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w
        else 0)
      (r : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      r 7 = BitVec.ofNat w SBase →
      m (SBase + 15) = BitVec.ofNat w acc →
      m (SBase + 16) = BitVec.ofNat w j' →
      m (SBase + 17) = BitVec.ofNat w nT →
      m (SBase + 20) = BitVec.ofNat w (attBase + 7 * j') →
      (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m a = st.mem a) →
      ∃ steps r' m',
        steps ≤ 60 * rem + 7 * (∑ i : Fin nT, if j' ≤ i.1 then
          if attF5 i = 0 then 1 else let b := attF6 i; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w
          else 0) + 10 ∧
        r' 7 = BitVec.ofNat w SBase ∧
        m' (SBase + 15) = BitVec.ofNat w (initSz + szAtt) ∧
        (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m' a = st.mem a) ∧
        DetExec prog steps { st with pc := pcSA, regs := r, mem := m }
          { st with pc := pcSA + 63, regs := r', mem := m' } := by
    intro rem
    induction rem with
    | zero =>
      intro j' acc hj hacc r m hr7m hm15 hm16 hm17 hm20 hpres
      have hjn : j' = nT := by omega
      have haccEq : acc = initSz + szAtt := by
        rw [hacc, hjn]; congr 1; exact Finset.sum_congr rfl fun i _ => by simp [i.2]
      have d0 := detExec_loadVar (by decide) (by decide) hA0 { st with pc := pcSA, regs := r, mem := m } rfl hh hr7m (by omega)
      set s1 := { st with pc := pcSA + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 16))) 0 (m (SBase + 16)), mem := m }
      have d1 := detExec_loadVar (by decide) (by decide) hA3 s1 rfl hh (by simpa [s1] using hr7m) (by omega)
      set s2 := { s1 with pc := pcSA + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 17))) 1 (s1.mem (SBase + 17)) }
      have d2 := detExec_branchLt_false (st := s2) hh hA6
        (by simp [s2, s1, hm16, hm17, hjn, bv_toNat_ofNat_lt (by omega : nT < 2 ^ w)])
      have d3 := detExec_jmp (by omega) hA7 { s2 with pc := pcSA + 7 } rfl hh
      refine ⟨10, Function.update (Function.update s2.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), m,
        by omega, by simp [s2, s1, hr7m], by rw [hm15, haccEq], hpres, ((d0.trans d1).trans d2).trans d3⟩
    | succ rem ih =>
      intro j' acc hj hacc r m hr7m hm15 hm16 hm17 hm20 hpres
      have hjlt : j' < nT := by omega
      let jf : Fin nT := ⟨j', hjlt⟩
      let delta := if attF5 jf = 0 then 1 else let b := attF6 jf; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w
      -- Chunk 1 (15 steps): `pcSA → pcSA + 18`, `j' := j' + 1`, `r2 := attBase + 7*j'`
      set m1 := Function.update m (SBase + 16) (BitVec.ofNat w (j' + 1))
      have hC1 : ∃ rA, rA 2 = BitVec.ofNat w (attBase + 7 * j') ∧ rA 7 = BitVec.ofNat w SBase ∧
          DetExec prog 15 { st with pc := pcSA, regs := r, mem := m } { st with pc := pcSA + 18, regs := rA, mem := m1 } := by
        have d0 := detExec_loadVar (by decide) (by decide) hA0 { st with pc := pcSA, regs := r, mem := m } rfl hh hr7m (by omega)
        set s1 := { st with pc := pcSA + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 16))) 0 (m (SBase + 16)), mem := m }
        have d1 := detExec_loadVar (by decide) (by decide) hA3 s1 rfl hh (by simpa [s1] using hr7m) (by omega)
        set s2 := { s1 with pc := pcSA + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 17))) 1 (s1.mem (SBase + 17)) }
        have d2 : DetExec prog 1 s2 { s2 with pc := pcSA + 10 } :=
          detExec_branchLt_true hh hA6 (by simp [s2, s1, hm16, hm17, bv_toNat_ofNat_lt (by omega : j' < 2 ^ w), bv_toNat_ofNat_lt (by omega : nT < 2 ^ w), hjlt])
        have d3 := detExec_loadImm (st := { s2 with pc := pcSA + 10 }) hh hA10
        set s4 := { s2 with pc := pcSA + 11, regs := Function.update s2.regs 5 (BitVec.ofNat w 1) }
        have d4 := detExec_add (st := s4) hh hA11
        set s5 := { s4 with pc := pcSA + 12, regs := Function.update s4.regs 0 (s4.regs 0 + s4.regs 5) }
        have hs5r0 : s5.regs 0 = BitVec.ofNat w (j' + 1) := by simp [s5, s4, s2, s1, hm16, bv_ofNat_add]
        have d5 := detExec_storeVar (by decide) hA12 s5 rfl hh (by simpa [s5, s4, s2, s1] using hr7m) (by omega)
        set s6 := { s5 with pc := pcSA + 15, regs := Function.update s5.regs 6 (BitVec.ofNat w (SBase + 16)), mem := Function.update m (SBase + 16) (s5.regs 0) }
        have d6 := detExec_loadVar (by decide) (by decide) hA15 s6 rfl hh (by simpa [s6, s5, s4, s2, s1] using hr7m) (by omega)
        refine ⟨Function.update (Function.update s6.regs 6 (BitVec.ofNat w (SBase + 20))) 2 (s6.mem (SBase + 20)),
          by simp [s6, Function.update_of_ne (by omega : SBase + 20 ≠ SBase + 16), hm20],
          by simp [s6, s5, s4, s2, s1, hr7m], ?_⟩
        have dall := (((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6
        have heq : { s6 with pc := pcSA + 18, regs := Function.update (Function.update s6.regs 6 (BitVec.ofNat w (SBase + 20))) 2 (s6.mem (SBase + 20)) } =
            { st with pc := pcSA + 18, regs := Function.update (Function.update s6.regs 6 (BitVec.ofNat w (SBase + 20))) 2 (s6.mem (SBase + 20)), mem := m1 } := by
          cases st; dsimp only [s6, m1]; rw [hs5r0]
        exact heq ▸ dall
      obtain ⟨rA, hrA2, hrA7, dC1⟩ := hC1
      -- Chunk 2 (14 steps): `pcSA + 18 → pcSA + 32`, reads `f5, f6`, updates `curPtr`, loads `r0 := acc, r3 := 0, r5 := 1`
      set m2 := Function.update m1 (SBase + 20) (BitVec.ofNat w (attBase + 7 * (j' + 1)))
      have hm2Pres : ∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m2 a = st.mem a :=
        fun a h15 h16 h17 h20 => by simp [m2, m1, Function.update_of_ne h20, Function.update_of_ne h16, hpres a h15 h16 h17 h20]
      have hC2 : ∃ rB, rB 0 = BitVec.ofNat w acc ∧ rB 1 = BitVec.ofNat w (attF6 jf) ∧
          rB 3 = BitVec.ofNat w 0 ∧ rB 4 = BitVec.ofNat w (attF5 jf) ∧ rB 5 = BitVec.ofNat w 1 ∧ rB 7 = BitVec.ofNat w SBase ∧
          DetExec prog 14 { st with pc := pcSA + 18, regs := rA, mem := m1 } { st with pc := pcSA + 32, regs := rB, mem := m2 } := by
        have d7 := detExec_loadImm (st := { st with pc := pcSA + 18, regs := rA, mem := m1 }) hh hA18
        set s8 := { st with pc := pcSA + 19, regs := Function.update rA 5 (BitVec.ofNat w 5), mem := m1 }
        have d8 := detExec_add (st := s8) hh hA19
        set s9 := { s8 with pc := pcSA + 20, regs := Function.update s8.regs 3 (s8.regs 2 + s8.regs 5) }
        have hs9r3 : s9.regs 3 = BitVec.ofNat w (attBase + 7 * j' + 5) := by simp [s9, s8, hrA2, bv_ofNat_add]
        have d9 := detExec_loadMem (st := s9) hh hA20
        set s10 := { s9 with pc := pcSA + 21, regs := Function.update s9.regs 4 (s9.mem (s9.regs 3).toNat) }
        have hs10r4 : s10.regs 4 = BitVec.ofNat w (attF5 jf) := by
          dsimp only [s10]; rw [Function.update_self, hs9r3, bv_toNat_ofNat_lt (by omega : attBase + 7 * j' + 5 < 2 ^ w)]
          change m1 (attBase + 7 * j' + 5) = BitVec.ofNat w (attF5 jf)
          rw [show m1 (attBase + 7 * j' + 5) = m (attBase + 7 * j' + 5) from Function.update_of_ne (by omega) _ _,
              hpres (attBase + 7 * j' + 5) (by omega) (by omega) (by omega) (by omega)]
          exact (hmAtt jf).1
        have d10 := detExec_loadImm (st := s10) hh hA21
        set s11 := { s10 with pc := pcSA + 22, regs := Function.update s10.regs 5 (BitVec.ofNat w 1) }
        have d11 := detExec_add (st := s11) hh hA22
        set s12 := { s11 with pc := pcSA + 23, regs := Function.update s11.regs 3 (s11.regs 3 + s11.regs 5) }
        have hs12r3 : s12.regs 3 = BitVec.ofNat w (attBase + 7 * j' + 6) := by
          have h3' : s11.regs 3 = BitVec.ofNat w (attBase + 7 * j' + 5) := by simp [s11, s10, hs9r3]
          dsimp only [s12]; rw [Function.update_self, h3']; simp [s11, bv_ofNat_add, show attBase + 7 * j' + 5 + 1 = attBase + 7 * j' + 6 by omega]
        have d12 := detExec_loadMem (st := s12) hh hA23
        set s13 := { s12 with pc := pcSA + 24, regs := Function.update s12.regs 1 (s12.mem (s12.regs 3).toNat) }
        have hs13r1 : s13.regs 1 = BitVec.ofNat w (attF6 jf) := by
          dsimp only [s13]; rw [Function.update_self, hs12r3, bv_toNat_ofNat_lt (by omega : attBase + 7 * j' + 6 < 2 ^ w)]
          change m1 (attBase + 7 * j' + 6) = BitVec.ofNat w (attF6 jf)
          rw [show m1 (attBase + 7 * j' + 6) = m (attBase + 7 * j' + 6) from Function.update_of_ne (by omega) _ _,
              hpres (attBase + 7 * j' + 6) (by omega) (by omega) (by omega) (by omega)]
          exact (hmAtt jf).2
        have d13 := detExec_add (st := s13) hh hA24
        set s14 := { s13 with pc := pcSA + 25, regs := Function.update s13.regs 3 (s13.regs 3 + s13.regs 5) }
        have hs14r3 : s14.regs 3 = BitVec.ofNat w (attBase + 7 * (j' + 1)) := by
          have h3' : s13.regs 3 = BitVec.ofNat w (attBase + 7 * j' + 6) := by simp [s13, hs12r3]
          have h5' : s13.regs 5 = BitVec.ofNat w 1 := by simp [s13, s12, s11]
          dsimp only [s14]; rw [Function.update_self, h3', h5', bv_ofNat_add, show attBase + 7 * j' + 6 + 1 = attBase + 7 * (j' + 1) by omega]
        have d14 := detExec_storeVar (by decide) hA25 s14 rfl hh (by simpa [s14, s13, s12, s11, s10, s9, s8] using hrA7) (by omega)
        set s15 := { s14 with pc := pcSA + 28, regs := Function.update s14.regs 6 (BitVec.ofNat w (SBase + 20)), mem := Function.update m1 (SBase + 20) (s14.regs 3) }
        have d15 := detExec_loadVar (by decide) (by decide) hA28 s15 rfl hh (by simpa [s15, s14, s13, s12, s11, s10, s9, s8] using hrA7) (by omega)
        set s16 := { s15 with pc := pcSA + 31, regs := Function.update (Function.update s15.regs 6 (BitVec.ofNat w (SBase + 15))) 0 (s15.mem (SBase + 15)) }
        have d16 := detExec_loadImm (st := s16) hh hA31
        refine ⟨Function.update s16.regs 3 (BitVec.ofNat w 0),
          by simp [s16, s15, m1, Function.update_of_ne (by omega : SBase + 15 ≠ SBase + 20), Function.update_of_ne (by omega : SBase + 15 ≠ SBase + 16), hm15],
          by simp [s16, s15, s14, hs13r1], by simp,
          by simp [s16, s15, s14, s13, s12, s11, hs10r4], by simp [s16, s15, s14, s13, s12, s11],
          by simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, hrA7], ?_⟩
        have dall := (((((((((d7.trans d8).trans d9).trans d10).trans d11).trans d12).trans d13).trans d14).trans d15).trans d16)
        have heq : { s16 with pc := pcSA + 32, regs := Function.update s16.regs 3 (BitVec.ofNat w 0) } =
            { st with pc := pcSA + 32, regs := Function.update s16.regs 3 (BitVec.ofNat w 0), mem := m2 } := by
          cases st; dsimp only [s16, s15, m2]; rw [hs14r3]
        exact heq ▸ dall
      obtain ⟨rB, hrB0, hrB1, hrB3, hrB4, hrB5, hrB7, dC2⟩ := hC2
      -- Chunk 3 (≤ 15 + 7 * delta steps): `pcSA + 32 → pcSA + 57`
      have hC3 : ∃ kB rC, kB ≤ 15 + 7 * delta ∧ rC 0 = BitVec.ofNat w (acc + delta) ∧ rC 7 = BitVec.ofNat w SBase ∧
          DetExec prog kB { st with pc := pcSA + 32, regs := rB, mem := m2 } { st with pc := pcSA + 57, regs := rC, mem := m2 } := by
        by_cases hf5 : attF5 jf = 0
        · have hdelta : delta = 1 := by simp [delta, hf5]
          have d17 := detExec_branchLt_false (st := { st with pc := pcSA + 32, regs := rB, mem := m2 }) hh hA32 (by simp [hrB3, hrB4, hf5])
          have d18 := detExec_add (st := { st with pc := pcSA + 33, regs := rB, mem := m2 }) hh hA33
          have d19 := detExec_jmp (by omega) hA34 { st with pc := pcSA + 34, regs := Function.update rB 0 (rB 0 + rB 5), mem := m2 } rfl hh
          exact ⟨5, Function.update (Function.update (Function.update rB 0 (rB 0 + rB 5)) 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1),
            by omega, by simp [hrB0, hrB5, bv_ofNat_add, hdelta], by simp [hrB7], (d17.trans d18).trans d19⟩
        · have hf51 : attF5 jf = 1 := by have := hAttF5 jf; omega
          have hbLt : attF6 jf < numOuter := hAttF6 jf hf51
          let bf : Fin numOuter := ⟨attF6 jf, hbLt⟩
          have hdelta : delta = (outerW bf + w - 1) / w := by simp [delta, hf5, hbLt, bf]
          have d17 : DetExec prog 1 { st with pc := pcSA + 32, regs := rB, mem := m2 } { st with pc := pcSA + 37, regs := rB, mem := m2 } :=
            detExec_branchLt_true hh hA32 (by simp [hrB3, hrB4, hf51, bv_toNat_ofNat_lt h1lt])
          have d18 := detExec_loadVar (by decide) (by decide) hA37 { st with pc := pcSA + 37, regs := rB, mem := m2 } rfl hh hrB7 (by omega)
          set s19 := { st with pc := pcSA + 40, regs := Function.update (Function.update rB 6 (BitVec.ofNat w (SBase + 3))) 2 (m2 (SBase + 3)), mem := m2 }
          have hs19r2 : s19.regs 2 = BitVec.ofNat w outerWPtr := by simp [s19, hm2Pres (SBase + 3) (by omega) (by omega) (by omega) (by omega), hmOWP]
          have d19 := detExec_add (st := s19) hh hA40
          set s20 := { s19 with pc := pcSA + 41, regs := Function.update s19.regs 2 (s19.regs 2 + s19.regs 1) }
          have hs20r2 : s20.regs 2 = BitVec.ofNat w (outerWPtr + attF6 jf) := by
            have h1' : s19.regs 1 = BitVec.ofNat w (attF6 jf) := by simp [s19, hrB1]
            dsimp only [s20]; rw [Function.update_self, hs19r2, h1', bv_ofNat_add]
          have d20 := detExec_loadMem (st := s20) hh hA41
          set s21 := { s20 with pc := pcSA + 42, regs := Function.update s20.regs 1 (s20.mem (s20.regs 2).toNat) }
          have hs21r1 : s21.regs 1 = BitVec.ofNat w (outerW bf) := by
            dsimp only [s21]; rw [Function.update_self, hs20r2, bv_toNat_ofNat_lt (by omega : outerWPtr + attF6 jf < 2 ^ w)]
            change m2 (outerWPtr + attF6 jf) = BitVec.ofNat w (outerW bf)
            rw [hm2Pres (outerWPtr + attF6 jf) (by omega) (by omega) (by omega) (by omega), hmOW bf]
          have d21 := detExec_loadTape (by decide) (by decide) hA42 s21 rfl hh (by simpa [s21, s20, s19] using hrB7) (by omega)
            (by change m2 SBase = _; rw [hm2Pres SBase (by omega) (by omega) (by omega) (by omega)]; exact hmB) (by omega)
          set s22 := { s21 with pc := pcSA + 46, regs := Function.update (Function.update s21.regs 6 (BitVec.ofNat w (memBound + 7))) 2 (m2 (memBound + 7)) }
          have hs22r2 : s22.regs 2 = BitVec.ofNat w w := by simp [s22, hm2Pres (memBound + 7) (by omega) (by omega) (by omega) (by omega), hmW]
          have d22 := detExec_loadImm (st := s22) hh hA46
          set s23 := { s22 with pc := pcSA + 47, regs := Function.update s22.regs 4 (BitVec.ofNat w 1) }
          obtain ⟨kD, rD, hkD, hrD0, hrD7, dD⟩ :=
            hDivLoop delta (outerW bf) acc hdelta.symm (hOWlt bf) s23.regs m2
              (by simp [s23, s22, s21, s20, s19, hrB0]) (by simp [s23, s22, hs21r1])
              (by simp [s23, hs22r2]) (by simp [s23, s22, s21, s20, s19, hrB3])
              (by simp [s23]) (by simp [s23, s22, s21, s20, s19, hrB7])
          exact ⟨11 + kD, rD, by omega, hrD0, hrD7, (((((d17.trans d18).trans d19).trans d20).trans d21).trans d22).trans dD⟩
      obtain ⟨kB, rC, hkB, hrC0, hrC7, dC3⟩ := hC3
      -- Chunk 4 (6 steps): store `acc + delta` and `jmp pcSA`
      have dStore := detExec_storeVar (by decide) hA57 { st with pc := pcSA + 57, regs := rC, mem := m2 } rfl hh hrC7 (by omega)
      set m3 := Function.update m2 (SBase + 15) (BitVec.ofNat w (acc + delta))
      have dJmp := detExec_jmp (by omega) hA60 { st with pc := pcSA + 60, regs := Function.update rC 6 (BitVec.ofNat w (SBase + 15)), mem := m3 } rfl hh
      have hacc' : acc + delta = initSz + ∑ i : Fin nT, if i.1 < j' + 1 then
          if attF5 i = 0 then 1 else let b := attF6 i; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w
          else 0 := by
        rw [hacc, add_assoc]; congr 1
        have hsp : ∀ i : Fin nT,
            (if i.1 < j' + 1 then if attF5 i = 0 then 1 else let b := attF6 i; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w else 0) =
            (if i.1 < j' then if attF5 i = 0 then 1 else let b := attF6 i; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w else 0) +
            (if i = jf then delta else 0) := fun i => by
          by_cases h1 : i.1 < j'
          · have hne : i ≠ jf := fun heq => by subst heq; dsimp [jf] at h1; omega
            simp [h1, hne, show i.1 < j' + 1 by omega]
          · by_cases heq : i = jf
            · subst heq; simp [jf, delta]
            · have h2 : ¬ i.1 < j' + 1 := by intro hlt; exact heq (Fin.ext (by dsimp [jf]; omega))
              simp [h1, heq, h2]
        rw [Finset.sum_congr rfl fun i _ => hsp i, Finset.sum_add_distrib]; simp
      have htail : (∑ i : Fin nT, if j' ≤ i.1 then
          if attF5 i = 0 then 1 else let b := attF6 i; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w else 0) =
          delta + (∑ i : Fin nT, if j' + 1 ≤ i.1 then
          if attF5 i = 0 then 1 else let b := attF6 i; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w else 0) := by
        have hsp : ∀ i : Fin nT,
            (if j' ≤ i.1 then if attF5 i = 0 then 1 else let b := attF6 i; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w else 0) =
            (if i = jf then delta else 0) +
            (if j' + 1 ≤ i.1 then if attF5 i = 0 then 1 else let b := attF6 i; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w else 0) := fun i => by
          by_cases heq : i = jf
          · subst heq; simp [jf, delta]
          · by_cases h1 : j' ≤ i.1
            · have h2 : j' + 1 ≤ i.1 := by have hne : i.1 ≠ j' := fun h => heq (Fin.ext h); omega
              simp [h1, h2, heq]
            · simp [h1, show ¬ j' + 1 ≤ i.1 by omega, heq]
        rw [Finset.sum_congr rfl fun i _ => hsp i, Finset.sum_add_distrib]; simp
      obtain ⟨kRem, rF, mF, hkRem, hrF7, hmF15, hmFpres, dRem⟩ :=
        ih (j' + 1) (acc + delta) (by omega) hacc'
          (Function.update (Function.update (Function.update rC 6 (BitVec.ofNat w (SBase + 15))) 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)) m3
          (by simp [hrC7]) (by simp [m3])
          (by simp [m3, m2, m1, Function.update_of_ne (by omega : SBase + 16 ≠ SBase + 15), Function.update_of_ne (by omega : SBase + 16 ≠ SBase + 20)])
          (by simp [m3, m2, m1, Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 15), Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 20), Function.update_of_ne (by omega : SBase + 17 ≠ SBase + 16), hm17])
          (by simp [m3, m2, Function.update_of_ne (by omega : SBase + 20 ≠ SBase + 15)])
          (fun a h15 h16 h17 h20 => by simp [m3, Function.update_of_ne h15, hm2Pres a h15 h16 h17 h20])
      have dStep : DetExec prog (15 + 14 + kB + 3 + 3) { st with pc := pcSA, regs := r, mem := m }
          { st with pc := pcSA, regs := Function.update (Function.update (Function.update rC 6 (BitVec.ofNat w (SBase + 15))) 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), mem := m3 } := by
        dsimp only at dStore; rw [hrC0] at dStore
        exact (((dC1.trans dC2).trans dC3).trans dStore).trans dJmp
      exact ⟨15 + 14 + kB + 3 + 3 + kRem, rF, mF, by rw [htail]; omega, hrF7, hmF15, hmFpres, dStep.trans dRem⟩
  obtain ⟨kA, rF, mF, hkA, hrF7, hmF15, hmFpres, dA⟩ :=
    hLoop nT 0 initSz (by omega) (by simp) r0 m0 hr0_7 hm0_15 hm0_16 hm0_17 (by simpa using hm0_20) hm0_pres
  have hsum : (∑ i : Fin nT, if 0 ≤ i.1 then if attF5 i = 0 then 1 else let b := attF6 i; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w else 0) = szAtt :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [hsum] at hkA
  exact ⟨kA, rF, mF, hkA, hrF7, hmF15, hmFpres, dA⟩

/-- Combined `phase4SizeProg` (`pcSize .. pcSize + 167`, len `168`): computes `sz_c = cellPktLen` into `SBase + 15`. -/
private lemma phase4Size_spec {w : ℕ} (hw : 4 ≤ w) {prog : RAMProgram}
    {pcSize SBase memBound s_exp ν R outerWPtr numOuter cp nO nA nI nT : ℕ}
    (hsν : s_exp < ν) (hνw : ν < w)
    (outerW : Fin numOuter → ℕ)
    (origV : Fin nO → ℕ) (origX : Fin nO → ℕ)
    (hOrigV : ∀ q : Fin nO, origV q < 2 ^ w) (hOrigX : ∀ q : Fin nO, origX q < 2 ^ (ν - s_exp))
    (attF5 : Fin nT → ℕ) (attF6 : Fin nT → ℕ)
    (hAttF5 : ∀ j' : Fin nT, attF5 j' ≤ 1) (hAttF6 : ∀ j' : Fin nT, attF5 j' = 1 → attF6 j' < numOuter)
    (hAt : progAt prog pcSize (phase4SizeProg pcSize))
    (hDisj : memBound + 19 ≤ SBase) (hOWP : outerWPtr + numOuter ≤ memBound)
    (hCpEnd : cp + 4 + 2 * nO + nA + nI + 7 * nT ≤ memBound)
    (hSBase : SBase + 32 < 2 ^ w) (hOWlt : ∀ b : Fin numOuter, outerW b < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pcSize) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmOWP : st.mem (SBase + 3) = BitVec.ofNat w outerWPtr)
    (hmCp : st.mem (SBase + 14) = BitVec.ofNat w cp)
    (hmSExp : st.mem (memBound + 4) = BitVec.ofNat w s_exp)
    (hmS : st.mem (memBound + 5) = BitVec.ofNat w (2 ^ s_exp))
    (hmRcap : st.mem (memBound + 6) = BitVec.ofNat w (min R (2 ^ ν)))
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmNO : st.mem (cp + 0) = BitVec.ofNat w nO)
    (hmNA : st.mem (cp + 1) = BitVec.ofNat w nA)
    (hmNI : st.mem (cp + 2) = BitVec.ofNat w nI)
    (hmNT : st.mem (cp + 3) = BitVec.ofNat w nT)
    (hmOrig : ∀ q : Fin nO, st.mem (cp + 4 + 2 * q.1) = BitVec.ofNat w (origV q) ∧
      st.mem (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (origX q))
    (hmAtt : ∀ j' : Fin nT,
      st.mem (cp + 4 + 2 * nO + nA + nI + 7 * j'.1 + 5) = BitVec.ofNat w (attF5 j') ∧
      st.mem (cp + 4 + 2 * nO + nA + nI + 7 * j'.1 + 6) = BitVec.ofNat w (attF6 j'))
    (hmOW : ∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b)) :
    let sz_c : ℕ :=
      (∑ q : Fin nO, (1 + if origV q = 0 ∧ origX q * 2 ^ s_exp < R then 2 ^ s_exp else 0)) +
      nA + nI +
      (∑ j' : Fin nT, if attF5 j' = 0 then 1 else
        let b := attF6 j'
        let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
        (aw + w - 1) / w)
    ∃ steps regs' mem',
      steps ≤ 60 * sz_c + 60 * nT + 70 ∧
      regs' 7 = BitVec.ofNat w SBase ∧
      mem' (SBase + 15) = BitVec.ofNat w sz_c ∧
      (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → mem' a = st.mem a) ∧
      DetExec prog steps st { st with pc := pcSize + 168, regs := regs', mem := mem' } := by
  dsimp only
  obtain ⟨hAtInit, h⟩ := progAt_peel hAt phase4SizeInit_len
  obtain ⟨hAtOrig, h⟩ := progAt_peel h (phase4SizeOrig_len _)
  obtain ⟨hAtMid, hAtAtt⟩ := progAt_peel h phase4SizeMid_len
  obtain ⟨r1, m1, hr1_7, hm1_15, hm1_16, hm1_17, hm1_20, hm1_pres, dInit⟩ :=
    phase4SizeInit_spec hAtInit hDisj (by omega) hSBase st hpc hh hr7 hmCp hmNO hmNA hmNI
  obtain ⟨kO, r2, m2, hkO, hr2_7, hm2_15, hm2_20, hm2_pres, dOrig⟩ :=
    phase4SizeOrig_spec hw hsν hνw origV origX hOrigV hOrigX hAtOrig hDisj (by omega) hSBase st hh
      hmB hmSExp hmS hmRcap hmOrig r1 m1 hr1_7 hm1_15 hm1_16 hm1_17 hm1_20 hm1_pres
  obtain ⟨r3, m3, hr3_7, hm3_15, hm3_16, hm3_17, hm3_20, hm3_pres, dMid⟩ :=
    phase4SizeMid_spec hAtMid hDisj (by omega) hSBase st hh hmCp hmNA hmNI hmNT r2 m2 hr2_7 hm2_15 hm2_20 hm2_pres
  obtain ⟨kA, r4, m4, hkA, hr4_7, hm4_15, hm4_pres, dAtt⟩ :=
    phase4SizeAtt_spec hw outerW attF5 attF6 hAttF5 hAttF6 hAtAtt hDisj hOWP (by omega) hSBase hOWlt st hh
      hmB hmOWP hmW hmAtt hmOW r3 m3 hr3_7 hm3_15 hm3_16 hm3_17 hm3_20 hm3_pres
  have hnO_le : nO ≤ ∑ q : Fin nO, (1 + if origV q = 0 ∧ origX q * 2 ^ s_exp < R then 2 ^ s_exp else 0) := by
    calc nO = ∑ _q : Fin nO, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun q _ => by omega
  have hsumEq : nA + nI + (∑ q : Fin nO, (1 + if origV q = 0 ∧ origX q * 2 ^ s_exp < R then 2 ^ s_exp else 0)) +
      (∑ j' : Fin nT, if attF5 j' = 0 then 1 else let b := attF6 j'; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w) =
      (∑ q : Fin nO, (1 + if origV q = 0 ∧ origX q * 2 ^ s_exp < R then 2 ^ s_exp else 0)) + nA + nI +
      (∑ j' : Fin nT, if attF5 j' = 0 then 1 else let b := attF6 j'; let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0; (aw + w - 1) / w) := by omega
  dsimp only at hkA
  refine ⟨25 + kO + 25 + kA, r4, m4, by omega, hr4_7, by rw [hm4_15, hsumEq], hm4_pres,
    ((dInit.trans dOrig).trans dMid).trans dAtt⟩

/-- `phase4BinCheckProg` case `curPkts + sz_c ≤ N_pkt`: jumps straight to `pcBin + 72` in `15` steps. -/
private lemma phase4BinCheck_fit {w : ℕ} (hw : 1 ≤ w) {prog : RAMProgram}
    {pcBin pc5 SBase memBound curPkts sz_c N_pkt : ℕ}
    (hAt : progAt prog pcBin (phase4BinCheckProg pcBin pc5))
    (hDisj : memBound + 19 ≤ SBase) (hSBase : SBase + 32 < 2 ^ w)
    (hFit : curPkts + sz_c ≤ N_pkt) (hNpkt : N_pkt < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pcBin) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmCur : st.mem (SBase + 10) = BitVec.ofNat w curPkts)
    (hmSz : st.mem (SBase + 15) = BitVec.ofNat w sz_c)
    (hmNpkt : st.mem (memBound + 9) = BitVec.ofNat w N_pkt) :
    ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog 15 st { st with pc := pcBin + 72, regs := regs' } := by
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 10).length = 3)
  obtain ⟨h3, h⟩ := progAt_peel h (by rfl : (loadVar 1 15).length = 3)
  obtain ⟨h6, h⟩ := progAt_cons_peel h
  obtain ⟨h7, h⟩ := progAt_peel h (by rfl : (loadTape 2 9).length = 4)
  obtain ⟨h11, h⟩ := progAt_cons_peel h
  obtain ⟨h12, _⟩ := progAt_peel h (by rfl : (jmp (pcBin + 72)).length = 3)
  have d0 := detExec_loadVar (by decide) (by decide) h0 st hpc hh hr7 (by omega)
  set s1 := { st with pc := pcBin + 3, regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 10))) 0 (st.mem (SBase + 10)) }
  have d1 := detExec_loadVar (by decide) (by decide) h3 s1 rfl hh (by simpa [s1] using hr7) (by omega)
  set s2 := { s1 with pc := pcBin + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 15))) 1 (s1.mem (SBase + 15)) }
  have d2 := detExec_add (st := s2) hh h6
  set s3 := { s2 with pc := pcBin + 7, regs := Function.update s2.regs 0 (s2.regs 0 + s2.regs 1) }
  have hs3r0 : s3.regs 0 = BitVec.ofNat w (curPkts + sz_c) := by simp [s3, s2, s1, hmCur, hmSz, bv_ofNat_add]
  have d3 := detExec_loadTape (by decide) (by decide) h7 s3 rfl hh (by simpa [s3, s2, s1] using hr7) (by omega) hmB (by omega)
  set s4 := { s3 with pc := pcBin + 11, regs := Function.update (Function.update s3.regs 6 (BitVec.ofNat w (memBound + 9))) 2 (s3.mem (memBound + 9)) }
  have d4 := detExec_branchLt_false (st := s4) hh h11 (by
    have h0' : s4.regs 0 = BitVec.ofNat w (curPkts + sz_c) := by simp [s4, hs3r0]
    have h2' : s4.regs 2 = BitVec.ofNat w N_pkt := by simp [s4, s3, s2, s1, hmNpkt]
    rw [h0', h2', bv_toNat_ofNat_lt hNpkt, bv_toNat_ofNat_lt (by omega : curPkts + sz_c < 2 ^ w)]; omega)
  have d5 := detExec_jmp hw h12 { s4 with pc := pcBin + 12 } rfl hh
  exact ⟨Function.update (Function.update s4.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1),
    by simp [s4, s3, s2, s1, hr7], ((((d0.trans d1).trans d2).trans d3).trans d4).trans d5⟩

/-- `phase4BinCheckProg` case `N_pkt < curPkts + sz_c` and `slot + 1 < j`: advances slot & resets `curPkts := 0` in `46` steps. -/
private lemma phase4BinCheck_nextSlot {w : ℕ} (hw : 1 ≤ w) {prog : RAMProgram}
    {pcBin pc5 SBase memBound curPkts sz_c N_pkt slot j chunkBase ℓ : ℕ}
    (hAt : progAt prog pcBin (phase4BinCheckProg pcBin pc5))
    (hDisj : memBound + 19 ≤ SBase) (hSBase : SBase + 32 < 2 ^ w)
    (hOver : N_pkt < curPkts + sz_c) (hSumLt : curPkts + sz_c < 2 ^ w)
    (hSlot : slot + 1 < j) (hjLt : j < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pcBin) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmSlot : st.mem (SBase + 9) = BitVec.ofNat w slot)
    (hmCur : st.mem (SBase + 10) = BitVec.ofNat w curPkts)
    (hmCB : st.mem (SBase + 11) = BitVec.ofNat w chunkBase)
    (hmSz : st.mem (SBase + 15) = BitVec.ofNat w sz_c)
    (hmEll : st.mem (memBound + 8) = BitVec.ofNat w ℓ)
    (hmNpkt : st.mem (memBound + 9) = BitVec.ofNat w N_pkt)
    (hmJ : st.mem (memBound + 10) = BitVec.ofNat w j) :
    ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog 46 st
        { st with
          pc := pcBin + 72
          regs := regs'
          mem := fun a =>
            if a = SBase + 9 then BitVec.ofNat w (slot + 1)
            else if a = SBase + 10 then BitVec.ofNat w 0
            else if a = SBase + 11 then BitVec.ofNat w (chunkBase + ℓ)
            else if a = SBase + 12 then BitVec.ofNat w (chunkBase + ℓ)
            else st.mem a } := by
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 10).length = 3)
  obtain ⟨h3, h⟩ := progAt_peel h (by rfl : (loadVar 1 15).length = 3)
  obtain ⟨h6, h⟩ := progAt_cons_peel h
  obtain ⟨h7, h⟩ := progAt_peel h (by rfl : (loadTape 2 9).length = 4)
  obtain ⟨h11, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp (pcBin + 72)).length = 3)
  obtain ⟨h15, h⟩ := progAt_peel h (by rfl : (loadVar 0 9).length = 3)
  obtain ⟨h18, h⟩ := progAt_cons_peel h; obtain ⟨h19, h⟩ := progAt_cons_peel h
  obtain ⟨h20, h⟩ := progAt_peel h (by rfl : (loadTape 2 10).length = 4)
  obtain ⟨h24, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 19 0).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp pc5).length = 3)
  obtain ⟨h32, h⟩ := progAt_peel h (by rfl : (storeVar 9 0).length = 3)
  obtain ⟨h35, h⟩ := progAt_peel h (by rfl : (loadVar 1 11).length = 3)
  obtain ⟨h38, h⟩ := progAt_peel h (by rfl : (loadTape 2 8).length = 4)
  obtain ⟨h42, h⟩ := progAt_cons_peel h
  obtain ⟨h43, h⟩ := progAt_peel h (by rfl : (storeVar 11 1).length = 3)
  obtain ⟨h46, h⟩ := progAt_peel h (by rfl : (storeVar 12 1).length = 3)
  obtain ⟨h49, h⟩ := progAt_cons_peel h
  obtain ⟨h50, h⟩ := progAt_peel h (by rfl : (storeVar 10 0).length = 3)
  obtain ⟨h53, _⟩ := progAt_peel h (by rfl : (jmp (pcBin + 72)).length = 3)
  -- Chunk A (22 steps): `pcBin → pcBin + 32` with `r0 = slot + 1`
  have hA : ∃ rA, rA 0 = BitVec.ofNat w (slot + 1) ∧ rA 7 = BitVec.ofNat w SBase ∧
      DetExec prog 22 st { st with pc := pcBin + 32, regs := rA } := by
    have d0 := detExec_loadVar (by decide) (by decide) h0 st hpc hh hr7 (by omega)
    set s1 := { st with pc := pcBin + 3, regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 10))) 0 (st.mem (SBase + 10)) }
    have d1 := detExec_loadVar (by decide) (by decide) h3 s1 rfl hh (by simpa [s1] using hr7) (by omega)
    set s2 := { s1 with pc := pcBin + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 15))) 1 (s1.mem (SBase + 15)) }
    have d2 := detExec_add (st := s2) hh h6
    set s3 := { s2 with pc := pcBin + 7, regs := Function.update s2.regs 0 (s2.regs 0 + s2.regs 1) }
    have hs3r0 : s3.regs 0 = BitVec.ofNat w (curPkts + sz_c) := by simp [s3, s2, s1, hmCur, hmSz, bv_ofNat_add]
    have d3 := detExec_loadTape (by decide) (by decide) h7 s3 rfl hh (by simpa [s3, s2, s1] using hr7) (by omega) hmB (by omega)
    set s4 := { s3 with pc := pcBin + 11, regs := Function.update (Function.update s3.regs 6 (BitVec.ofNat w (memBound + 9))) 2 (s3.mem (memBound + 9)) }
    have d4 : DetExec prog 1 s4 { s4 with pc := pcBin + 15 } := detExec_branchLt_true hh h11 (by
      have h0' : s4.regs 0 = BitVec.ofNat w (curPkts + sz_c) := by simp [s4, hs3r0]
      have h2' : s4.regs 2 = BitVec.ofNat w N_pkt := by simp [s4, s3, s2, s1, hmNpkt]
      rw [h0', h2', bv_toNat_ofNat_lt hSumLt, bv_toNat_ofNat_lt (by omega : N_pkt < 2 ^ w)]; exact hOver)
    have d5 := detExec_loadVar (by decide) (by decide) h15 { s4 with pc := pcBin + 15 } rfl hh (by simpa [s4, s3, s2, s1] using hr7) (by omega)
    set s6 := { s4 with pc := pcBin + 18, regs := Function.update (Function.update s4.regs 6 (BitVec.ofNat w (SBase + 9))) 0 (s4.mem (SBase + 9)) }
    have d6 := detExec_loadImm (st := s6) hh h18
    set s7 := { s6 with pc := pcBin + 19, regs := Function.update s6.regs 1 (BitVec.ofNat w 1) }
    have d7 := detExec_add (st := s7) hh h19
    set s8 := { s7 with pc := pcBin + 20, regs := Function.update s7.regs 0 (s7.regs 0 + s7.regs 1) }
    have hs8r0 : s8.regs 0 = BitVec.ofNat w (slot + 1) := by simp [s8, s7, s6, s4, s3, s2, s1, hmSlot, bv_ofNat_add]
    have d8 := detExec_loadTape (by decide) (by decide) h20 s8 rfl hh (by simpa [s8, s7, s6, s4, s3, s2, s1] using hr7) (by omega) hmB (by omega)
    set s9 := { s8 with pc := pcBin + 24, regs := Function.update (Function.update s8.regs 6 (BitVec.ofNat w (memBound + 10))) 2 (s8.mem (memBound + 10)) }
    have d9 : DetExec prog 1 s9 { s9 with pc := pcBin + 32 } := detExec_branchLt_true hh h24 (by
      have h0' : s9.regs 0 = BitVec.ofNat w (slot + 1) := by simp [s9, hs8r0]
      have h2' : s9.regs 2 = BitVec.ofNat w j := by simp [s9, s8, s7, s6, s4, s3, s2, s1, hmJ]
      rw [h0', h2', bv_toNat_ofNat_lt hjLt, bv_toNat_ofNat_lt (by omega : slot + 1 < 2 ^ w)]; exact hSlot)
    exact ⟨s9.regs, by simp [s9, hs8r0], by simp [s9, s8, s7, s6, s4, s3, s2, s1, hr7],
      ((((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7).trans d8).trans d9⟩
  obtain ⟨rA, hrA0, hrA7, dA⟩ := hA
  -- Chunk B (24 steps): update `slot, chunkBase, bitPos, curPkts` and `jmp (pcBin + 72)`
  have d10 := detExec_storeVar (by decide) h32 { st with pc := pcBin + 32, regs := rA } rfl hh hrA7 (by omega)
  set m1 := Function.update st.mem (SBase + 9) (rA 0)
  set s11 := { st with pc := pcBin + 35, regs := Function.update rA 6 (BitVec.ofNat w (SBase + 9)), mem := m1 }
  have d11 := detExec_loadVar (by decide) (by decide) h35 s11 rfl hh (by simpa [s11] using hrA7) (by omega)
  set s12 := { s11 with pc := pcBin + 38, regs := Function.update (Function.update s11.regs 6 (BitVec.ofNat w (SBase + 11))) 1 (m1 (SBase + 11)) }
  have hs12r1 : s12.regs 1 = BitVec.ofNat w chunkBase := by simp [s12, m1, Function.update_of_ne (by omega : SBase + 11 ≠ SBase + 9), hmCB]
  have d12 := detExec_loadTape (by decide) (by decide) h38 s12 rfl hh (by simpa [s12, s11] using hrA7) (by omega)
    (by simpa [s12, s11, m1, Function.update_of_ne (by omega : SBase ≠ SBase + 9)] using hmB) (by omega)
  set s13 := { s12 with pc := pcBin + 42, regs := Function.update (Function.update s12.regs 6 (BitVec.ofNat w (memBound + 8))) 2 (m1 (memBound + 8)) }
  have d13 := detExec_add (st := s13) hh h42
  set s14 := { s13 with pc := pcBin + 43, regs := Function.update s13.regs 1 (s13.regs 1 + s13.regs 2) }
  have hs14r1 : s14.regs 1 = BitVec.ofNat w (chunkBase + ℓ) := by
    have h1' : s13.regs 1 = BitVec.ofNat w chunkBase := by simp [s13, hs12r1]
    have h2' : s13.regs 2 = BitVec.ofNat w ℓ := by simp [s13, m1, Function.update_of_ne (by omega : memBound + 8 ≠ SBase + 9), hmEll]
    dsimp only [s14]; rw [Function.update_self, h1', h2', bv_ofNat_add]
  have d14 := detExec_storeVar (by decide) h43 s14 rfl hh (by simpa [s14, s13, s12, s11] using hrA7) (by omega)
  set s15 := { s14 with pc := pcBin + 46, regs := Function.update s14.regs 6 (BitVec.ofNat w (SBase + 11)), mem := Function.update m1 (SBase + 11) (s14.regs 1) }
  have d15 := detExec_storeVar (by decide) h46 s15 rfl hh (by simpa [s15, s14, s13, s12, s11] using hrA7) (by omega)
  set s16 := { s15 with pc := pcBin + 49, regs := Function.update s15.regs 6 (BitVec.ofNat w (SBase + 12)), mem := Function.update s15.mem (SBase + 12) (s15.regs 1) }
  have d16 := detExec_loadImm (st := s16) hh h49
  set s17 := { s16 with pc := pcBin + 50, regs := Function.update s16.regs 0 (BitVec.ofNat w 0) }
  have d17 := detExec_storeVar (by decide) h50 s17 rfl hh (by simpa [s17, s16, s15, s14, s13, s12, s11] using hrA7) (by omega)
  set s18 := { s17 with pc := pcBin + 53, regs := Function.update s17.regs 6 (BitVec.ofNat w (SBase + 10)), mem := Function.update s17.mem (SBase + 10) (s17.regs 0) }
  have d18 := detExec_jmp hw h53 s18 rfl hh
  have hmEq : s18.mem = fun a =>
      if a = SBase + 9 then BitVec.ofNat w (slot + 1)
      else if a = SBase + 10 then BitVec.ofNat w 0
      else if a = SBase + 11 then BitVec.ofNat w (chunkBase + ℓ)
      else if a = SBase + 12 then BitVec.ofNat w (chunkBase + ℓ)
      else st.mem a := by
    funext a
    by_cases h9 : a = SBase + 9
    · subst h9; simp [s18, s17, s16, s15, m1, hrA0]
    · by_cases h10 : a = SBase + 10
      · subst h10; simp [s18, s17, h9]
      · by_cases h11 : a = SBase + 11
        · subst h11; simp [s18, s17, s16, s15, hs14r1]
        · by_cases h12 : a = SBase + 12
          · subst h12; simp [s18, s17, s16, s15, hs14r1]
          · simp [s18, s17, s16, s15, m1, h9, h10, h11, h12]
  refine ⟨Function.update (Function.update s18.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1),
    by simp [s18, s17, s16, s15, s14, s13, s12, s11, hrA7], ?_⟩
  have dB := (((((((d10.trans d11).trans d12).trans d13).trans d14).trans d15).trans d16).trans d17).trans d18
  rw [← hmEq]; exact dA.trans dB

/-- `phase4BinCheckProg` case `N_pkt < curPkts + sz_c` and `slot + 1 = j`: sets `isFinal := 0` and jumps to `pc5` in `29` steps. -/
private lemma phase4BinCheck_flush {w : ℕ} (hw : 1 ≤ w) {prog : RAMProgram}
    {pcBin pc5 SBase memBound curPkts sz_c N_pkt slot j : ℕ}
    (hAt : progAt prog pcBin (phase4BinCheckProg pcBin pc5))
    (hDisj : memBound + 19 ≤ SBase) (hSBase : SBase + 32 < 2 ^ w)
    (hOver : N_pkt < curPkts + sz_c) (hSumLt : curPkts + sz_c < 2 ^ w)
    (hFull : slot + 1 = j) (hjLt : j < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pcBin) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmSlot : st.mem (SBase + 9) = BitVec.ofNat w slot)
    (hmCur : st.mem (SBase + 10) = BitVec.ofNat w curPkts)
    (hmSz : st.mem (SBase + 15) = BitVec.ofNat w sz_c)
    (hmNpkt : st.mem (memBound + 9) = BitVec.ofNat w N_pkt)
    (hmJ : st.mem (memBound + 10) = BitVec.ofNat w j) :
    ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog 29 st { st with pc := pc5, regs := regs', mem := Function.update st.mem (SBase + 19) (BitVec.ofNat w 0) } := by
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 10).length = 3)
  obtain ⟨h3, h⟩ := progAt_peel h (by rfl : (loadVar 1 15).length = 3)
  obtain ⟨h6, h⟩ := progAt_cons_peel h
  obtain ⟨h7, h⟩ := progAt_peel h (by rfl : (loadTape 2 9).length = 4)
  obtain ⟨h11, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp (pcBin + 72)).length = 3)
  obtain ⟨h15, h⟩ := progAt_peel h (by rfl : (loadVar 0 9).length = 3)
  obtain ⟨h18, h⟩ := progAt_cons_peel h; obtain ⟨h19, h⟩ := progAt_cons_peel h
  obtain ⟨h20, h⟩ := progAt_peel h (by rfl : (loadTape 2 10).length = 4)
  obtain ⟨h24, h⟩ := progAt_cons_peel h; obtain ⟨h25, h⟩ := progAt_cons_peel h
  obtain ⟨h26, h⟩ := progAt_peel h (by rfl : (storeVar 19 0).length = 3)
  obtain ⟨h29, _⟩ := progAt_peel h (by rfl : (jmp pc5).length = 3)
  have d0 := detExec_loadVar (by decide) (by decide) h0 st hpc hh hr7 (by omega)
  set s1 := { st with pc := pcBin + 3, regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 10))) 0 (st.mem (SBase + 10)) }
  have d1 := detExec_loadVar (by decide) (by decide) h3 s1 rfl hh (by simpa [s1] using hr7) (by omega)
  set s2 := { s1 with pc := pcBin + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 15))) 1 (s1.mem (SBase + 15)) }
  have d2 := detExec_add (st := s2) hh h6
  set s3 := { s2 with pc := pcBin + 7, regs := Function.update s2.regs 0 (s2.regs 0 + s2.regs 1) }
  have hs3r0 : s3.regs 0 = BitVec.ofNat w (curPkts + sz_c) := by simp [s3, s2, s1, hmCur, hmSz, bv_ofNat_add]
  have d3 := detExec_loadTape (by decide) (by decide) h7 s3 rfl hh (by simpa [s3, s2, s1] using hr7) (by omega) hmB (by omega)
  set s4 := { s3 with pc := pcBin + 11, regs := Function.update (Function.update s3.regs 6 (BitVec.ofNat w (memBound + 9))) 2 (s3.mem (memBound + 9)) }
  have d4 : DetExec prog 1 s4 { s4 with pc := pcBin + 15 } := detExec_branchLt_true hh h11 (by
    have h0' : s4.regs 0 = BitVec.ofNat w (curPkts + sz_c) := by simp [s4, hs3r0]
    have h2' : s4.regs 2 = BitVec.ofNat w N_pkt := by simp [s4, s3, s2, s1, hmNpkt]
    rw [h0', h2', bv_toNat_ofNat_lt hSumLt, bv_toNat_ofNat_lt (by omega : N_pkt < 2 ^ w)]; exact hOver)
  have d5 := detExec_loadVar (by decide) (by decide) h15 { s4 with pc := pcBin + 15 } rfl hh (by simpa [s4, s3, s2, s1] using hr7) (by omega)
  set s6 := { s4 with pc := pcBin + 18, regs := Function.update (Function.update s4.regs 6 (BitVec.ofNat w (SBase + 9))) 0 (s4.mem (SBase + 9)) }
  have d6 := detExec_loadImm (st := s6) hh h18
  set s7 := { s6 with pc := pcBin + 19, regs := Function.update s6.regs 1 (BitVec.ofNat w 1) }
  have d7 := detExec_add (st := s7) hh h19
  set s8 := { s7 with pc := pcBin + 20, regs := Function.update s7.regs 0 (s7.regs 0 + s7.regs 1) }
  have hs8r0 : s8.regs 0 = BitVec.ofNat w (slot + 1) := by simp [s8, s7, s6, s4, s3, s2, s1, hmSlot, bv_ofNat_add]
  have d8 := detExec_loadTape (by decide) (by decide) h20 s8 rfl hh (by simpa [s8, s7, s6, s4, s3, s2, s1] using hr7) (by omega) hmB (by omega)
  set s9 := { s8 with pc := pcBin + 24, regs := Function.update (Function.update s8.regs 6 (BitVec.ofNat w (memBound + 10))) 2 (s8.mem (memBound + 10)) }
  have d9 := detExec_branchLt_false (st := s9) hh h24 (by
    have h0' : s9.regs 0 = BitVec.ofNat w j := by simp [s9, hs8r0, hFull]
    have h2' : s9.regs 2 = BitVec.ofNat w j := by simp [s9, s8, s7, s6, s4, s3, s2, s1, hmJ]
    rw [h0', h2']; exact Nat.lt_irrefl _)
  have d10 := detExec_loadImm (st := { s9 with pc := pcBin + 25 }) hh h25
  set s11 := { s9 with pc := pcBin + 26, regs := Function.update s9.regs 0 (BitVec.ofNat w 0) }
  have d11 := detExec_storeVar (by decide) h26 s11 rfl hh (by simpa [s11, s9, s8, s7, s6, s4, s3, s2, s1] using hr7) (by omega)
  set s12 := { s11 with pc := pcBin + 29, regs := Function.update s11.regs 6 (BitVec.ofNat w (SBase + 19)), mem := Function.update st.mem (SBase + 19) (BitVec.ofNat w 0) }
  have d12 := detExec_jmp hw h29 s12 rfl hh
  refine ⟨Function.update (Function.update s12.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1),
    by simp [s12, s11, s9, s8, s7, s6, s4, s3, s2, s1, hr7], ?_⟩
  exact (((((((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7).trans d8).trans d9).trans d10).trans d11).trans d12

/-- `phase4BinCheckProg` post-flush return (`pcBin + 56 .. pcBin + 71`, `16` steps). -/
private lemma phase4BinCheck_afterFlush {w : ℕ} {prog : RAMProgram}
    {pcBin pc5 SBase batchBufBase : ℕ}
    (hAt : progAt prog pcBin (phase4BinCheckProg pcBin pc5))
    (hSBase : SBase + 32 < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pcBin + 56) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmBB : st.mem (SBase + 6) = BitVec.ofNat w batchBufBase) :
    ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog 16 st
        { st with
          pc := pcBin + 72
          regs := regs'
          mem := fun a =>
            if a = SBase + 9 then BitVec.ofNat w 0
            else if a = SBase + 10 then BitVec.ofNat w 0
            else if a = SBase + 11 then BitVec.ofNat w batchBufBase
            else if a = SBase + 12 then BitVec.ofNat w batchBufBase
            else st.mem a } := by
  obtain ⟨_, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 10).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadVar 1 15).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadTape 2 9).length = 4)
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp (pcBin + 72)).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadVar 0 9).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadTape 2 10).length = 4)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 19 0).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp pc5).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 9 0).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadVar 1 11).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadTape 2 8).length = 4)
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 11 1).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 12 1).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 10 0).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp (pcBin + 72)).length = 3)
  obtain ⟨h56, h⟩ := progAt_cons_peel h
  obtain ⟨h57, h⟩ := progAt_peel h (by rfl : (storeVar 9 0).length = 3)
  obtain ⟨h60, h⟩ := progAt_peel h (by rfl : (storeVar 10 0).length = 3)
  obtain ⟨h63, h⟩ := progAt_peel h (by rfl : (loadVar 1 6).length = 3)
  obtain ⟨h66, h69⟩ := progAt_peel h (by rfl : (storeVar 11 1).length = 3)
  have d0 := detExec_loadImm (st := st) hh (by rw [hpc]; exact h56)
  rw [hpc] at d0
  set s1 := { st with pc := pcBin + 57, regs := Function.update st.regs 0 (BitVec.ofNat w 0) }
  have d1 := detExec_storeVar (by decide) h57 s1 rfl hh (by simpa [s1] using hr7) (by omega)
  set s2 := { s1 with pc := pcBin + 60, regs := Function.update s1.regs 6 (BitVec.ofNat w (SBase + 9)), mem := Function.update s1.mem (SBase + 9) (s1.regs 0) }
  have d2 := detExec_storeVar (by decide) h60 s2 rfl hh (by simpa [s2, s1] using hr7) (by omega)
  set s3 := { s2 with pc := pcBin + 63, regs := Function.update s2.regs 6 (BitVec.ofNat w (SBase + 10)), mem := Function.update s2.mem (SBase + 10) (s2.regs 0) }
  have d3 := detExec_loadVar (by decide) (by decide) h63 s3 rfl hh (by simpa [s3, s2, s1] using hr7) (by omega)
  set s4 := { s3 with pc := pcBin + 66, regs := Function.update (Function.update s3.regs 6 (BitVec.ofNat w (SBase + 6))) 1 (s3.mem (SBase + 6)) }
  have hs4r1 : s4.regs 1 = BitVec.ofNat w batchBufBase := by
    simp [s4, s3, s2, s1, Function.update_of_ne (by omega : SBase + 6 ≠ SBase + 10), Function.update_of_ne (by omega : SBase + 6 ≠ SBase + 9), hmBB]
  have d4 := detExec_storeVar (by decide) h66 s4 rfl hh (by simpa [s4, s3, s2, s1] using hr7) (by omega)
  set s5 := { s4 with pc := pcBin + 69, regs := Function.update s4.regs 6 (BitVec.ofNat w (SBase + 11)), mem := Function.update s4.mem (SBase + 11) (s4.regs 1) }
  have d5 := detExec_storeVar (by decide) h69 s5 rfl hh (by simpa [s5, s4, s3, s2, s1] using hr7) (by omega)
  set s6 := { s5 with pc := pcBin + 72, regs := Function.update s5.regs 6 (BitVec.ofNat w (SBase + 12)), mem := Function.update s5.mem (SBase + 12) (s5.regs 1) }
  have hmEq : s6.mem = fun a =>
      if a = SBase + 9 then BitVec.ofNat w 0
      else if a = SBase + 10 then BitVec.ofNat w 0
      else if a = SBase + 11 then BitVec.ofNat w batchBufBase
      else if a = SBase + 12 then BitVec.ofNat w batchBufBase
      else st.mem a := by
    funext a
    by_cases h9 : a = SBase + 9
    · subst h9; simp [s6, s5, s4, s3, s2, s1]
    · by_cases h10 : a = SBase + 10
      · subst h10; simp [s6, s5, s4, s3, s2, s1]
      · by_cases h11 : a = SBase + 11
        · subst h11; simp [s6, s5, hs4r1]
        · by_cases h12 : a = SBase + 12
          · subst h12; simp [s6, s5, hs4r1]
          · simp [s6, s5, s4, s3, s2, s1, h9, h10, h11, h12]
  refine ⟨s6.regs, by simp [s6, s5, s4, s3, s2, s1, hr7], ?_⟩
  rw [← hmEq]; exact ((((d0.trans d1).trans d2).trans d3).trans d4).trans d5

end SimpleOmega94.SpeedupRAMP4a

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
    ∃ (phase4HeadProg : ℕ → ℕ → ℕ → RAMProgram)
      (phase4SizeProg : ℕ → RAMProgram)
      (phase4BinCheckProg : ℕ → ℕ → RAMProgram),
      -- Lengths
      (∀ pc4 pc5 pc6, (phase4HeadProg pc4 pc5 pc6).length = 32) ∧
      (∀ pcSize, (phase4SizeProg pcSize).length = 168) ∧
      (∀ pcBin pc5, (phase4BinCheckProg pcBin pc5).length = 72) ∧
      -- (1a) `phase4HeadProg`: `c < numCells`
      (∀ {w : ℕ} {prog : RAMProgram} {pc4 pc5 pc6 SBase c numCells cellRecPtr cp : ℕ},
        progAt prog pc4 (phase4HeadProg pc4 pc5 pc6) →
        SBase + 32 < 2 ^ w → c < numCells → numCells < 2 ^ w → cellRecPtr + numCells < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pc4 → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem (SBase + 13) = BitVec.ofNat w c →
          st.mem (SBase + 1) = BitVec.ofNat w numCells →
          st.mem (SBase + 4) = BitVec.ofNat w cellRecPtr →
          st.mem (cellRecPtr + c) = BitVec.ofNat w cp →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 15 st
              { st with pc := pc4 + 32, regs := regs', mem := Function.update st.mem (SBase + 14) (BitVec.ofNat w cp) }) ∧
      -- (1b) `phase4HeadProg`: `c = numCells`, empty trailing batch
      (∀ {w : ℕ} (_hw : 1 ≤ w) {prog : RAMProgram} {pc4 pc5 pc6 SBase numCells : ℕ},
        progAt prog pc4 (phase4HeadProg pc4 pc5 pc6) →
        SBase + 32 < 2 ^ w → numCells < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pc4 → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem (SBase + 13) = BitVec.ofNat w numCells →
          st.mem (SBase + 1) = BitVec.ofNat w numCells →
          st.mem (SBase + 9) = BitVec.ofNat w 0 →
          st.mem (SBase + 10) = BitVec.ofNat w 0 →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 19 st { st with pc := pc6, regs := regs' }) ∧
      -- (1c) `phase4HeadProg`: `c = numCells`, non-empty trailing batch
      (∀ {w : ℕ} (_hw : 1 ≤ w) {prog : RAMProgram} {pc4 pc5 pc6 SBase numCells slot curPkts : ℕ},
        progAt prog pc4 (phase4HeadProg pc4 pc5 pc6) →
        SBase + 32 < 2 ^ w → numCells < 2 ^ w →
        0 < slot + curPkts → slot + curPkts < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pc4 → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem (SBase + 13) = BitVec.ofNat w numCells →
          st.mem (SBase + 1) = BitVec.ofNat w numCells →
          st.mem (SBase + 9) = BitVec.ofNat w slot →
          st.mem (SBase + 10) = BitVec.ofNat w curPkts →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 21 st
              { st with pc := pc5, regs := regs', mem := Function.update st.mem (SBase + 19) (BitVec.ofNat w 1) }) ∧
      -- (2) `phase4SizeProg`: computes `sz_c` into `SBase + 15`
      (∀ {w : ℕ} (_hw : 4 ≤ w) {prog : RAMProgram}
        {pcSize SBase memBound s_exp ν R outerWPtr numOuter cp nO nA nI nT : ℕ},
        s_exp < ν → ν < w →
        ∀ (outerW : Fin numOuter → ℕ)
          (origV origX : Fin nO → ℕ),
          (∀ q : Fin nO, origV q < 2 ^ w) → (∀ q : Fin nO, origX q < 2 ^ (ν - s_exp)) →
          ∀ (attF5 attF6 : Fin nT → ℕ),
            (∀ j' : Fin nT, attF5 j' ≤ 1) → (∀ j' : Fin nT, attF5 j' = 1 → attF6 j' < numOuter) →
            progAt prog pcSize (phase4SizeProg pcSize) →
            memBound + 19 ≤ SBase → outerWPtr + numOuter ≤ memBound →
            cp + 4 + 2 * nO + nA + nI + 7 * nT ≤ memBound →
            SBase + 32 < 2 ^ w → (∀ b : Fin numOuter, outerW b < 2 ^ w) →
            ∀ (st : RAMState w), st.pc = pcSize → st.halted = false →
              st.regs 7 = BitVec.ofNat w SBase →
              st.mem SBase = BitVec.ofNat w memBound →
              st.mem (SBase + 3) = BitVec.ofNat w outerWPtr →
              st.mem (SBase + 14) = BitVec.ofNat w cp →
              st.mem (memBound + 4) = BitVec.ofNat w s_exp →
              st.mem (memBound + 5) = BitVec.ofNat w (2 ^ s_exp) →
              st.mem (memBound + 6) = BitVec.ofNat w (min R (2 ^ ν)) →
              st.mem (memBound + 7) = BitVec.ofNat w w →
              st.mem (cp + 0) = BitVec.ofNat w nO →
              st.mem (cp + 1) = BitVec.ofNat w nA →
              st.mem (cp + 2) = BitVec.ofNat w nI →
              st.mem (cp + 3) = BitVec.ofNat w nT →
              (∀ q : Fin nO, st.mem (cp + 4 + 2 * q.1) = BitVec.ofNat w (origV q) ∧
                st.mem (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (origX q)) →
              (∀ j' : Fin nT,
                st.mem (cp + 4 + 2 * nO + nA + nI + 7 * j'.1 + 5) = BitVec.ofNat w (attF5 j') ∧
                st.mem (cp + 4 + 2 * nO + nA + nI + 7 * j'.1 + 6) = BitVec.ofNat w (attF6 j')) →
              (∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b)) →
              let sz_c : ℕ :=
                (∑ q : Fin nO, (1 + if origV q = 0 ∧ origX q * 2 ^ s_exp < R then 2 ^ s_exp else 0)) +
                nA + nI +
                (∑ j' : Fin nT, if attF5 j' = 0 then 1 else
                  let b := attF6 j'
                  let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
                  (aw + w - 1) / w)
              ∃ steps regs' mem',
                steps ≤ 60 * sz_c + 60 * nT + 70 ∧
                regs' 7 = BitVec.ofNat w SBase ∧
                mem' (SBase + 15) = BitVec.ofNat w sz_c ∧
                (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → mem' a = st.mem a) ∧
                detExec prog steps st { st with pc := pcSize + 168, regs := regs', mem := mem' }) ∧
      -- (3a) `phase4BinCheckProg`: fits in current slot
      (∀ {w : ℕ} (_hw : 1 ≤ w) {prog : RAMProgram} {pcBin pc5 SBase memBound curPkts sz_c N_pkt : ℕ},
        progAt prog pcBin (phase4BinCheckProg pcBin pc5) →
        memBound + 19 ≤ SBase → SBase + 32 < 2 ^ w →
        curPkts + sz_c ≤ N_pkt → N_pkt < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pcBin → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem SBase = BitVec.ofNat w memBound →
          st.mem (SBase + 10) = BitVec.ofNat w curPkts →
          st.mem (SBase + 15) = BitVec.ofNat w sz_c →
          st.mem (memBound + 9) = BitVec.ofNat w N_pkt →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 15 st { st with pc := pcBin + 72, regs := regs' }) ∧
      -- (3b) `phase4BinCheckProg`: advance to next slot
      (∀ {w : ℕ} (_hw : 1 ≤ w) {prog : RAMProgram}
        {pcBin pc5 SBase memBound curPkts sz_c N_pkt slot j chunkBase ℓ : ℕ},
        progAt prog pcBin (phase4BinCheckProg pcBin pc5) →
        memBound + 19 ≤ SBase → SBase + 32 < 2 ^ w →
        N_pkt < curPkts + sz_c → curPkts + sz_c < 2 ^ w →
        slot + 1 < j → j < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pcBin → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem SBase = BitVec.ofNat w memBound →
          st.mem (SBase + 9) = BitVec.ofNat w slot →
          st.mem (SBase + 10) = BitVec.ofNat w curPkts →
          st.mem (SBase + 11) = BitVec.ofNat w chunkBase →
          st.mem (SBase + 15) = BitVec.ofNat w sz_c →
          st.mem (memBound + 8) = BitVec.ofNat w ℓ →
          st.mem (memBound + 9) = BitVec.ofNat w N_pkt →
          st.mem (memBound + 10) = BitVec.ofNat w j →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 46 st
              { st with
                pc := pcBin + 72
                regs := regs'
                mem := fun a =>
                  if a = SBase + 9 then BitVec.ofNat w (slot + 1)
                  else if a = SBase + 10 then BitVec.ofNat w 0
                  else if a = SBase + 11 then BitVec.ofNat w (chunkBase + ℓ)
                  else if a = SBase + 12 then BitVec.ofNat w (chunkBase + ℓ)
                  else st.mem a }) ∧
      -- (3c) `phase4BinCheckProg`: full batch mid-flush to `pc5`
      (∀ {w : ℕ} (_hw : 1 ≤ w) {prog : RAMProgram}
        {pcBin pc5 SBase memBound curPkts sz_c N_pkt slot j : ℕ},
        progAt prog pcBin (phase4BinCheckProg pcBin pc5) →
        memBound + 19 ≤ SBase → SBase + 32 < 2 ^ w →
        N_pkt < curPkts + sz_c → curPkts + sz_c < 2 ^ w →
        slot + 1 = j → j < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pcBin → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem SBase = BitVec.ofNat w memBound →
          st.mem (SBase + 9) = BitVec.ofNat w slot →
          st.mem (SBase + 10) = BitVec.ofNat w curPkts →
          st.mem (SBase + 15) = BitVec.ofNat w sz_c →
          st.mem (memBound + 9) = BitVec.ofNat w N_pkt →
          st.mem (memBound + 10) = BitVec.ofNat w j →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 29 st
              { st with pc := pc5, regs := regs', mem := Function.update st.mem (SBase + 19) (BitVec.ofNat w 0) }) ∧
      -- (3d) `phase4BinCheckProg`: post-flush return at `pcBin + 56`
      (∀ {w : ℕ} {prog : RAMProgram} {pcBin pc5 SBase batchBufBase : ℕ},
        progAt prog pcBin (phase4BinCheckProg pcBin pc5) →
        SBase + 32 < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pcBin + 56 → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem (SBase + 6) = BitVec.ofNat w batchBufBase →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 16 st
              { st with
                pc := pcBin + 72
                regs := regs'
                mem := fun a =>
                  if a = SBase + 9 then BitVec.ofNat w 0
                  else if a = SBase + 10 then BitVec.ofNat w 0
                  else if a = SBase + 11 then BitVec.ofNat w batchBufBase
                  else if a = SBase + 12 then BitVec.ofNat w batchBufBase
                  else st.mem a }) := by
  exact ⟨SimpleOmega94.SpeedupRAMP4a.phase4HeadProg,
    SimpleOmega94.SpeedupRAMP4a.phase4SizeProg,
    SimpleOmega94.SpeedupRAMP4a.phase4BinCheckProg,
    SimpleOmega94.SpeedupRAMP4a.phase4HeadProg_len,
    SimpleOmega94.SpeedupRAMP4a.phase4SizeProg_len,
    SimpleOmega94.SpeedupRAMP4a.phase4BinCheckProg_len,
    fun {_ _ _ _ _ _ _ _ _ _} => SimpleOmega94.SpeedupRAMP4a.phase4Head_lt,
    fun {_} hw {_ _ _ _ _ _} => SimpleOmega94.SpeedupRAMP4a.phase4Head_done_empty hw,
    fun {_} hw {_ _ _ _ _ _ _ _} => SimpleOmega94.SpeedupRAMP4a.phase4Head_done_flush hw,
    fun {_} hw {_ _ _ _ _ _ _ _ _ _ _ _ _ _} => SimpleOmega94.SpeedupRAMP4a.phase4Size_spec hw,
    fun {_} hw {_ _ _ _ _ _ _ _} => SimpleOmega94.SpeedupRAMP4a.phase4BinCheck_fit hw,
    fun {_} hw {_ _ _ _ _ _ _ _ _ _ _ _} => SimpleOmega94.SpeedupRAMP4a.phase4BinCheck_nextSlot hw,
    fun {_} hw {_ _ _ _ _ _ _ _ _ _} => SimpleOmega94.SpeedupRAMP4a.phase4BinCheck_flush hw,
    fun {_ _ _ _ _ _} => SimpleOmega94.SpeedupRAMP4a.phase4BinCheck_afterFlush⟩
