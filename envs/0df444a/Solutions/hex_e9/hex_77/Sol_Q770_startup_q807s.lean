-- Prove2me | solution 1 for Q770.startup_q807s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T18:46:02.020826+00:00
-- url     : https://prove2.me/submissions/5e333d1a-73d5-4d8b-b8b0-961e78da1e1a

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_f2.hex_32.Def_Q807S000
import Theorems.hex_ee.hex_27.Thm_Q770_Inv_write64_q807s

section
-- module Solutions.Q807S.Q770.Common
/-!
# Shared lemmas for M3 and M5 (q770): determinism, runs, instruction fetch
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instruction fetch from `ImageLoaded` -/

/-- Fetch from a memory holding the code: `a = 0x1001000 + o`. -/
theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) := by
  have e : a.toNat = 0x1001000 + o := by rw [ha, BitVec.toNat_ofNat]; omega
  have key : ∀ j, j < 4 → m.perm (a + BitVec.ofNat 64 j) = some ⟨true, false, true⟩ ∧
      m.read8 (a + BitVec.ofNat 64 j) = scriptElfAt (o + j) := by
    intro j hj
    have := hc (o + j) (by omega)
    have e' : a + BitVec.ofNat 64 j = 0x1001000#64 + BitVec.ofNat 64 (o + j) := by
      rw [ha, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e']; exact this
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [e0, Nat.add_zero] at k0
  have a1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have a2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have a3 : a + BitVec.ofNat 64 2 + 1#64 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc]; rfl
  have hexec : m.canExec a 4 = true := by
    unfold Mem.canExec
    simp only [Mem.allPerm, a2, a3]
    rw [a1, k0.1, k1.1, k2.1, k3.1]
    rfl
  have hread : m.read32 a = word o := by
    unfold Mem.read32 word
    simp only []
    rw [e0]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k0.2, k1.2, k2.2, k3.2]
  unfold CpuProgram.fetchMem
  rw [e, if_neg (by omega), hexec, hread]
  rfl

end Q770
end

section
-- module Solutions.Q807S.Q770.StartBase
/-!
# Framework for `StartOk` (q770)

`StartOk` is relational, but the two start states differ only in the contents of standard input,
which startup never touches. Here:

* `Runs k s t`: a run from `s` to `t` that is the same for every operating-system state
  `o` (so for every standard input), with a fixed trace free of `.varTime`;
* `Runs.step`, `Runs.setTid`: single instruction steps (the latter the only system call of startup);
* `startOk_of_single`: `StartOk` follows from `SingleStart`, a statement about ONE run.
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q770

theorem noVar_append {a b : List Effect} (ha : NoVar a) (hb : NoVar b) : NoVar (a ++ b) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact ha e h
  · exact hb e h

theorem Runs.refl (k : St → St) (s : St) : Runs k s s :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ _ _ h => h⟩

theorem Runs.trans {k : St → St} {s t u : St} (h1 : Runs k s t) (h2 : Runs k t u) : Runs k s u := by
  obtain ⟨a, na, ha⟩ := h1
  obtain ⟨b, nb, hb⟩ := h2
  refine ⟨a ++ b, noVar_append na nb, fun o v tr' h => ?_⟩
  rw [List.append_assoc]
  exact ha o v _ (hb o v tr' h)

/-- One non-system-call instruction. `hexec`, `heff` are proved by evaluating the instruction on
`setOs o s` with `o` a variable. -/
theorem Runs.step {k : St → St} {s t u : St} {i : Instr} {eff : List Effect}
    (hrun : s.status = .Running) (hpc : s.pc ≠ mainAddr)
    (hfetch : (kernelProgram k).fetchMem s.mem s.pc = some i)
    (hsvc : i ≠ .system false 0#16)
    (hexec : ∀ o, execInstPure i (setOs o s) = setOs o t)
    (heff : ∀ o, instEffects (setOs o s) (setOs o t) i = eff)
    (hvar : NoVar eff)
    (rest : Runs k t u) : Runs k s u := by
  refine Runs.trans ?_ rest
  refine ⟨.pc s.pc :: eff, ?_, fun o v tr' h => ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl | h
    · intro hc; cases hc
    · exact hvar e h
  · have hstep : Step (kernelProgram k) (setOs o s) (setOs o t) := by
      rw [← hexec o]
      exact .exec (s := setOs o s) hrun hfetch hsvc
    have hcont : ¬ Stop (setOs o s) := by
      rintro (⟨_, h⟩ | ⟨c, h⟩ | ⟨c, h⟩)
      · exact hpc h
      · exact absurd (hrun.symm.trans h) (by intro hc; cases hc)
      · exact absurd (hrun.symm.trans h) (by intro hc; cases hc)
    have he : stepEffects (kernelProgram k) (setOs o s) (setOs o t) = .pc s.pc :: eff := by
      unfold stepEffects
      have : (kernelProgram k).fetchMem (setOs o s).mem (setOs o s).pc = some i := hfetch
      rw [this]
      show Effect.pc s.pc :: instEffects (setOs o s) (setOs o t) i = _
      rw [heff o]
    have := RunTo.step hcont hstep h
    rwa [he] at this

/-- Under `KernelOk`, `set_tid_address` is the only possible outcome of system call 96. -/
theorem kernel_setTid {k : St → St} (hk : KernelOk k) (s : St) (h8 : s.readReg64 Reg.x8 = 96#64) :
    k s = execSetTidAddress s := by
  have h := hk.1 s
  unfold Syscall.standard Syscall.dispatch at h
  rw [h8] at h
  have e : (Syscall.standardTable.find? (·.1 == (96#64 : BitVec 64))) =
      some (SYS_SET_TID_ADDRESS, SvcRel.ofFn execSetTidAddress) := by
    rfl
  rw [e] at h
  exact h

end Q770
end

section
-- module Solutions.Q807S.Q770.SysStep
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

theorem read8_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Mem.write8 Mem.read8
  by_cases h : b = a <;> simp [h]

theorem perm_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm b = m.perm b := by
  unfold Mem.write8 Mem.perm
  by_cases h : b = a
  · subst h
    simp only [if_true]
    cases hc : m.cells b with
    | none => rfl
    | some x =>
      obtain ⟨y, z⟩ := x
      cases y <;> rfl
  · simp [h]

theorem vmMeta_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) (h : m.metaReadable a = true) :
    (m.write8 a v).vmMeta b = m.vmMeta b := by
  unfold Mem.write8 Mem.vmMeta
  by_cases hb : b = a
  · subst hb
    simp only [if_true]
    unfold Mem.metaReadable at h
    cases hc : m.cells b with
    | none => rfl
    | some x =>
      obtain ⟨y, z⟩ := x
      cases y with
      | none => rfl
      | some pv =>
        obtain ⟨p, ⟨lf, an⟩⟩ := pv
        rw [hc] at h
        have : lf = false := by
          cases lf
          · rfl
          · exact absurd h (by simp [VmMeta.readable])
        subst this
        rfl
  · simp [hb]

theorem metaReadable_eq (m m' : Memory) (a : BitVec 64) (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h
  unfold Mem.metaReadable
  revert h
  rcases m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
  rcases m.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;> intro h <;>
  first
    | rfl
    | (cases h; rfl)
    | exact absurd h (by simp)

theorem Inv.refl (F : BitVec 64 → Prop) (m : Memory) : Inv F m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Inv.write8 {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 8) (ha : F a) :
    Inv F m₀ (m.write8 a v) := by
  have hr : m.metaReadable a = true := by
    rw [metaReadable_eq m₀ m a (h.2.1 a)]; exact (hF a ha).2
  refine ⟨fun b => ?_, fun b => ?_, fun b hb => ?_⟩
  · rw [perm_write8]; exact h.1 b
  · rw [vmMeta_write8 _ _ _ _ hr]; exact h.2.1 b
  · rw [read8_write8, if_neg (fun e => hb (by rw [e]; exact ha))]; exact h.2.2 b hb

theorem add_one_ofNat (a : BitVec 64) (j : Nat) :
    a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]

theorem allPerm_of (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → p (m.perm (a + BitVec.ofNat 64 i)) = true) : m.allPerm p a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allPerm
    have h0 := h 0 (by omega)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by omega))]
    rfl

theorem allMeta_of (m : Memory) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → m.metaReadable (a + BitVec.ofNat 64 i) = true) :
    m.allMetaReadable a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allMetaReadable
    have h0 := h 0 (by omega)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by omega))]
    rfl

theorem Inv.canWrite {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m) (a : BitVec 64)
    (n : Nat) (ha : ∀ i, i < n → IsRw m₀ (a + BitVec.ofNat 64 i)) : m.canWrite a n = true := by
  refine allPerm_of _ _ _ _ (fun i hi => ?_)
  rw [h.1, (ha i hi).1]; rfl

theorem Inv.canRead {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m) (a : BitVec 64)
    (n : Nat) (ha : ∀ i, i < n → IsReadable m₀ (a + BitVec.ofNat 64 i)) : m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_of _ _ _ _ (fun i hi => ?_), allMeta_of _ _ _ (fun i hi => ?_)]
  · rfl
  · rw [metaReadable_eq m₀ m _ (h.2.1 _)]; exact (ha i hi).2
  · obtain ⟨⟨p, hp, hr⟩, _⟩ := ha i hi
    rw [h.1, hp]; exact hr

theorem IsRw.readable {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

theorem Inv.code {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (hc : Code m₀) : Code m := by
  intro i hi
  have c := hc i hi
  refine ⟨by rw [h.1]; exact c.1, ?_⟩
  rw [h.2.2 _ (fun f => ?_)]
  · exact c.2
  · have := (hF _ f).1
    rw [c.1] at this
    exact absurd this (by decide)

/-! ## 64-bit loads after stores -/

theorem add_ofNat_inj (a : BitVec 64) (i j : Nat) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j ↔ i = j := by
  rw [BitVec.add_right_inj]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  · intro h; rw [h]

theorem concat_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with
    h | h | h | h | h | h | h | h
  all_goals
    repeat' (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  have key : ∀ i, i < 8 → (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    unfold Mem.write64
    simp (disch := omega) only [read8_write8, add_ofNat_inj,
      show ∀ n : Nat, (a + (n : BitVec 64)) = a + BitVec.ofNat 64 n from fun _ => rfl]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      h | h | h | h | h | h | h | h <;> subst h <;> simp
  unfold Mem.read64
  simp only []
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    show (4#64) = BitVec.ofNat 64 4 from rfl, show (5#64) = BitVec.ofNat 64 5 from rfl,
    show (6#64) = BitVec.ofNat 64 6 from rfl, show (7#64) = BitVec.ofNat 64 7 from rfl,
    key 0 (by omega), key 1 (by omega), key 2 (by omega), key 3 (by omega), key 4 (by omega),
    key 5 (by omega), key 6 (by omega), key 7 (by omega)]
  exact concat_extract v

theorem read8_write64_other (m : Memory) (b w x : BitVec 64)
    (h : ∀ j, j < 8 → x ≠ b + BitVec.ofNat 64 j) : (m.write64 b w).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (h 7 (by omega)), if_neg (h 6 (by omega)), if_neg (h 5 (by omega)),
    if_neg (h 4 (by omega)), if_neg (h 3 (by omega)), if_neg (h 2 (by omega)),
    if_neg (h 1 (by omega)), if_neg (h 0 (by omega))]

theorem read64_congr (m m' : Memory) (a : BitVec 64)
    (h : ∀ i, i < 8 → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    m'.read64 a = m.read64 a := by
  unfold Mem.read64
  simp only []
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    show (4#64) = BitVec.ofNat 64 4 from rfl, show (5#64) = BitVec.ofNat 64 5 from rfl,
    show (6#64) = BitVec.ofNat 64 6 from rfl, show (7#64) = BitVec.ofNat 64 7 from rfl,
    h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-! ## States -/

variable (k : State → State) (e : State)

variable {k e}

/-! ## Instruction forms -/

section Forms

variable {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64} {ps : PState} {m : Memory}

theorem spal (h : sp.toNat % 16 = 0) : (mk e r sp pc ps m).spAligned = true := by
  have : sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    show sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  unfold CpuState.spAligned
  simpa [mk] using this

theorem rd_gpr (n : BitVec 5) (h : (n == 31#5) = false) :
    (mk e r sp pc ps m).readReg64 (.gpr n) = r n := by
  show (if n == 31#5 then 0#64 else r n) = r n
  rw [h]; rfl

theorem wr_gpr (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg64 (.gpr d) v = mk e (upd r d v) sp pc ps m := by
  unfold CpuState.writeReg64 mk
  simp only [h]
  rfl

variable {s' : State} {tr : List Effect}

theorem add_eval (x y : BitVec 64) : evalAddSub .W64 .ADD x y none = (x + y, none) := by
  unfold evalAddSub AddWithCarry64
  refine Prod.ext ?_ rfl
  show BitVec.truncate 64 (0#65 + (y.zeroExtend 65 + x.zeroExtend 65)) = x + y
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

/-! Loads and stores -/

end Forms

end Q770
end

section
-- module Solutions.Q807S.Q770.Start1
/-!
# Startup (q770): symbolic-execution framework

`sx`: one instruction of a `Runs`; `ex_*`: the effect of each instruction form on `mk`.
`A n` is the address `n`.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instructions that commute with the operating-system state and are not variable-time -/

theorem ok_noVar (i : Instr) (hi : okI i = true) (s t : St) : NoVar (instEffects s t i) := by
  have base : NoVar (instEffectsBase s t i) := by
    cases i <;> try (cases hi)
    all_goals simp only [instEffectsBase]
    all_goals (repeat' split)
    all_goals first
      | exact fun e he => absurd he List.not_mem_nil
      | (intro e he h; subst h
         simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or,
           reduceCtorEq, or_self] at he)
  unfold instEffects
  simp only []
  split
  · exact base
  split
  · exact base
  refine noVar_append base (fun e he => ?_)
  rw [List.mem_singleton.1 he]
  intro h; cases h

/-! ## Addresses -/

theorem A_toNat (n : Nat) (h : n < 2 ^ 64) : (A n).toNat = n := by
  unfold A; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem A_add (a k : Nat) (h : k < 2 ^ 63) : A a + BitVec.ofNat 64 k = A (a + k) := by
  unfold A; rw [BitVec.ofNat_add]

theorem A_add_A (a k : Nat) : A a + A k = A (a + k) := by
  unfold A; rw [BitVec.ofNat_add]

theorem A_inj (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : A a = A b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [A_toNat _ ha, A_toNat _ hb] at this
  · intro h; rw [h]

/-! ## The program counter -/

/-! ## One step -/

theorem sx {k : St → St} {e e' u : St} {r r' : BitVec 5 → BitVec 64} {sp sp' pc' : BitVec 64}
    {ps ps' : PState} {m m' : Memory} (o : Nat) (i : Instr) (hrun : e.status = .Running)
    (hc : Code m) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ o ≠ 0x704)
    (hdec : decode (word o) = some i) (hok : okI i = true)
    (hex : ∀ os, execInstPure i (mk (setOs os e) r sp (P o) ps m)
      = mk (setOs os e') r' sp' pc' ps' m')
    (rest : Runs k (mk e' r' sp' pc' ps' m') u) :
    Runs k (mk e r sp (P o) ps m) u := by
  have hf : (kernelProgram k).fetchMem m (P o) = some i := by
    rw [fetch _ hc (P o) o rfl ho.1 ho.2.1, hdec]
  refine Runs.step (t := mk e' r' sp' pc' ps' m') (i := i)
    (eff := instEffects (mk e r sp (P o) ps m) (mk e' r' sp' pc' ps' m') i) hrun
    ?_ hf ?_ (fun os => hex os) ?_ (ok_noVar i hok _ _) rest
  · intro h
    have h' : P o = mainAddr := h
    have := congrArg BitVec.toNat h'
    have e1 : mainAddr.toNat = 0x1001704 := rfl
    have e2 : (P o).toNat = 0x1001000 + o := by
      unfold P; rw [BitVec.toNat_ofNat]; omega
    omega
  · intro h; subst h; cases hok
  · intro os
    cases i <;> first | rfl | (cases hok)

/-! ## Instruction forms -/

section Forms

variable {e : St} {r : BitVec 5 → BitVec 64} {sp pc npc : BitVec 64} {ps : PState} {m : Memory}

theorem adv (h : pc + 4#64 = npc) : (mk e r sp pc ps m).advancePC = mk e r sp npc ps m := by
  subst h; rfl

theorem rd (n : BitVec 5) (h : (n == 31#5) = false) :
    (mk e r sp pc ps m).readReg64 (.gpr n) = r n := rd_gpr n h

theorem wr (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg64 (.gpr d) v = mk e (upd r d v) sp pc ps m := wr_gpr d h v

theorem wr64 (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg .W64 (.gpr d) v = mk e (upd r d v) sp pc ps m := wr_gpr d h v

theorem rd64 (n : BitVec 5) (h : (n == 31#5) = false) :
    (mk e r sp pc ps m).readReg .W64 (.gpr n) = r n := rd_gpr n h

theorem rd32 (n : BitVec 5) (h : (n == 31#5) = false) :
    (mk e r sp pc ps m).readReg .W32 (.gpr n) = w32 (r n) := by
  show w32 ((mk e r sp pc ps m).readReg64 (.gpr n)) = _
  rw [rd n h]

theorem wr32 (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg .W32 (.gpr d) v = mk e (upd r d (w32 v)) sp pc ps m := by
  unfold CpuState.writeReg
  exact wr d h _

theorem w32_A (n : Nat) (h : n < 2 ^ 32) : w32 (A n) = A n := by
  unfold w32 A
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ex_movz (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (v : Nat) (hd : (d == 31#5) = false)
    (hv : (imm.zeroExtend 64) <<< hw = A v) (hn : pc + 4#64 = npc) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm hw) (mk e r sp pc ps m)
      = mk e (upd r d (A v)) sp npc ps m := by
  simp only [execInstPure, execMoveWide, hv, wr64 d hd, adv hn]

theorem ex_movz32 (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (v : Nat) (hd : (d == 31#5) = false)
    (hv : w32 ((imm.zeroExtend 64) <<< hw) = A v) (hn : pc + 4#64 = npc) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm hw) (mk e r sp pc ps m)
      = mk e (upd r d (A v)) sp npc ps m := by
  simp only [execInstPure, execMoveWide, wr32 d hd, hv, adv hn]

theorem ex_movk32 (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (v : Nat) (hd : (d == 31#5) = false)
    (hv : w32 ((w32 (r d) &&& ~~~(0xffff#64 <<< hw)) ||| (imm.zeroExtend 64) <<< hw) = A v)
    (hn : pc + 4#64 = npc) :
    execInstPure (.moveWide .W32 .MOVK (.gpr d) imm hw) (mk e r sp pc ps m)
      = mk e (upd r d (A v)) sp npc ps m := by
  simp only [execInstPure, execMoveWide, rd32 d hd, wr32 d hd, hv, adv hn]

theorem ex_movn (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hd : (d == 31#5) = false) (hv : ~~~((imm.zeroExtend 64) <<< hw) = v) (hn : pc + 4#64 = npc) :
    execInstPure (.moveWide .W64 .MOVN (.gpr d) imm hw) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  simp only [execInstPure, execMoveWide, hv, wr64 d hd, adv hn]

theorem sub_eval (x y : BitVec 64) : evalAddSub .W64 .SUB x y none = (x - y, none) := by
  unfold evalAddSub AddWithCarry64
  refine Prod.ext ?_ rfl
  show BitVec.truncate 64 (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)) = x - y
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
  omega

/-- `add xd, xn, #imm` (xn may be `sp`). -/
theorem ex_addi (d : BitVec 5) (n : Reg) (imm : BitVec 12) (x y v : BitVec 64)
    (hd : (d == 31#5) = false) (hx : (mk e r sp pc ps m).readReg64 n = x)
    (hy : imm.zeroExtend 64 = y) (hv : x + y = v) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) n imm false) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  have hx' : (mk e r sp pc ps m).readReg .W64 n = x := hx
  simp only [execInstPure, execAddSubImm, hx', Bool.false_eq_true, if_false, hy, add_eval,
    wr64 d hd, adv hn]

theorem ex_subi (d n : BitVec 5) (imm : BitVec 12) (y v : BitVec 64)
    (hd : (d == 31#5) = false) (hx : (n == 31#5) = false) (hy : imm.zeroExtend 64 = y)
    (hv : r n - y = v) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  simp only [execInstPure, execAddSubImm, rd64 n hx, Bool.false_eq_true, if_false, hy, sub_eval,
    wr64 d hd, adv hn]

theorem subs_eval (x y : BitVec 64) :
    evalAddSub .W64 .SUBS x y none = (x - y, some (cmpF x y)) := by
  have h : (evalAddSub .W64 .SUB x y none).1 = x - y := by rw [sub_eval]
  exact Prod.ext h rfl

theorem ex_cmpi (n : BitVec 5) (imm : BitVec 12) (sh : Bool) (x y : BitVec 64)
    (hx : (n == 31#5) = false)
    (hy : (if sh then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64) = y) (hv : r n = x)
    (hn : pc + 4#64 = npc) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm sh) (mk e r sp pc ps m)
      = mk e r sp npc (cmpF x y) m := by
  subst hv
  simp only [execInstPure, execAddSubImm, rd64 n hx, hy, subs_eval]
  exact adv (e := e) (r := r) (sp := sp) (ps := cmpF (r n) y) (m := m) hn

theorem ex_subsi (d n : BitVec 5) (imm : BitVec 12) (y : BitVec 64)
    (hd : (d == 31#5) = false) (hx : (n == 31#5) = false) (hy : imm.zeroExtend 64 = y)
    (hn : pc + 4#64 = npc) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mk e r sp pc ps m)
      = mk e (upd r d (r n - y)) sp npc (cmpF (r n) y) m := by
  simp only [execInstPure, execAddSubImm, rd64 n hx, Bool.false_eq_true, if_false, hy, subs_eval,
    wr64 d hd]
  exact adv (e := e) (r := upd r d (r n - y)) (sp := sp) (ps := cmpF (r n) y) (m := m) hn

theorem ex_cmpi32 (n : BitVec 5) (imm : BitVec 12) (x y : BitVec 64) (hx : (n == 31#5) = false)
    (hy : imm.zeroExtend 64 = y) (hv : w32 (r n) = x) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mk e r sp pc ps m)
      = mk e r sp npc (cmpF32 x y) m := by
  subst hv
  have h : (evalAddSub .W32 .SUBS (w32 (r n)) y none).2 = some (cmpF32 (w32 (r n)) y) := rfl
  simp only [execInstPure, execAddSubImm, rd32 n hx, Bool.false_eq_true, if_false, hy, h]
  exact adv (e := e) (r := r) (sp := sp) (ps := cmpF32 (w32 (r n)) y) (m := m) hn

theorem ex_adr (page : Bool) (d : BitVec 5) (off : BitVec 64) (v : Nat)
    (hd : (d == 31#5) = false)
    (hv : (if page then pc &&& 0xfffffffffffff000#64 else pc) + off = A v) (hn : pc + 4#64 = npc) :
    execInstPure (.adr page (.gpr d) off) (mk e r sp pc ps m) = mk e (upd r d (A v)) sp npc ps m := by
  simp only [execInstPure]
  show ((mk e r sp pc ps m).writeReg64 (.gpr d)
    ((if page then pc &&& 0xfffffffffffff000#64 else pc) + off)).advancePC = _
  rw [hv, wr d hd, adv hn]

theorem ex_b (off : BitVec 64) (hn : pc + off = npc) :
    execInstPure (.b off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  subst hn; rfl

theorem ex_bl (off lr : BitVec 64) (hl : pc + 4#64 = lr) (hn : pc + off = npc) :
    execInstPure (.bl off) (mk e r sp pc ps m) = mk e (upd r 30#5 lr) sp npc ps m := by
  subst hn hl; rfl

theorem ex_nop (hn : pc + 4#64 = npc) :
    execInstPure .nop (mk e r sp pc ps m) = mk e r sp npc ps m := by
  subst hn; rfl

theorem ex_ret (n : BitVec 5) (hx : (n == 31#5) = false) (hv : r n = npc) :
    execInstPure (.ret (.gpr n)) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  simp only [execInstPure, rd n hx, hv]; rfl

theorem ex_br (n : BitVec 5) (hx : (n == 31#5) = false) (hv : r n = npc) :
    execInstPure (.br (.gpr n)) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  simp only [execInstPure, rd n hx, hv]; rfl

theorem ex_blr (n : BitVec 5) (lr : BitVec 64) (hx : (n == 31#5) = false) (hv : r n = npc)
    (hl : pc + 4#64 = lr) :
    execInstPure (.blr (.gpr n)) (mk e r sp pc ps m) = mk e (upd r 30#5 lr) sp npc ps m := by
  simp only [execInstPure, rd n hx, hv]; subst hl; rfl

theorem ex_bcond_t (c : CondCode) (off : BitVec 64) (h : ConditionHolds c ps = true)
    (hn : pc + off = npc) :
    execInstPure (.bCond c off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  have h' : ConditionHolds c (mk e r sp pc ps m).pstate = true := h
  simp only [execInstPure, h', if_true]
  subst hn; rfl

theorem ex_bcond_f (c : CondCode) (off : BitVec 64) (h : ConditionHolds c ps = false)
    (hn : pc + 4#64 = npc) :
    execInstPure (.bCond c off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  have h' : ConditionHolds c (mk e r sp pc ps m).pstate = false := h
  simp only [execInstPure, h', Bool.false_eq_true, if_false]
  exact adv hn

/-- `cbz`/`cbnz`, 64-bit, taken. -/
theorem ex_cbz_t (nz : Bool) (n : BitVec 5) (off : BitVec 64) (hx : (n == 31#5) = false)
    (h : (r n == 0#64) = !nz) (hn : pc + off = npc) :
    execInstPure (.cbz .W64 nz (.gpr n) off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  simp only [execInstPure, rd64 n hx, h]
  cases nz <;> (subst hn; rfl)

theorem ex_cbz_f (nz : Bool) (n : BitVec 5) (off : BitVec 64) (hx : (n == 31#5) = false)
    (h : (r n == 0#64) = nz) (hn : pc + 4#64 = npc) :
    execInstPure (.cbz .W64 nz (.gpr n) off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  simp only [execInstPure, rd64 n hx, h]
  cases nz <;> (subst hn; rfl)

theorem ex_cbz32_t (n : BitVec 5) (off : BitVec 64) (hx : (n == 31#5) = false)
    (h : (w32 (r n) == 0#64) = true) (hn : pc + off = npc) :
    execInstPure (.cbz .W32 false (.gpr n) off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  simp only [execInstPure, rd32 n hx, h]
  subst hn; rfl

theorem ex_cbz32_f (n : BitVec 5) (off : BitVec 64) (hx : (n == 31#5) = false)
    (h : (w32 (r n) == 0#64) = false) (hn : pc + 4#64 = npc) :
    execInstPure (.cbz .W32 false (.gpr n) off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  simp only [execInstPure, rd32 n hx, h]
  subst hn; rfl

theorem ex_tbz_f (w : RegWidth) (nz : Bool) (n : BitVec 5) (b : Nat) (off : BitVec 64)
    (hx : (n == 31#5) = false) (h : (r n).getLsbD b = !nz) (hn : pc + 4#64 = npc) :
    execInstPure (.tbz w nz (.gpr n) b off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  simp only [execInstPure, rd n hx, h]
  cases nz <;> (subst hn; rfl)

/-! Logical and arithmetic, register -/

theorem ex_mov (d n : BitVec 5) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hv : r n = v) (hn : pc + 4#64 = npc) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  have e0 : (mk e r sp pc ps m).readReg .W64 .xzr = 0#64 := rfl
  have e1 : shiftVal .W64 (r n) .LSL 0 = r n := by
    show r n <<< 0 = r n
    exact BitVec.shiftLeft_zero _
  have e2 : evalLogical .W64 .ORR 0#64 (r n) (mk e r sp pc ps m).pstate = (r n, none) := by
    show (0#64 ||| r n, none) = (r n, none)
    rw [BitVec.zero_or]
  simp only [execInstPure, execLogicalShift, e0, rd64 n hx, e1, e2, wr64 d hd, adv hn]

theorem w32_w32 (x : BitVec 64) : w32 (w32 x) = w32 x := by
  unfold w32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 32 <;> simp [BitVec.getLsbD_setWidth, h, hi]

theorem ex_mov32 (d n : BitVec 5) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hv : w32 (r n) = v) (hn : pc + 4#64 = npc) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  have e0 : (mk e r sp pc ps m).readReg .W32 .xzr = 0#64 := rfl
  have e1 : shiftVal .W32 (w32 (r n)) .LSL 0 = w32 (r n) := by
    show (((w32 (r n)).setWidth 32) <<< (0 % 32)).setWidth 64 = w32 (r n)
    rw [Nat.zero_mod, BitVec.shiftLeft_zero]
    exact w32_w32 _
  have e2 : evalLogical .W32 .ORR 0#64 (w32 (r n)) (mk e r sp pc ps m).pstate
      = (w32 (r n), none) := by
    refine Prod.ext ?_ rfl
    show w32 (0#64 ||| w32 (r n)) = w32 (r n)
    rw [BitVec.zero_or, w32_w32]
  simp only [execInstPure, execLogicalShift, e0, rd32 n hx, e1, e2, wr32 d hd, w32_w32, adv hn]

theorem ex_and (d n j : BitVec 5) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false)
    (hj : (j == 31#5) = false) (hv : r n &&& r j = v) (hn : pc + 4#64 = npc) :
    execInstPure (.logicalShift .W64 .AND (.gpr d) (.gpr n) (.gpr j) .LSL 0) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  have e1 : shiftVal .W64 (r j) .LSL 0 = r j := by
    show r j <<< 0 = r j
    exact BitVec.shiftLeft_zero _
  have e2 : evalLogical .W64 .AND (r n) (r j) (mk e r sp pc ps m).pstate = (r n &&& r j, none) := rfl
  simp only [execInstPure, execLogicalShift, rd64 n hx, rd64 j hj, e1, e2, wr64 d hd, adv hn]

theorem ex_andi (d n : BitVec 5) (mask v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hv : r n &&& mask = v) (hn : pc + 4#64 = npc) :
    execInstPure (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  have e2 : evalLogical .W64 .AND (r n) mask (mk e r sp pc ps m).pstate = (r n &&& mask, none) := rfl
  simp only [execInstPure, execLogicalImm, rd64 n hx, e2, wr64 d hd, adv hn]

/-- `and sp, xn, #mask` -/
theorem ex_andsp (n : BitVec 5) (mask v : BitVec 64) (hx : (n == 31#5) = false)
    (hv : r n &&& mask = v) (hn : pc + 4#64 = npc) :
    execInstPure (.logicalImm .W64 .AND .sp (.gpr n) mask) (mk e r sp pc ps m)
      = mk e r v npc ps m := by
  have e2 : evalLogical .W64 .AND (r n) mask (mk e r sp pc ps m).pstate = (v, none) := by
    show (r n &&& mask, none) = (v, none)
    rw [hv]
  have e3 : (mk e r sp pc ps m).writeReg .W64 .sp v = mk e r v pc ps m := rfl
  simp only [execInstPure, execLogicalImm, rd64 n hx, e2, e3, adv hn]

theorem ex_andi32 (d n : BitVec 5) (mask : BitVec 64) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hv : w32 ((evalLogical .W32 .AND (w32 (r n)) mask ps).1) = v)
    (hn : pc + 4#64 = npc) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  have e2 : evalLogical .W32 .AND (w32 (r n)) mask (mk e r sp pc ps m).pstate
      = ((evalLogical .W32 .AND (w32 (r n)) mask ps).1, none) := rfl
  simp only [execInstPure, execLogicalImm, rd32 n hx, e2, wr32 d hd, hv, adv hn]

theorem shift64_lsl (x : BitVec 64) (a : Nat) (h : a < 64) : shiftVal .W64 x .LSL a = x <<< a := by
  show x <<< (a % 64) = x <<< a
  rw [Nat.mod_eq_of_lt h]

theorem ex_add (d n j : BitVec 5) (a : Nat) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hj : (j == 31#5) = false) (ha : a < 64) (hv : r n + r j <<< a = v)
    (hn : pc + 4#64 = npc) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr j) .LSL a) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  simp only [execInstPure, execAddSubShift, rd64 n hx, rd64 j hj, shift64_lsl _ _ ha, add_eval,
    wr64 d hd, adv hn]

theorem ex_sub (d n j : BitVec 5) (a : Nat) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hj : (j == 31#5) = false) (ha : a < 64) (hv : r n - r j <<< a = v)
    (hn : pc + 4#64 = npc) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr j) .LSL a) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  simp only [execInstPure, execAddSubShift, rd64 n hx, rd64 j hj, shift64_lsl _ _ ha, sub_eval,
    wr64 d hd, adv hn]

theorem ex_neg (d j : BitVec 5) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hj : (j == 31#5) = false) (hv : 0#64 - r j = v) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) .xzr (.gpr j) .LSL 0) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  have e0 : (mk e r sp pc ps m).readReg .W64 .xzr = 0#64 := rfl
  simp only [execInstPure, execAddSubShift, e0, rd64 j hj, shift64_lsl _ _ (by decide : 0 < 64),
    BitVec.shiftLeft_zero, sub_eval, wr64 d hd, adv hn]

theorem ex_cmp (n j : BitVec 5) (x y : BitVec 64) (hx : (n == 31#5) = false)
    (hj : (j == 31#5) = false) (hv : r n = x) (hv' : r j = y) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr j) .LSL 0) (mk e r sp pc ps m)
      = mk e r sp npc (cmpF x y) m := by
  subst hv hv'
  simp only [execInstPure, execAddSubShift, rd64 n hx, rd64 j hj,
    shift64_lsl _ _ (by decide : 0 < 64), BitVec.shiftLeft_zero, subs_eval]
  exact adv (e := e) (r := r) (sp := sp) (ps := cmpF (r n) (r j)) (m := m) hn

theorem ex_cmp32 (n j : BitVec 5) (x y : BitVec 64) (hx : (n == 31#5) = false)
    (hj : (j == 31#5) = false) (hv : w32 (r n) = x) (hv' : w32 (r j) = y) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubShift .W32 .SUBS .xzr (.gpr n) (.gpr j) .LSL 0) (mk e r sp pc ps m)
      = mk e r sp npc (cmpF32 x y) m := by
  subst hv hv'
  have h0 : shiftVal .W32 (w32 (r j)) .LSL 0 = w32 (r j) := by
    show ((shift32 ((w32 (r j)).setWidth 32) .LSL 0).setWidth 64) = w32 (r j)
    show (((w32 (r j)).setWidth 32 <<< (0 % 32)).setWidth 64) = w32 (r j)
    rw [Nat.zero_mod, BitVec.shiftLeft_zero]
    exact w32_w32 _
  have h : (evalAddSub .W32 .SUBS (w32 (r n)) (w32 (r j)) none).2
      = some (cmpF32 (w32 (r n)) (w32 (r j))) := rfl
  simp only [execInstPure, execAddSubShift, rd32 n hx, rd32 j hj, h0, h]
  exact adv (e := e) (r := r) (sp := sp) (ps := cmpF32 (w32 (r n)) (w32 (r j))) (m := m) hn

theorem ex_addx (d n j : BitVec 5) (v w : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hj : (j == 31#5) = false)
    (hv : extendVal .W64 (r j) .SXTW 3 = v) (hw : r n + v = w) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubExt .W64 .ADD (.gpr d) (.gpr n) (.gpr j) .SXTW 3) (mk e r sp pc ps m)
      = mk e (upd r d w) sp npc ps m := by
  subst hw
  simp only [execInstPure, execAddSubExt, rd64 n hx, rd j hj, hv, add_eval, wr64 d hd, adv hn]

theorem ex_ccmp32 (n : BitVec 5) (c : CondCode) (x : BitVec 64) (h : ConditionHolds c ps = true)
    (y : BitVec 5) (nzcv : BitVec 4) (hx : (n == 31#5) = false) (hv : w32 (r n) = x)
    (hn : pc + 4#64 = npc) :
    execInstPure (.condCompareImm .W32 true (.gpr n) y nzcv c) (mk e r sp pc ps m)
      = mk e r sp npc (cmpF32 x (y.zeroExtend 64)) m := by
  subst hv
  have h' : ConditionHolds c (mk e r sp pc ps m).pstate = true := h
  have h2 : (evalAddSub .W32 .SUBS (w32 (r n)) (y.zeroExtend 64) none).2
      = some (cmpF32 (w32 (r n)) (y.zeroExtend 64)) := rfl
  simp only [execInstPure, execCondCompare, h', if_true, rd32 n hx, h2]
  exact adv (e := e) (r := r) (sp := sp) (ps := cmpF32 (w32 (r n)) (y.zeroExtend 64)) (m := m) hn

theorem ex_csel (d n j : BitVec 5) (c : CondCode) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hj : (j == 31#5) = false)
    (hv : (if ConditionHolds c ps then r n else r j) = v) (hn : pc + 4#64 = npc) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr j) c) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  have h' : (mk e r sp pc ps m).pstate = ps := rfl
  simp only [execInstPure, execCondSelect, h', rd64 n hx, rd64 j hj, hv, wr64 d hd, adv hn]

/-! System registers -/

theorem ex_mrs_dczid (d : BitVec 5) (hd : (d == 31#5) = false) (hn : pc + 4#64 = npc) :
    execInstPure (.sysReg true 0x5807#15 (.gpr d)) (mk e r sp pc ps m)
      = mk e (upd r d (A 4)) sp npc ps m := by
  show ((mk e r sp pc ps m).writeReg64 (.gpr d) 4#64).advancePC = _
  rw [wr d hd, adv hn]
  rfl

theorem ex_msr_tp (n : BitVec 5) (v : BitVec 64) (hx : (n == 31#5) = false) (hv : r n = v)
    (hn : pc + 4#64 = npc) :
    execInstPure (.sysReg false 0x5e82#15 (.gpr n)) (mk e r sp pc ps m)
      = mk { e with tpidrEl0 := v } r sp npc ps m := by
  have key : execInstPure (.sysReg false 0x5e82#15 (.gpr n)) (mk e r sp pc ps m)
      = ({ (mk e r sp pc ps m) with tpidrEl0 := (mk e r sp pc ps m).readReg64 (.gpr n) }).advancePC :=
    rfl
  rw [key, rd n hx, hv]
  exact adv (e := { e with tpidrEl0 := v }) (r := r) (sp := sp) (ps := ps) (m := m) hn

/-! Loads and stores -/

theorem aligned (h : sp.toNat % 16 = 0) (a : AddrMode) :
    checkAddrSPAligned (mk e r sp pc ps m) a = true := by
  unfold checkAddrSPAligned
  generalize a.baseReg = b
  cases b with
  | sp => exact spal h
  | gpr n => rfl
  | xzr => rfl

/-- A load of one register without write-back. -/
theorem ex_ldr (w : RegWidth) (sz : MemWidth) (d : BitVec 5) (a : AddrMode) (ea v v' : BitVec 64)
    (hs : sp.toNat % 16 = 0) (ha : evalAddrMode (mk e r sp pc ps m) a = (ea, none))
    (hr : m.canRead ea sz.bytes = true) (hv : m.readSized sz false ea = v)
    (hw : (match w with | .W32 => w32 v | .W64 => v) = v')
    (hd : (d == 31#5) = false) (hn : pc + 4#64 = npc) :
    execInstPure (.ldr w sz false (.gpr d) a) (mk e r sp pc ps m)
      = mk e (upd r d v') sp npc ps m := by
  subst hw
  have hr' : (mk e r sp pc ps m).mem.canRead ea sz.bytes = true := hr
  have hv' : (mk e r sp pc ps m).mem.readSized sz false ea = v := hv
  simp only [execInstPure, execLdr, aligned hs a, ha, hr', hv', Bool.not_true, Bool.false_eq_true,
    if_false]
  cases w
  · rw [wr32 d hd, adv hn]
  · rw [wr64 d hd, adv hn]

/-- `ldr xt, [xn], #off` -/
theorem ex_ldr_post (d n : BitVec 5) (off ea nb v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hea : r n = ea) (hnb : ea + off = nb)
    (hr : m.canRead ea 8 = true) (hv : m.read64 ea = v) (hn : pc + 4#64 = npc) :
    execInstPure (.ldr .W64 .X64 false (.gpr d) (.PostIndex (.gpr n) off)) (mk e r sp pc ps m)
      = mk e (upd (upd r n nb) d v) sp npc ps m := by
  have hr' : (mk e r sp pc ps m).mem.canRead ea 8 = true := hr
  have ha : evalAddrMode (mk e r sp pc ps m) (.PostIndex (.gpr n) off)
      = (ea, some (.gpr n, nb)) := by
    show ((mk e r sp pc ps m).readReg64 (.gpr n),
      some (Reg.gpr n, (mk e r sp pc ps m).readReg64 (.gpr n) + off)) = _
    rw [rd n hx, hea, hnb]
  have al : checkAddrSPAligned (mk e r sp pc ps m) (.PostIndex (.gpr n) off) = true := rfl
  simp only [execInstPure, execLdr, al, ha, MemWidth.bytes, hr', Bool.not_true, Bool.false_eq_true,
    if_false]
  show (((mk e r sp pc ps m).writeReg64 (.gpr n) nb).writeReg .W64 (.gpr d) (m.read64 ea)).advancePC
    = _
  rw [hv, wr n hx, wr64 d hd, adv hn]

theorem ex_ldp (a b : BitVec 5) (am : AddrMode) (ea eb va vb : BitVec 64)
    (hs : sp.toNat % 16 = 0) (hea : evalAddrMode (mk e r sp pc ps m) am = (ea, none))
    (heb : ea + 8#64 = eb) (hr : m.canRead ea 8 = true) (hr2 : m.canRead eb 8 = true)
    (hva : m.read64 ea = va) (hvb : m.read64 eb = vb)
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) (hn : pc + 4#64 = npc) :
    execInstPure (.ldp .W64 false (.gpr a) (.gpr b) am) (mk e r sp pc ps m)
      = mk e (upd (upd r a va) b vb) sp npc ps m := by
  have hr' : (mk e r sp pc ps m).mem.canRead ea 8 = true := hr
  have hr2' : (mk e r sp pc ps m).mem.canRead eb 8 = true := hr2
  simp only [execInstPure, execLdp, aligned hs am, hea, MemWidth.bytes, heb, hr', hr2',
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  show (((mk e r sp pc ps m).writeReg .W64 (.gpr a) (m.read64 ea)).writeReg .W64 (.gpr b)
    (m.read64 eb)).advancePC = _
  rw [hva, hvb, wr64 a ha, wr64 b hb, adv hn]

theorem ex_ldp_post (a b : BitVec 5) (off eb nsp va vb : BitVec 64)
    (hs : sp.toNat % 16 = 0) (hnsp : sp + off = nsp)
    (heb : sp + 8#64 = eb) (hr : m.canRead sp 8 = true) (hr2 : m.canRead eb 8 = true)
    (hva : m.read64 sp = va) (hvb : m.read64 eb = vb)
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) (hn : pc + 4#64 = npc) :
    execInstPure (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off)) (mk e r sp pc ps m)
      = mk e (upd (upd r a va) b vb) nsp npc ps m := by
  have hr' : (mk e r sp pc ps m).mem.canRead sp 8 = true := hr
  have hr2' : (mk e r sp pc ps m).mem.canRead eb 8 = true := hr2
  have he : evalAddrMode (mk e r sp pc ps m) (.PostIndex .sp off) = (sp, some (.sp, nsp)) := by
    subst hnsp; rfl
  simp only [execInstPure, execLdp, aligned hs (.PostIndex .sp off), he, MemWidth.bytes, heb, hr',
    hr2', Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  show ((((mk e r sp pc ps m).writeReg64 .sp nsp).writeReg .W64 (.gpr a) (m.read64 sp)).writeReg
    .W64 (.gpr b) (m.read64 eb)).advancePC = _
  have w : (mk e r sp pc ps m).writeReg64 .sp nsp = mk e r nsp pc ps m := rfl
  rw [hva, hvb, w, wr64 a ha, wr64 b hb, adv hn]

theorem ex_str (sz : MemWidth) (t : BitVec 5) (a : AddrMode) (ea v : BitVec 64)
    (hs : sp.toNat % 16 = 0) (ha : evalAddrMode (mk e r sp pc ps m) a = (ea, none))
    (hr : m.canWrite ea sz.bytes = true) (hv : r t = v) (ht : (t == 31#5) = false)
    (hn : pc + 4#64 = npc) :
    execInstPure (.str sz (.gpr t) a) (mk e r sp pc ps m)
      = mk e r sp npc ps (m.writeSized sz ea v) := by
  have hr' : (mk e r sp pc ps m).mem.canWrite ea sz.bytes = true := hr
  simp only [execInstPure, execStr, aligned hs a, ha, hr', Bool.not_true, Bool.false_eq_true,
    if_false, rd t ht, hv]
  exact adv (e := e) (r := r) (sp := sp) (ps := ps) (m := m.writeSized sz ea v) hn

theorem ex_stp (a b : BitVec 5) (am : AddrMode) (ea eb va vb : BitVec 64)
    (hs : sp.toNat % 16 = 0) (hea : evalAddrMode (mk e r sp pc ps m) am = (ea, none))
    (heb : ea + 8#64 = eb) (hr : m.canWrite ea 8 = true) (hr2 : m.canWrite eb 8 = true)
    (hva : r a = va) (hvb : r b = vb)
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) (hn : pc + 4#64 = npc) :
    execInstPure (.stp .W64 (.gpr a) (.gpr b) am) (mk e r sp pc ps m)
      = mk e r sp npc ps ((m.write64 ea va).write64 eb vb) := by
  have hr' : (mk e r sp pc ps m).mem.canWrite ea 8 = true := hr
  have hr2' : (mk e r sp pc ps m).mem.canWrite eb 8 = true := hr2
  simp only [execInstPure, execStp, aligned hs am, hea, MemWidth.bytes, heb, hr', hr2',
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, rd a ha, rd b hb, hva, hvb]
  exact adv (e := e) (r := r) (sp := sp) (ps := ps) (m := (m.write64 ea va).write64 eb vb) hn

theorem ex_stp_pre (a b : BitVec 5) (off ea eb va vb : BitVec 64)
    (hs : sp.toNat % 16 = 0) (hea : sp + off = ea)
    (heb : ea + 8#64 = eb) (hr : m.canWrite ea 8 = true) (hr2 : m.canWrite eb 8 = true)
    (hva : r a = va) (hvb : r b = vb)
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) (hn : pc + 4#64 = npc) :
    execInstPure (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)) (mk e r sp pc ps m)
      = mk e r ea npc ps ((m.write64 ea va).write64 eb vb) := by
  have hr' : (mk e r sp pc ps m).mem.canWrite ea 8 = true := hr
  have hr2' : (mk e r sp pc ps m).mem.canWrite eb 8 = true := hr2
  have he : evalAddrMode (mk e r sp pc ps m) (.PreIndex .sp off) = (ea, some (.sp, ea)) := by
    subst hea; rfl
  simp only [execInstPure, execStp, aligned hs (.PreIndex .sp off), he, MemWidth.bytes, heb, hr',
    hr2', Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, rd a ha, rd b hb, hva, hvb]
  exact adv (e := e) (r := r) (sp := ea) (ps := ps) (m := (m.write64 ea va).write64 eb vb) hn

theorem am_off (n : Reg) (off x ea : BitVec 64) (h : (mk e r sp pc ps m).readReg64 n = x)
    (he : x + off = ea) : evalAddrMode (mk e r sp pc ps m) (.Offset n off) = (ea, none) := by
  show ((mk e r sp pc ps m).readReg64 n + off, none) = _
  rw [h, he]

theorem am_uns (n : Reg) (off x ea : BitVec 64) (h : (mk e r sp pc ps m).readReg64 n = x)
    (he : x + off = ea) : evalAddrMode (mk e r sp pc ps m) (.UnscaledOffset n off) = (ea, none) := by
  show ((mk e r sp pc ps m).readReg64 n + off, none) = _
  rw [h, he]

theorem am_reg (n j : BitVec 5) (a : Nat) (x y ea : BitVec 64) (hx : (n == 31#5) = false)
    (hj : (j == 31#5) = false) (h : r n = x) (h' : extendVal .W64 (r j) .UXTX a = y)
    (he : x + y = ea) :
    evalAddrMode (mk e r sp pc ps m) (.RegOffset (.gpr n) (.gpr j) .UXTX a) = (ea, none) := by
  show ((mk e r sp pc ps m).readReg64 (.gpr n)
    + extendVal .W64 ((mk e r sp pc ps m).readReg64 (.gpr j)) .UXTX a, none) = _
  rw [rd n hx, rd j hj, h, h', he]

end Forms

/-! ## Flags of a comparison -/

theorem cmpF_c (x y : BitVec 64) : (cmpF x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold cmpF AddWithCarry64
  show (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb = _
  rw [BitVec.msb_eq_decide]
  simp [BitVec.toNat_add, BitVec.toNat_not]
  omega

theorem cmpF_z (x y : BitVec 64) : (cmpF x y).z = decide (x = y) := by
  have h : (cmpF x y).z = (x - y == 0#64) := by
    have e : (evalAddSub .W64 .SUB x y none).1 = x - y := by rw [sub_eval]
    show ((AddWithCarry64 x (~~~y) true).1 == 0#64) = _
    exact congrArg (· == 0#64) e
  rw [h, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_sub] at this
    omega
  · intro h; subst h; simp

theorem cond_hi (x y : BitVec 64) : ConditionHolds .HI (cmpF x y) = decide (y.toNat < x.toNat) := by
  show ((cmpF x y).c && !(cmpF x y).z) = _
  rw [cmpF_c, cmpF_z, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  rw [← BitVec.toNat_inj]
  omega

theorem cond_eq (x y : BitVec 64) : ConditionHolds .EQ (cmpF x y) = decide (x = y) := cmpF_z x y

theorem cond_ne (x y : BitVec 64) : ConditionHolds .NE (cmpF x y) = !decide (x = y) := by
  show (!(cmpF x y).z) = _
  rw [cmpF_z]

end Q770
end

section
-- module Solutions.Q807S.Q770.Start2
/-!
# Startup (q770): memory

`Base B T m0`: what startup needs of the loaded memory `m0` (stack `[B, T)`, startup frames in
`[B, B+4096)`). `OK B m0 m`: `m` differs from `m0` only in the startup footprint.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable {B T : Nat} {m0 m : Memory}

theorem OK.refl (B : Nat) (m : Memory) : OK B m m := Inv.refl _ _

theorem Base.footRw (h : Base B T m0) : ∀ a, F B a → IsRw m0 a := by
  intro a ha
  have e : a = A a.toNat := by unfold A; simp
  rw [e]
  refine h.rw _ ?_
  have := h.fr
  unfold F Foot at ha
  omega

theorem OK.code (hb : Base B T m0) (h : OK B m0 m) : Code m := Inv.code h hb.footRw hb.code

theorem OK.canRead (hb : Base B T m0) (h : OK B m0 m) (a n : Nat)
    (hr : (0x1000000 ≤ a ∧ a + n ≤ 0x1001000) ∨ (0x100f000 ≤ a ∧ a + n ≤ 0x1012000) ∨
      (B ≤ a ∧ a + n ≤ T)) : m.canRead (A a) n = true := by
  refine Inv.canRead h (A a) n (fun i hi => ?_)
  rw [show A a + BitVec.ofNat 64 i = A (a + i) from by unfold A; rw [BitVec.ofNat_add]]
  by_cases hc : 0x1000000 ≤ a + i ∧ a + i < 0x1001000
  · exact (hb.ro _ hc.1 hc.2).1
  · refine IsRw.readable (hb.rw _ ?_)
    have := hb.lo
    omega

theorem OK.canWrite (hb : Base B T m0) (h : OK B m0 m) (a n : Nat)
    (hr : (0x100f000 ≤ a ∧ a + n ≤ 0x1012000) ∨ (B ≤ a ∧ a + n ≤ T)) :
    m.canWrite (A a) n = true := by
  refine Inv.canWrite h (A a) n (fun i hi => ?_)
  rw [show A a + BitVec.ofNat 64 i = A (a + i) from by unfold A; rw [BitVec.ofNat_add]]
  refine hb.rw _ ?_
  omega

theorem foot_add {B a n : Nat} (hB : B + 4096 ≤ 2 ^ 48)
    (h : (B ≤ a ∧ a + n ≤ B + 4096) ∨ (0x1010f68 ≤ a ∧ a + n ≤ 0x1010f6c) ∨
      (0x1010f78 ≤ a ∧ a + n ≤ 0x1011000) ∨ (0x1011080 ≤ a ∧ a + n ≤ 0x1011218))
    (i : Nat) (hi : i < n) : F B (A a + BitVec.ofNat 64 i) := by
  rw [show A a + BitVec.ofNat 64 i = A (a + i) from by unfold A; rw [BitVec.ofNat_add]]
  unfold F Foot
  rw [A_toNat _ (by omega)]
  omega

theorem OK.w8 (hb : Base B T m0) (h : OK B m0 m) (a : Nat) (v : BitVec 8) (w : Wr B a 1) :
    OK B m0 (m.write8 (A a) v) := by
  have := foot_add (B := B) (by have := hb.fr; have := hb.hi; omega) w 0 (by omega)
  rw [show A a + BitVec.ofNat 64 0 = A a from BitVec.add_zero _] at this
  exact Inv.write8 h hb.footRw _ _ this

theorem OK.w64 (hb : Base B T m0) (h : OK B m0 m) (a : Nat) (v : BitVec 64) (w : Wr B a 8) :
    OK B m0 (m.write64 (A a) v) :=
  Inv.write64_q807s h hb.footRw _ _
    (foot_add (by have := hb.fr; have := hb.hi; omega) w)

theorem OK.w32 (hb : Base B T m0) (h : OK B m0 m) (a : Nat) (v : BitVec 32) (w : Wr B a 4) :
    OK B m0 (m.write32 (A a) v) := by
  have f := foot_add (B := B) (by have := hb.fr; have := hb.hi; omega) w
  unfold Mem.write32
  exact ((((Inv.write8 h hb.footRw _ _ (f 0 (by omega))).write8 hb.footRw _ _ (f 1 (by omega))).write8
    hb.footRw _ _ (f 2 (by omega))).write8 hb.footRw _ _ (f 3 (by omega)))

theorem OK.w128 (hb : Base B T m0) (h : OK B m0 m) (a : Nat) (v : BitVec 128) (w : Wr B a 16) :
    OK B m0 (m.write128 (A a) v) := by
  have e : A a + 8#64 = A (a + 8) := A_add a 8 (by omega)
  unfold Mem.write128
  simp only []
  rw [e]
  refine (h.w64 hb a _ ?_).w64 hb (a + 8) _ ?_ <;> (unfold Wr at w ⊢; omega)

/-! ## Reads after writes -/

theorem A_ne (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : A a ≠ A b :=
  fun e => h ((A_inj a b ha hb).1 e)

theorem out8 (m : Memory) (lo : Nat) (v : BitVec 8) (h : lo < 2 ^ 64) :
    Out lo 1 m (m.write8 (A lo) v) := by
  intro a ha hd
  rw [read8_write8, if_neg (A_ne _ _ ha h (by omega))]

theorem out64 (m : Memory) (lo : Nat) (v : BitVec 64) (h : lo + 8 ≤ 2 ^ 64) :
    Out lo 8 m (m.write64 (A lo) v) := by
  intro a ha hd
  refine read8_write64_other _ _ _ _ (fun j hj => ?_)
  rw [show A lo + BitVec.ofNat 64 j = A (lo + j) from by unfold A; rw [BitVec.ofNat_add]]
  exact A_ne _ _ ha (by omega) (by omega)

theorem out32 (m : Memory) (lo : Nat) (v : BitVec 32) (h : lo + 4 ≤ 2 ^ 64) :
    Out lo 4 m (m.write32 (A lo) v) := by
  intro a ha hd
  unfold Mem.write32
  simp only [read8_write8]
  have e : ∀ j : Nat, j < 4 → A lo + BitVec.ofNat 64 j = A (lo + j) := fun j _ => by
    unfold A; rw [BitVec.ofNat_add]
  have e0 : A lo + 0#64 = A (lo + 0) := e 0 (by omega)
  have e1 : A lo + 1#64 = A (lo + 1) := e 1 (by omega)
  have e2 : A lo + 2#64 = A (lo + 2) := e 2 (by omega)
  have e3 : A lo + 3#64 = A (lo + 3) := e 3 (by omega)
  rw [e0, e1, e2, e3, if_neg (A_ne _ _ ha (by omega) (by omega)),
    if_neg (A_ne _ _ ha (by omega) (by omega)), if_neg (A_ne _ _ ha (by omega) (by omega)),
    if_neg (A_ne _ _ ha (by omega) (by omega))]

theorem Out.trans {lo n lo' n' lo'' n'' : Nat} {m m' m'' : Memory} (h : Out lo n m m')
    (h' : Out lo' n' m' m'') (c1 : lo'' ≤ lo) (c2 : lo + n ≤ lo'' + n'') (c3 : lo'' ≤ lo')
    (c4 : lo' + n' ≤ lo'' + n'') : Out lo'' n'' m m'' := by
  intro a ha hd
  rw [h' a ha (by omega), h a ha (by omega)]

theorem out128 (m : Memory) (lo : Nat) (v : BitVec 128) (h : lo + 16 ≤ 2 ^ 64) :
    Out lo 16 m (m.write128 (A lo) v) := by
  have e : A lo + 8#64 = A (lo + 8) := A_add lo 8 (by omega)
  unfold Mem.write128
  simp only []
  rw [e]
  exact (out64 m lo _ (by omega)).trans (out64 _ (lo + 8) _ (by omega)) (by omega) (by omega)
    (by omega) (by omega)

theorem Out.r8 {lo n a : Nat} {m m' : Memory} (h : Out lo n m m') (ha : a < 2 ^ 64)
    (hd : a < lo ∨ lo + n ≤ a) : m'.read8 (A a) = m.read8 (A a) := h a ha hd

theorem Out.r64 {lo n a : Nat} {m m' : Memory} (h : Out lo n m m') (ha : a + 8 ≤ 2 ^ 64)
    (hd : a + 8 ≤ lo ∨ lo + n ≤ a) : m'.read64 (A a) = m.read64 (A a) := by
  refine read64_congr _ _ _ (fun i hi => ?_)
  rw [show A a + BitVec.ofNat 64 i = A (a + i) from by unfold A; rw [BitVec.ofNat_add]]
  exact h _ (by omega) (by omega)

theorem read32_congr (m m' : Memory) (a : BitVec 64)
    (h : ∀ i, i < 4 → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    m'.read32 a = m.read32 a := by
  unfold Mem.read32
  simp only []
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

theorem Out.r32 {lo n a : Nat} {m m' : Memory} (h : Out lo n m m') (ha : a + 4 ≤ 2 ^ 64)
    (hd : a + 4 ≤ lo ∨ lo + n ≤ a) : m'.read32 (A a) = m.read32 (A a) := by
  refine read32_congr _ _ _ (fun i hi => ?_)
  rw [show A a + BitVec.ofNat 64 i = A (a + i) from by unfold A; rw [BitVec.ofNat_add]]
  exact h _ (by omega) (by omega)

/-! The forms the simplifier uses. -/

section Simp

variable (m : Memory) (a b : Nat) (v : BitVec 64) (w : BitVec 32) (x : BitVec 8) (q : BitVec 128)

theorem r64_64 (h : a + 8 ≤ b ∨ b + 8 ≤ a) (ha : a + 8 ≤ 2 ^ 64) (hb : b + 8 ≤ 2 ^ 64) :
    (m.write64 (A b) v).read64 (A a) = m.read64 (A a) := (out64 m b v hb).r64 ha h

theorem r64_32 (h : a + 8 ≤ b ∨ b + 4 ≤ a) (ha : a + 8 ≤ 2 ^ 64) (hb : b + 4 ≤ 2 ^ 64) :
    (m.write32 (A b) w).read64 (A a) = m.read64 (A a) := (out32 m b w hb).r64 ha h

theorem r64_8 (h : a + 8 ≤ b ∨ b + 1 ≤ a) (ha : a + 8 ≤ 2 ^ 64) (hb : b < 2 ^ 64) :
    (m.write8 (A b) x).read64 (A a) = m.read64 (A a) := (out8 m b x hb).r64 ha h

theorem r32_64 (h : a + 4 ≤ b ∨ b + 8 ≤ a) (ha : a + 4 ≤ 2 ^ 64) (hb : b + 8 ≤ 2 ^ 64) :
    (m.write64 (A b) v).read32 (A a) = m.read32 (A a) := (out64 m b v hb).r32 ha h

theorem r64_64_same : (m.write64 (A a) v).read64 (A a) = v := read64_write64_same _ _ _

end Simp

/-! ## Reads of the loaded memory preserved by `OK` -/

end Q770
end

section
-- module Solutions.Q807S.Q770.Start3
/-!
# Startup (q770): the loaded state
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Strings on the initial stack -/

/-! ## The layout -/

variable (i : ProcessInputs)

theorem add_A (n k : Nat) : A n + BitVec.ofNat 64 k = A (n + k) := by
  unfold A; rw [BitVec.ofNat_add]

/-! ## What `ctPre` gives -/

/-! ## `loadState` -/


end Q770
end

section
-- module Solutions.Q807S.Q770.Start5
/-!
# Startup (q770): reachability, the system call, the initial stack and data
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

theorem Reach.done {k : St → St} {s : St} {Q : St → Prop} (h : Q s) : Reach k s Q :=
  ⟨s, Runs.refl k s, h⟩

theorem sxR {k : St → St} {e e' : St} {Q : St → Prop} {r r' : BitVec 5 → BitVec 64}
    {sp sp' pc' : BitVec 64} {ps ps' : PState} {m m' : Memory} (o : Nat) (i : Instr)
    (hrun : e.status = .Running) (hc : Code m) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ o ≠ 0x704)
    (hdec : decode (word o) = some i) (hok : okI i = true)
    (hex : ∀ os, execInstPure i (mk (setOs os e) r sp (P o) ps m) = mk (setOs os e') r' sp' pc' ps' m')
    (rest : Reach k (mk e' r' sp' pc' ps' m') Q) : Reach k (mk e r sp (P o) ps m) Q := by
  obtain ⟨t, h, q⟩ := rest
  exact ⟨t, sx o i hrun hc ho hdec hok hex h, q⟩

/-- `set_tid_address` (the only system call of startup). -/
theorem sxSvc {k : St → St} (hk : KernelOk k) {e : St} {Q : St → Prop} {r : BitVec 5 → BitVec 64}
    {sp pc' : BitVec 64} {ps : PState} {m : Memory} (o : Nat) (hrun : e.status = .Running)
    (hc : Code m) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ o ≠ 0x704)
    (hdec : decode (word o) = some (.system false 0#16)) (h8 : r 8 = 96#64)
    (hn : P o + 4#64 = pc')
    (rest : Reach k (mk e (upd r 0 1#64) sp pc' ps m) Q) : Reach k (mk e r sp (P o) ps m) Q := by
  obtain ⟨t, h, q⟩ := rest
  refine ⟨t, ?_, q⟩
  obtain ⟨tr, hv, run⟩ := h
  have hf : (kernelProgram k).fetchMem m (P o) = some (.system false 0#16) := by
    rw [fetch _ hc (P o) o rfl ho.1 ho.2.1, hdec]
  have hne : P o ≠ mainAddr := by
    intro h'
    have := congrArg BitVec.toNat h'
    have e1 : mainAddr.toNat = 0x1001704 := rfl
    have e2 : (P o).toNat = 0x1001000 + o := by
      unfold P; rw [BitVec.toNat_ofNat]; omega
    omega
  have h8' : ∀ os, (mk (setOs os e) r sp (P o) ps m).readReg64 Reg.x8 = 96#64 := fun os => by
    show (mk (setOs os e) r sp (P o) ps m).readReg64 (.gpr 8#5) = _
    rw [rd _ (by decide)]; exact h8
  have post : ∀ os, wrapSvcState (mk (setOs os e) r sp (P o) ps m)
      (execSetTidAddress (mk (setOs os e) r sp (P o) ps m))
      = mk (setOs os e) (upd r 0 1#64) sp pc' ps m := by
    intro os
    have a : execSetTidAddress (mk (setOs os e) r sp (P o) ps m)
        = mk (setOs os e) (upd r 0 1#64) sp pc' ps m := by
      unfold execSetTidAddress
      show ((mk (setOs os e) r sp (P o) ps m).writeReg64 (.gpr 0#5) 1#64).advancePC = _
      rw [wr _ (by decide), adv hn]
      rfl
    rw [a]
    unfold wrapSvcState mk
    congr 1
    show (⟨_⟩ : Memory) = m
    cases m with
    | mk c => simp
  refine ⟨.pc (P o) :: (instEffects (mk e r sp (P o) ps m) (mk e (upd r 0 1#64) sp pc' ps m)
    (.system false 0#16) ++ tr), ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · intro h; cases h
    have key : NoVar (instEffects (mk e r sp (P o) ps m) (mk e (upd r 0 1#64) sp pc' ps m)
        (.system false 0#16)) := by
      have base : NoVar (instEffectsBase (mk e r sp (P o) ps m) (mk e (upd r 0 1#64) sp pc' ps m)
          (.system false 0#16)) := by
        have h8'' : (mk e r sp (P o) ps m).readReg64 Reg.x8 = 96#64 := h8' e.os
        have st : (mk e (upd r 0 1#64) sp pc' ps m).status = .Running := hrun
        intro x hx
        simp only [instEffectsBase, linuxSvcEffects, h8'', st] at hx
        have e96 : (96#64).toNat = 96 := rfl
        simp only [e96, Bool.not_false, beq_self_eq_true, Bool.and_self, if_true] at hx
        intro hc; subst hc
        simp at hx
      unfold instEffects
      simp only []
      split
      · exact base
      split
      · exact base
      · refine noVar_append base (fun x hx => ?_)
        rw [List.mem_singleton.1 hx]
        intro h; cases h
    rcases List.mem_append.1 hx with hx | hx
    · exact key x hx
    · exact hv x hx
  · intro os v tr' hr
    have hstep : Step (kernelProgram k) (mk (setOs os e) r sp (P o) ps m)
        (mk (setOs os e) (upd r 0 1#64) sp pc' ps m) := by
      rw [← post os]
      refine Step.exec_svc (prog := kernelProgram k) (s := mk (setOs os e) r sp (P o) ps m) hrun hf
        ⟨k (mk (setOs os e) r sp (P o) ps m), rfl, ?_⟩
      rw [kernel_setTid hk _ (h8' os)]
    have hcont : ¬ Stop (mk (setOs os e) r sp (P o) ps m) := by
      rintro (⟨_, h⟩ | ⟨c, h⟩ | ⟨c, h⟩)
      · exact hne h
      · exact absurd (hrun.symm.trans h) (by intro hc; cases hc)
      · exact absurd (hrun.symm.trans h) (by intro hc; cases hc)
    have he : stepEffects (kernelProgram k) (mk (setOs os e) r sp (P o) ps m)
        (mk (setOs os e) (upd r 0 1#64) sp pc' ps m)
        = .pc (P o) :: instEffects (mk e r sp (P o) ps m) (mk e (upd r 0 1#64) sp pc' ps m)
          (.system false 0#16) := by
      unfold stepEffects
      have : (kernelProgram k).fetchMem (mk (setOs os e) r sp (P o) ps m).mem
          (mk (setOs os e) r sp (P o) ps m).pc = some (.system false 0#16) := hf
      rw [this]
      rfl
    have := RunTo.step hcont hstep (run os v tr' hr)
    rw [he] at this
    rw [List.cons_append, List.append_assoc]
    exact this

theorem A_neg' (a k : Nat) (x : BitVec 64) (hx : x = -(BitVec.ofNat 64 k)) (h : k ≤ a) :
    A a + x = A (a - k) := by
  subst hx
  have e : A a = A (a - k) + BitVec.ofNat 64 k := by
    unfold A; rw [← BitVec.ofNat_add, show a - k + k = a by omega]
  rw [e, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

theorem extend_sxtw3 (n : Nat) (hn : n < 2 ^ 31) :
    extendVal .W64 (A n) .SXTW 3 = A (8 * n) := by
  have e : extendVal .W64 (A n) .SXTW 3 = (((A n).truncate 32).signExtend 64) <<< 3 := rfl
  have t : (A n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [A, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have m : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    omega
  rw [e, t, BitVec.signExtend_eq_setWidth_of_msb_false m]
  apply BitVec.eq_of_toNat_eq
  simp only [A, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

theorem wsX (m : Memory) (a v : BitVec 64) : m.writeSized .X64 a v = m.write64 a v := rfl

theorem wsW (m : Memory) (a v : BitVec 64) :
    m.writeSized .W32 a v = m.write32 a (v.setWidth 32) := rfl

theorem wsB (m : Memory) (a v : BitVec 64) :
    m.writeSized .B8 a v = m.write8 a (v.setWidth 8) := rfl

/-! ## Reading words from bytes -/

theorem read64_bytes (m : Memory) (a : Nat) (w : BitVec 64)
    (h : ∀ k, k < 8 → m.read8 (A (a + k)) = w.extractLsb' (8 * k) 8) : m.read64 (A a) = w := by
  have e : ∀ k, k < 8 → m.read8 (A a + BitVec.ofNat 64 k) = w.extractLsb' (8 * k) 8 :=
    fun k hk => by rw [add_A]; exact h k hk
  unfold Mem.read64
  simp only []
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    show (4#64) = BitVec.ofNat 64 4 from rfl, show (5#64) = BitVec.ofNat 64 5 from rfl,
    show (6#64) = BitVec.ofNat 64 6 from rfl, show (7#64) = BitVec.ofNat 64 7 from rfl,
    e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega),
    e 6 (by omega), e 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with
    h | h | h | h | h | h | h | h
  all_goals
    repeat' (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega

/-! ## The initial stack -/

/-! ## The initial data -/

end Q770
end

section
-- module Solutions.Q807S.Q770.Start6
/-!
# Startup (q770), stage 1: `_start`, `__libc_start_main` up to `bl __init_libc`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory that differs from the loaded one only in the startup frames -/

section

variable {B T : Nat} {m0 m : Memory}

theorem Stk.refl (B : Nat) (m : Memory) : Stk B m m := ⟨OK.refl _ _, fun _ _ _ => rfl⟩

theorem Out.step {B a n : Nat} {m0 m m' : Memory} (h : Out B 4096 m0 m) (h' : Out a n m m')
    (c1 : B ≤ a) (c2 : a + n ≤ B + 4096) : Out B 4096 m0 m' :=
  h.trans h' (Nat.le_refl _) (Nat.le_refl _) c1 c2

theorem Stk.w64 (hb : Base B T m0) (h : Stk B m0 m) (a : Nat) (v : BitVec 64)
    (w : B ≤ a ∧ a + 8 ≤ B + 4096) : Stk B m0 (m.write64 (A a) v) :=
  ⟨h.ok.w64 hb a v (Or.inl w),
    h.out.step (out64 m a v (by have := hb.fr; have := hb.hi; omega)) w.1 w.2⟩

theorem Stk.w128 (hb : Base B T m0) (h : Stk B m0 m) (a : Nat) (v : BitVec 128)
    (w : B ≤ a ∧ a + 16 ≤ B + 4096) : Stk B m0 (m.write128 (A a) v) :=
  ⟨h.ok.w128 hb a v (Or.inl w),
    h.out.step (out128 m a v (by have := hb.fr; have := hb.hi; omega)) w.1 w.2⟩

/-- A word outside the startup frames is that of the loaded memory. -/
theorem Stk.r64 (h : Stk B m0 m) (a : Nat) (ha : a + 8 ≤ 2 ^ 64) (hd : a + 8 ≤ B ∨ B + 4096 ≤ a) :
    m.read64 (A a) = m0.read64 (A a) := h.out.r64 ha hd

theorem Stk.canRead (hb : Base B T m0) (h : Stk B m0 m) (a n : Nat)
    (hr : (0x1000000 ≤ a ∧ a + n ≤ 0x1001000) ∨ (0x100f000 ≤ a ∧ a + n ≤ 0x1012000) ∨
      (B ≤ a ∧ a + n ≤ T)) : m.canRead (A a) n = true := h.ok.canRead hb a n hr

theorem Stk.canWrite (hb : Base B T m0) (h : Stk B m0 m) (a n : Nat)
    (hr : (0x100f000 ≤ a ∧ a + n ≤ 0x1012000) ∨ (B ≤ a ∧ a + n ≤ T)) :
    m.canWrite (A a) n = true := h.ok.canWrite hb a n hr

theorem Stk.code (hb : Base B T m0) (h : Stk B m0 m) : Code m := h.ok.code hb

end

theorem sp16 (a : Nat) (h : a < 2 ^ 64) (h' : a % 16 = 0) : (A a).toNat % 16 = 0 := by
  rw [A_toNat _ h]; exact h'

/-! ## Stage 1 -/

theorem s1 {k : St → St} {e : St} {Q : St → Prop} (hrun : e.status = .Running) {B T : Nat}
    {m0 : Memory} (hb : Base B T m0) (S n a0 : Nat) (hS : S = B + 4096) (hST : S + 16 ≤ T)
    (hS16 : S % 16 = 0) (hn : n < 2 ^ 31)
    (g18 : m0.canRead (A 0x100fe18) 8 = true) (g20 : m0.canRead (A 0x100fe20) 8 = true)
    (g28 : m0.read64 (A 0x100fe28) = P 0x704)
    (hargc : m0.read64 (A S) = A n) (hargv0 : m0.read64 (A (S + 8)) = A a0)
    (r : BitVec 5 → BitVec 64) (ps : PState)
    (hQ : ∀ r' ps' m', Stk B m0 m' → r' 19 = A (S + 8) → r' 20 = A n → r' 21 = P 0x704 →
      r' 0 = A (S + 16 + 8 * n) → r' 1 = A a0 → r' 30 = P 0x9ddc →
      Reach k (mk e r' (A (S - 48)) (P 0x9b5c) ps' m') Q) :
    Reach k (mk e r (A S) (P 0x6c0) ps m0) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have hlo : 2 ^ 38 ≤ B := hb.lo
  have st := Stk.refl B m0
  have h0 := st.code hb
  have sa : (A S).toNat % 16 = 0 := sp16 S (by omega) hS16
  refine sxR 0x6c0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 29 0 0 0 rfl (by decide) rfl) ?_
  refine sxR 0x6c4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 30 0 0 0 rfl (by decide) rfl) ?_
  refine sxR 0x6c8 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 0 .sp 0 (A S) 0 (A S) rfl rfl rfl (BitVec.add_zero _) rfl) ?_
  refine sxR 0x6cc _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 1 0xfffffffffefff000#64 0 rfl (by decide) rfl) ?_
  refine sxR 0x6d0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 1 (.gpr 1) 0 (A 0) 0 (A 0) rfl rfl rfl (BitVec.add_zero _) rfl) ?_
  refine sxR 0x6d4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_andsp 0 0xfffffffffffffff0#64 (A S) rfl (by
      show A S &&& 0xfffffffffffffff0#64 = A S
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, A_toNat _ (by omega)]
      show S &&& 18446744073709551600 = S
      have : S &&& 18446744073709551600 = S / 16 * 16 := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and, show S / 16 * 16 = 2 ^ 4 * (S / 2 ^ 4) by omega,
          show (18446744073709551600 : Nat) = 2 ^ 4 * (2 ^ 60 - 1) by rfl,
          Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow,
          Nat.testBit_two_pow_sub_one]
        by_cases c : 4 ≤ j
        · rw [show j - 4 + 4 = j by omega]
          by_cases d : j - 4 < 60
          · simp [c, d]
          · have : S.testBit j = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show S < 2 ^ 64 by omega)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [c, d, this]
        · simp [c]
      rw [this]; omega) rfl) ?_
  refine sxR 0x6d8 _ hrun h0 (by omega) (by decide +kernel) (by rfl) (fun os => ex_b 4 rfl) ?_
  refine sxR 0x6dc _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 2 0 (A S) rfl rfl rfl rfl) ?_
  refine sxR 0x6e0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 4 0xe000 0x100f000 rfl (by decide) rfl) ?_
  refine sxR 0x6e4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 3 0xe000 0x100f000 rfl (by decide) rfl) ?_
  refine sxR 0x6e8 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 0 0xe000 0x100f000 rfl (by decide) rfl) ?_
  refine sxR 0x6ec _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 4 (.Offset (.gpr 4) 0xe18) (A 0x100fe18) _ _ sa
      (am_off _ _ (A 0x100f000) _ rfl rfl) g18 rfl rfl rfl rfl) ?_
  refine sxR 0x6f0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 5 0 0 0 rfl (by decide) rfl) ?_
  refine sxR 0x6f4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 3 (.Offset (.gpr 3) 0xe20) (A 0x100fe20) _ _ sa
      (am_off _ _ (A 0x100f000) _ rfl rfl) g20 rfl rfl rfl rfl) ?_
  refine sxR 0x6f8 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 0 (.Offset (.gpr 0) 0xe28) (A 0x100fe28) (P 0x704) (P 0x704) sa
      (am_off _ _ (A 0x100f000) _ rfl rfl)
      (st.canRead hb _ 8 (by omega)) g28 rfl rfl rfl) ?_
  refine sxR 0x6fc _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr_post 1 2 8 (A S) (A (S + 8)) (A n) rfl rfl rfl (A_add S 8 (by omega))
      (st.canRead hb _ 8 (by omega)) hargc rfl) ?_
  refine sxR 0x700 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_b (npc := P 0x9db0) 0x96b0 (by decide +kernel)) ?_
  -- __libc_start_main
  have f1 := st.w64 hb (S - 48) (A 0) (by omega)
  refine sxR 0x9db0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp_pre 29 30 (-48) (A (S - 48)) (A (S - 40)) (A 0) (A 0) sa
      (A_neg' S 48 _ rfl (by omega))
      (by rw [show S - 40 = S - 48 + 8 by omega]; exact A_add (S - 48) 8 (by omega))
      (st.canWrite hb _ 8 (by omega)) (st.canWrite hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  have f2 := f1.w64 hb (S - 40) (A 0) (by omega)
  have sb : (A (S - 48)).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  refine sxR 0x9db4 _ hrun (f2.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 29 .sp 0 (A (S - 48)) 0 (A (S - 48)) rfl rfl rfl (BitVec.add_zero _) rfl) ?_
  refine sxR 0x9db8 _ hrun (f2.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 19 20 (.Offset .sp 16) (A (S - 32)) (A (S - 24)) (r 19) (r 20) sb
      (am_off _ _ (A (S - 48)) _ rfl (by
        rw [show S - 32 = S - 48 + 16 by omega]; exact A_add (S - 48) 16 (by omega)))
      (by rw [show S - 24 = S - 32 + 8 by omega]; exact A_add (S - 32) 8 (by omega))
      (f2.canWrite hb _ 8 (by omega)) (f2.canWrite hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  have f3 := (f2.w64 hb (S - 32) (r 19) (by omega)).w64 hb (S - 24) (r 20) (by omega)
  refine sxR 0x9dbc _ hrun (f3.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 19 2 (A (S + 8)) rfl rfl rfl rfl) ?_
  refine sxR 0x9dc0 _ hrun (f3.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov32 20 1 (A n) rfl rfl (w32_A n (by omega)) rfl) ?_
  refine sxR 0x9dc4 _ hrun (f3.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 21 (.Offset .sp 32) (A (S - 16)) (r 21) sb
      (am_off _ _ (A (S - 48)) _ rfl (by
        rw [show S - 16 = S - 48 + 32 by omega]; exact A_add (S - 48) 32 (by omega)))
      (f3.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  have f4 := f3.w64 hb (S - 16) (r 21) (by omega)
  refine sxR 0x9dc8 _ hrun (f4.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addx 2 2 1 (A (8 * n)) (A (S + 8 + 8 * n)) rfl rfl rfl
      (extend_sxtw3 n hn) (A_add_A _ _) rfl) ?_
  refine sxR 0x9dcc _ hrun (f4.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 21 0 (P 0x704) rfl rfl rfl rfl) ?_
  refine sxR 0x9dd0 _ hrun (f4.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 0 (.gpr 2) 8 (A (S + 8 + 8 * n)) 8 (A (S + 16 + 8 * n)) rfl rfl rfl
      (by rw [show S + 16 + 8 * n = S + 8 + 8 * n + 8 by omega]; exact A_add (S + 8 + 8 * n) 8 (by omega)) rfl) ?_
  refine sxR 0x9dd4 _ hrun (f4.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 1 (.Offset (.gpr 19) 0) (A (S + 8)) (A a0) (A a0) sb
      (am_off _ _ (A (S + 8)) _ rfl (BitVec.add_zero _))
      (f4.canRead hb _ 8 (by omega))
      (by
        show Mem.read64 _ (A (S + 8)) = _
        simp only [wsX]
        rw [f4.r64 (S + 8) (by omega) (by omega)]; exact hargv0)
      rfl rfl rfl) ?_
  refine sxR 0x9dd8 _ hrun (f4.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bl (npc := P 0x9b5c) (-636) (P 0x9ddc) (by decide +kernel) (by decide +kernel)) ?_
  exact hQ _ _ _ f4 rfl rfl rfl rfl rfl rfl

end Q770
end

section
-- module Solutions.Q807S.Q770.Start7
/-!
# Startup (q770): `memset(aux, 0, 304)`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Address arithmetic -/

theorem and_mask (n k : Nat) (hn : n < 2 ^ 64) (hk : k < 64) :
    A n &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ k) = A (n / 2 ^ k * 2 ^ k) := by
  have hk' : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hle : n / 2 ^ k * 2 ^ k ≤ n := Nat.div_mul_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, A_toNat _ hn, A_toNat _ (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  have hsplit : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hm : 2 ^ 64 - 2 ^ k = 2 ^ k * (2 ^ (64 - k) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← hsplit]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, hm, Nat.mul_comm (n / 2 ^ k), Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases c : k ≤ j
  · rw [show j - k + k = j by omega]
    by_cases d : j - k < 64 - k
    · simp [c, d]
    · have : n.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [c, d, this]
  · simp [c]

theorem and16 (n : Nat) (hn : n < 2 ^ 64) :
    A n &&& 0xfffffffffffffff0#64 = A (n / 16 * 16) := and_mask n 4 hn (by omega)

theorem and64 (n : Nat) (hn : n < 2 ^ 64) :
    A n &&& 0xffffffffffffffc0#64 = A (n / 64 * 64) := and_mask n 6 hn (by omega)

theorem and64' (n : Nat) (hn : n < 2 ^ 64) : A n &&& ~~~63#64 = A (n / 64 * 64) := and64 n hn

theorem A_sub (a b : Nat) (h : b ≤ a) : A a - A b = A (a - b) := by
  have e : A a = A (a - b) + A b := by rw [A_add_A, show a - b + b = a by omega]
  rw [e, BitVec.add_sub_cancel]

/-! ## SIMD stores of zero -/

section Forms

variable {e : St} {r : BitVec 5 → BitVec 64} {sp pc npc : BitVec 64} {ps : PState} {m : Memory}

theorem readV0 (he : e.vregs = VRegFile.empty) (j : BitVec 5) :
    (mk e r sp pc ps m).readVReg128 j = 0#128 := by
  show e.vregs.read j = 0#128
  rw [he]; rfl

theorem ex_dup (he : e.vregs = VRegFile.empty) (h1 : r 1 = A 0) (hn : pc + 4#64 = npc) :
    execInstPure (.simdInsDup true false 1#5 1#4 1#5 0#5) (mk e r sp pc ps m)
      = mk e r sp npc ps m := by
  have hx : (mk e r sp pc ps m).readReg64 (Reg.fromZRBits 1#5) = A 0 := h1
  have hv : (mk e r sp pc ps m).writeVReg128 0#5 0#128 = mk e r sp pc ps m := by
    have w : e.vregs.write 0#5 0#128 = e.vregs := by
      rw [he]
      unfold VRegFile.write VRegFile.empty
      congr 1
      funext i
      split <;> rfl
    unfold CpuState.writeVReg128 mk
    simp only [w]
  have hres : mapSimdLanes true 8 0#128
      (fun _ => (A 0).zeroExtend 128 &&& ((1#128 <<< 8) - 1#128)) = 0#128 := by decide +kernel
  show ((mk e r sp pc ps m).writeVReg128 0#5 (mapSimdLanes true 8 0#128
    (fun _ => ((mk e r sp pc ps m).readReg64 (Reg.fromZRBits 1#5)).zeroExtend 128
      &&& ((1#128 <<< 8) - 1#128)))).advancePC = _
  rw [hx, hres, hv]
  exact adv hn

theorem ex_strq (he : e.vregs = VRegFile.empty) (a : AddrMode) (ea : BitVec 64)
    (hs : sp.toNat % 16 = 0) (ha : evalAddrMode (mk e r sp pc ps m) a = (ea, none))
    (hr : m.canWrite ea 16 = true) (hn : pc + 4#64 = npc) :
    execInstPure (.strSimd .Q128 0#5 a) (mk e r sp pc ps m)
      = mk e r sp npc ps (m.write128 ea 0#128) := by
  have hr' : (mk e r sp pc ps m).mem.canWrite ea SimdMemSize.Q128.bytes = true := hr
  simp only [execInstPure, aligned hs, ha, hr', Bool.not_true, Bool.false_eq_true, if_false,
    readV0 he]
  show ((mk e r sp pc ps m).setMem (m.write128 ea 0#128)).advancePC = _
  exact adv hn

theorem ex_stpq (he : e.vregs = VRegFile.empty) (a : AddrMode) (ea eb : BitVec 64)
    (hs : sp.toNat % 16 = 0) (ha : evalAddrMode (mk e r sp pc ps m) a = (ea, none))
    (heb : ea + 16#64 = eb) (hr : m.canWrite ea 16 = true) (hr2 : m.canWrite eb 16 = true)
    (hn : pc + 4#64 = npc) :
    execInstPure (.stpSimd .Q128 0#5 0#5 a) (mk e r sp pc ps m)
      = mk e r sp npc ps ((m.write128 ea 0#128).write128 eb 0#128) := by
  subst heb
  have hr' : (mk e r sp pc ps m).mem.canWrite ea SimdMemSize.Q128.bytes = true := hr
  have hr2' : (mk e r sp pc ps m).mem.canWrite (ea + 16#64) SimdMemSize.Q128.bytes = true := hr2
  simp only [execInstPure, aligned hs, ha, hr', hr2', Bool.not_true, Bool.false_eq_true, if_false,
    readV0 he, Bool.and_self]
  show ((mk e r sp pc ps m).setMem ((m.write128 ea 0#128).write128 (ea + 16#64) 0#128)).advancePC = _
  exact adv hn

theorem ex_dczva (t : BitVec 5) (ea : BitVec 64) (ht : (t == 31#5) = false)
    (hea : r t &&& ~~~63#64 = ea) (hr : m.canWrite ea 64 = true) (hn : pc + 4#64 = npc) :
    execInstPure (.dcZva (.gpr t)) (mk e r sp pc ps m)
      = mk e r sp npc ps ((((m.write128 ea 0#128).write128 (ea + 16#64) 0#128).write128
          (ea + 16#64 + 16#64) 0#128).write128 (ea + 16#64 + 16#64 + 16#64) 0#128) := by
  have hx : (mk e r sp pc ps m).readReg64 (.gpr t) &&& ~~~63#64 = ea := by
    rw [rd t ht]; exact hea
  have hr' : (mk e r sp pc ps m).mem.canWrite ea 64 = true := hr
  simp only [execInstPure, hx, hr', Bool.not_true, Bool.false_eq_true, if_false]
  exact adv hn

end Forms

/-! ## Zeroed intervals -/

theorem w64_zero_byte (m : Memory) (a k : Nat) (hk : k < 8) :
    (m.write64 (A a) 0#64).read8 (A (a + k)) = 0#8 := by
  rw [← add_A]
  unfold Mem.write64
  simp only [read8_write8]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem w128_zero_byte (m : Memory) (a c : Nat) (h1 : a ≤ c) (h2 : c < a + 16)
    (h : a + 16 ≤ 2 ^ 63) : (m.write128 (A a) 0#128).read8 (A c) = 0#8 := by
  have e : A a + 8#64 = A (a + 8) := A_add a 8 (by omega)
  unfold Mem.write128
  simp only []
  rw [e]
  have z : ∀ s, (0#128).extractLsb' s 64 = 0#64 := fun s => by simp
  rw [z, z]
  by_cases hc : a + 8 ≤ c
  · have := w64_zero_byte (m.write64 (A a) 0#64) (a + 8) (c - (a + 8)) (by omega)
    rwa [show a + 8 + (c - (a + 8)) = c by omega] at this
  · rw [(out64 _ (a + 8) 0#64 (by omega)).r8 (a := c) (by omega) (Or.inl (by omega))]
    have := w64_zero_byte m a (c - a) (by omega)
    rwa [show a + (c - a) = c by omega] at this

theorem Mz.w128 {B T : Nat} {m0 m1 m : Memory} {X hi a : Nat} (hb : Base B T m0)
    (h : Mz B m0 m1 X hi m) (c1 : X ≤ a) (c2 : a ≤ hi) (c3 : a + 16 ≤ X + 304)
    (w : B ≤ X ∧ X + 304 ≤ B + 4096) (hi' : Nat) (e : hi' ≤ max hi (a + 16)) :
    Mz B m0 m1 X hi' (m.write128 (A a) 0#128) := by
  have hT := hb.hi
  have hfr := hb.fr
  have hle := h.le
  refine ⟨by omega, h.stk.w128 hb a _ (by omega), ?_, fun c d1 d2 => ?_⟩
  · exact h.out.trans (out128 m a _ (by omega)) (Nat.le_refl _) (Nat.le_refl _) c1 c3
  by_cases hc : a ≤ c ∧ c < a + 16
  · exact w128_zero_byte _ _ _ hc.1 hc.2 (by omega)
  · rw [(out128 m a 0#128 (by omega)).r8 (a := c) (by omega) (by omega)]
    exact h.zero c d1 (by omega)

/-! ## The `dc zva` loop -/

theorem zva_loop {k : St → St} {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    {B T : Nat} {m0 m1 : Memory} (hb : Base B T m0) (X : Nat) (w : B + 64 ≤ X ∧ X + 304 ≤ B + 4096)
    (sp : BitVec 64) (r0 : BitVec 5 → BitVec 64)
    (hQ : ∀ r' ps' m' hi, Mz B m0 m1 X hi m' → X + 240 ≤ hi → r' 4 = r0 4 → r' 19 = r0 19 →
      r' 20 = r0 20 → r' 21 = r0 21 → r' 30 = r0 30 → r' 0 = r0 0 →
      Reach k (mk e r' sp (P 0xc8d0) ps' m') Q) :
    ∀ (v p : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory),
      p % 64 = 0 → p + v + 128 = X + 304 → X ≤ p + 64 → r 2 = A v → r 3 = A p →
      Mz B m0 m1 X (p + 64) m → r 4 = r0 4 → r 19 = r0 19 → r 20 = r0 20 → r 21 = r0 21 →
      r 30 = r0 30 → r 0 = r0 0 → Reach k (mk e r sp (P 0xc8c0) ps m) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have hfr : B + 4096 ≤ T := hb.fr
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro p r ps m hp hv hX h2 h3 hm h4 h19 h20 h21 h30 h00
    have h0 := hm.stk.code hb
    have e64 : A p + 64#64 = A (p + 64) := A_add p 64 (by omega)
    refine sxR 0xc8c0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_addi 3 (.gpr 3) 64 (A p) 64 (A (p + 64)) rfl h3 rfl e64 rfl) ?_
    have f1 := hm.w128 hb (a := p + 64) hX (Nat.le_refl _) (by omega) (by omega) (p + 64 + 16)
      (by omega)
    have f2 := f1.w128 hb (a := p + 64 + 16) (by omega) (Nat.le_refl _) (by omega) (by omega)
      (p + 64 + 32) (by omega)
    have f3 := f2.w128 hb (a := p + 64 + 32) (by omega) (Nat.le_refl _) (by omega) (by omega)
      (p + 64 + 48) (by omega)
    have f4 := f3.w128 hb (a := p + 64 + 48) (by omega) (Nat.le_refl _) (by omega) (by omega)
      (p + 64 + 64) (by omega)
    have e1 : A (p + 64) + 16#64 = A (p + 64 + 16) := A_add _ 16 (by omega)
    have e2 : A (p + 64 + 16) + 16#64 = A (p + 64 + 32) := A_add _ 16 (by omega)
    have e3 : A (p + 64 + 32) + 16#64 = A (p + 64 + 48) := A_add _ 16 (by omega)
    have f4' : Mz B m0 m1 X (p + 64 + 64) ((((m.write128 (A (p + 64)) 0#128).write128
        (A (p + 64) + 16#64) 0#128).write128 (A (p + 64) + 16#64 + 16#64) 0#128).write128
        (A (p + 64) + 16#64 + 16#64 + 16#64) 0#128) := by
      rw [e1, e2, e3]; exact f4
    refine sxR 0xc8c4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_dczva 3 (A (p + 64)) rfl
        (by
          show A (p + 64) &&& ~~~63#64 = A (p + 64)
          rw [and64' _ (by omega), show (p + 64) / 64 * 64 = p + 64 by omega])
        (hm.stk.canWrite hb _ 64 (by omega)) rfl) ?_
    refine sxR 0xc8c8 _ hrun (f4'.stk.code hb) (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_subsi 2 2 64 64 rfl rfl rfl rfl) ?_
    by_cases c : 64 < v
    · refine sxR 0xc8cc _ hrun (f4'.stk.code hb) (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_bcond_t (npc := P 0xc8c0) .HI 0xfffffffffffffff4#64 (by
          show ConditionHolds .HI (cmpF (r 2) 64#64) = true
          rw [cond_hi, h2, A_toNat _ (by omega)]
          exact decide_eq_true c) (by decide +kernel)) ?_
      refine ih (v - 64) (by omega) (p + 64) _ _ _ (by omega) (by omega) (by omega) ?_ rfl f4' h4
        h19 h20 h21 h30 h00
      show r 2 - 64#64 = A (v - 64)
      rw [h2]; exact A_sub v 64 (by omega)
    · refine sxR 0xc8cc _ hrun (f4'.stk.code hb) (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_bcond_f (npc := P 0xc8d0) .HI 0xfffffffffffffff4#64 (by
          show ConditionHolds .HI (cmpF (r 2) 64#64) = false
          rw [cond_hi, h2, A_toNat _ (by omega)]
          exact decide_eq_false c) (by decide +kernel)) ?_
      exact hQ _ _ _ _ f4' (by omega) h4 h19 h20 h21 h30 h00

/-! ## `memset` -/

theorem memset_aux {k : St → St} {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    (hev : e.vregs = VRegFile.empty)
    {B T : Nat} {m0 m : Memory} (hb : Base B T m0) (hm : Stk B m0 m) (X o : Nat)
    (w : B + 64 ≤ X ∧ X + 304 ≤ B + 4096) (hX : X % 16 = 0)
    (sp : BitVec 64) (hsp : sp.toNat % 16 = 0) (r : BitVec 5 → BitVec 64) (ps : PState)
    (h0r : r 0 = A X) (h1r : r 1 = A 0) (h2r : r 2 = A 304) (h30 : r 30 = P o)
    (hQ : ∀ r' ps' m', Stk B m0 m' → Out X 304 m m' →
      (∀ c, X ≤ c → c < X + 304 → m'.read8 (A c) = 0#8) →
      r' 19 = r 19 → r' 20 = r 20 → r' 21 = r 21 → r' 0 = r 0 →
      Reach k (mk e r' sp (P o) ps' m') Q) :
    Reach k (mk e r sp (P 0xc800) ps m) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have hfr : B + 4096 ≤ T := hb.fr
  have h0 := hm.code hb
  have z0 : Mz B m0 m X X m := ⟨by omega, hm, fun _ _ _ => rfl, fun c h h' => by omega⟩
  refine sxR 0xc800 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_dup (e := setOs os e) hev h1r rfl) ?_
  refine sxR 0xc804 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 4 0 2 0 (A (X + 304)) rfl rfl rfl (by omega)
      (by
        show r 0 + r 2 <<< 0 = A (X + 304)
        rw [h0r, h2r, BitVec.shiftLeft_zero, A_add_A]) rfl) ?_
  refine sxR 0xc808 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi 2 0x60 false (A 304) 0x60 rfl rfl h2r rfl) ?_
  refine sxR 0xc80c _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0xc880) .HI 0x74 (by decide +kernel) (by decide +kernel)) ?_
  refine sxR 0xc880 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_andi32 1 1 0x000000ff000000ff#64 (A 0) rfl rfl
      (by
        show w32 ((evalLogical .W32 .AND (w32 (r 1)) 0x000000ff000000ff#64 _).1) = A 0
        rw [h1r]
        rfl) rfl) ?_
  have a16 : A X &&& 0xfffffffffffffff0#64 = A X := by
    rw [and16 _ (by omega), show X / 16 * 16 = X by omega]
  refine sxR 0xc884 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_andi 3 0 0xfffffffffffffff0#64 (A X) rfl rfl
      (by show r 0 &&& 0xfffffffffffffff0#64 = A X; rw [h0r, a16]) rfl) ?_
  have f1 := z0.w128 hb (a := X) (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) (X + 16)
    (by omega)
  refine sxR 0xc888 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_strq (e := setOs os e) hev (.Offset (.gpr 0) 0) (A X) hsp
      (am_off _ _ (A X) _ h0r (BitVec.add_zero _)) (hm.canWrite hb _ 16 (by omega)) rfl) ?_
  have c1 := f1.stk.code hb
  refine sxR 0xc88c _ hrun c1 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi 2 0xa0 false (A 304) 0xa0 rfl rfl h2r rfl) ?_
  refine sxR 0xc890 _ hrun c1 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ccmp32 1 .CS (A 0) (by decide +kernel) 0 0 rfl rfl rfl) ?_
  refine sxR 0xc894 _ hrun c1 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_f (npc := P 0xc898) .NE 0x48 (by decide +kernel) (by decide +kernel)) ?_
  refine sxR 0xc898 _ hrun c1 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mrs_dczid 5 rfl rfl) ?_
  refine sxR 0xc89c _ hrun c1 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_andi 5 5 0x1f#64 (A 4) rfl rfl
      (by show A 4 &&& 0x1f#64 = A 4; decide +kernel) rfl) ?_
  refine sxR 0xc8a0 _ hrun c1 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi 5 4 false (A 4) 4 rfl rfl rfl rfl) ?_
  refine sxR 0xc8a4 _ hrun c1 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_f (npc := P 0xc8a8) .NE 0x38 (by decide +kernel) (by decide +kernel)) ?_
  have f2 := f1.w128 hb (a := X + 16) (by omega) (Nat.le_refl _) (by omega) (by omega) (X + 32)
    (by omega)
  refine sxR 0xc8a8 _ hrun c1 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_strq (e := setOs os e) hev (.Offset (.gpr 3) 0x10) (A (X + 16)) hsp
      (am_off _ _ (A X) _ rfl (A_add X 16 (by omega)))
      (f1.stk.canWrite hb _ 16 (by omega)) rfl) ?_
  have c2 := f2.stk.code hb
  have f3 := f2.w128 hb (a := X + 32) (by omega) (Nat.le_refl _) (by omega) (by omega) (X + 48)
    (by omega)
  have f4 := f3.w128 hb (a := X + 48) (by omega) (Nat.le_refl _) (by omega) (by omega) (X + 64)
    (by omega)
  refine sxR 0xc8ac _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stpq (e := setOs os e) hev (.Offset (.gpr 3) 0x20) (A (X + 32)) (A (X + 48)) hsp
      (am_off _ _ (A X) _ rfl (A_add X 32 (by omega)))
      (A_add (X + 32) 16 (by omega))
      (f2.stk.canWrite hb _ 16 (by omega)) (f2.stk.canWrite hb _ 16 (by omega)) rfl) ?_
  have c4 := f4.stk.code hb
  refine sxR 0xc8b0 _ hrun c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_andi 3 3 0xffffffffffffffc0#64 (A (X / 64 * 64)) rfl rfl
      (and64 X (by omega)) rfl) ?_
  refine sxR 0xc8b4 _ hrun c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_sub 2 4 3 0 (A (X + 304 - X / 64 * 64)) rfl rfl rfl (by omega)
      (by
        show A (X + 304) - A (X / 64 * 64) <<< 0 = _
        rw [BitVec.shiftLeft_zero, A_sub _ _ (by omega)]) rfl) ?_
  refine sxR 0xc8b8 _ hrun c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_subi 2 2 0x80 0x80 (A (X + 304 - X / 64 * 64 - 128)) rfl rfl rfl
      (A_sub _ 128 (by omega)) rfl) ?_
  refine sxR 0xc8bc _ hrun c4 (by omega) (by decide +kernel) (by rfl) (fun os => ex_nop rfl) ?_
  have f4' := f4
  rw [show X + 64 = max (X + 64) (X / 64 * 64 + 64) by omega] at f4'
  have f5 : Mz B m0 m X (X / 64 * 64 + 64) _ :=
    ⟨by omega, f4.stk, f4.out, fun c d1 d2 => f4.zero c d1 (by omega)⟩
  refine zva_loop hrun hb X w sp _ (m1 := m) (fun r' ps' m' hi hz hhi g4 g19 g20 g21 g30 g00 => ?_)
    (X + 304 - X / 64 * 64 - 128) (X / 64 * 64) _ _ _ (by omega) (by omega) (by omega) rfl rfl
    f5 rfl rfl rfl rfl rfl rfl
  have c5 := hz.stk.code hb
  have g4' : r' 4 = A (X + 304) := g4
  have g30' : r' 30 = P o := g30.trans h30
  have g1 := hz.w128 hb (a := X + 240) (by omega) hhi (by omega) (by omega) (X + 256) (by omega)
  have g2 := g1.w128 hb (a := X + 256) (by omega) (Nat.le_refl _) (by omega) (by omega) (X + 272)
    (by omega)
  have g3 := g2.w128 hb (a := X + 272) (by omega) (Nat.le_refl _) (by omega) (by omega) (X + 288)
    (by omega)
  have g5 := g3.w128 hb (a := X + 288) (by omega) (Nat.le_refl _) (by omega) (by omega) (X + 304)
    (by omega)
  refine sxR 0xc8d0 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stpq (e := setOs os e) hev (.Offset (.gpr 4) (-64)) (A (X + 240)) (A (X + 256))
      hsp (am_off _ _ (A (X + 304)) _ g4' (A_neg' (X + 304) 64 _ rfl (by omega)))
      (A_add (X + 240) 16 (by omega))
      (hz.stk.canWrite hb _ 16 (by omega)) (hz.stk.canWrite hb _ 16 (by omega)) rfl) ?_
  refine sxR 0xc8d4 _ hrun (g2.stk.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stpq (e := setOs os e) hev (.Offset (.gpr 4) (-32)) (A (X + 272)) (A (X + 288))
      hsp (am_off _ _ (A (X + 304)) _ g4' (A_neg' (X + 304) 32 _ rfl (by omega)))
      (A_add (X + 272) 16 (by omega))
      (g2.stk.canWrite hb _ 16 (by omega)) (g2.stk.canWrite hb _ 16 (by omega)) rfl) ?_
  refine sxR 0xc8d8 _ hrun (g5.stk.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ret 30 rfl g30') ?_
  exact hQ _ _ _ g5.stk g5.out g5.zero g19 g20 g21 g00

end Q770
end

section
-- module Solutions.Q807S.Q770.Start8
/-!
# Startup (q770): `__init_libc` up to the end of the `auxv` scan
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Bytes startup leaves as loaded -/

theorem Keep.out {P : Nat → Prop} {m0 m m' : Memory} {lo n : Nat} (h : Keep P m0 m)
    (o : Out lo n m m') (d : ∀ c, lo ≤ c → c < lo + n → ¬ P c) : Keep P m0 m' := by
  intro a ha p
  rw [o a ha (by
    by_cases h1 : lo ≤ a
    · by_cases h2 : a < lo + n
      · exact absurd p (d a h1 h2)
      · exact Or.inr (by omega)
    · exact Or.inl (by omega))]
  exact h a ha p

theorem Keep.r64 {P : Nat → Prop} {m0 m : Memory} (h : Keep P m0 m) (a : Nat)
    (ha : a + 8 ≤ 2 ^ 64) (d : ∀ c, a ≤ c → c < a + 8 → P c) :
    m.read64 (A a) = m0.read64 (A a) := by
  refine read64_congr _ _ _ (fun j hj => ?_)
  rw [add_A]
  exact h _ (by omega) (d _ (by omega) (by omega))

theorem Keep.r32 {P : Nat → Prop} {m0 m : Memory} (h : Keep P m0 m) (a : Nat)
    (ha : a + 4 ≤ 2 ^ 64) (d : ∀ c, a ≤ c → c < a + 4 → P c) :
    m.read32 (A a) = m0.read32 (A a) := by
  refine read32_congr _ _ _ (fun j hj => ?_)
  rw [add_A]
  exact h _ (by omega) (d _ (by omega) (by omega))

/-! ## The `envp` scan -/

theorem A_ne_zero (n : Nat) (h : n < 2 ^ 64) (h0 : n ≠ 0) : (A n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro hc
  have := congrArg BitVec.toNat hc
  rw [A_toNat _ h] at this
  exact h0 this

theorem extend_uxtx3 (j : Nat) : extendVal .W64 (A j) .UXTX 3 = A (8 * j) := by
  have e : extendVal .W64 (A j) .UXTX 3 = (A j) <<< 3 := by
    show (((A j).truncate 64).setWidth 64) <<< 3 = _
    simp
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [A, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem envp_loop {k : St → St} {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    {B T : Nat} {m0 m : Memory} (hb : Base B T m0) (hm : OK B m0 m) (E ne : Nat)
    (hE : 0x2000000 ≤ E) (hBE : B + 4096 ≤ E) (hET : E + 8 * ne + 8 ≤ T)
    (ev : Nat → Nat) (hev : ∀ j, j < ne → m.read64 (A (E + 8 * j)) = A (ev j) ∧ ev j ≠ 0 ∧
      ev j < 2 ^ 64)
    (hend : m.read64 (A (E + 8 * ne)) = A 0)
    (sp : BitVec 64) (hsp : sp.toNat % 16 = 0) (r0 : BitVec 5 → BitVec 64)
    (hQ : ∀ r' ps', r' 2 = A (ne + 1) → r' 19 = A E → r' 4 = r0 4 → r' 20 = r0 20 →
      Reach k (mk e r' sp (P 0x9ba8) ps' m) Q) :
    ∀ (d j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), j + d = ne → r 2 = A j →
      r 19 = A E → r 4 = r0 4 → r 20 = r0 20 → Reach k (mk e r sp (P 0x9b9c) ps m) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have h0 := hm.code hb
  intro d
  induction d with
  | zero =>
    intro j r ps hj h2 h19 h4 h20
    have hj' : j = ne := by omega
    subst hj'
    refine sxR 0x9b9c _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_ldr .W64 .X64 3 (.RegOffset (.gpr 19) (.gpr 2) .UXTX 3) (A (E + 8 * j)) (A 0)
        (A 0) hsp
        (am_reg 19 2 3 (A E) (A (8 * j)) _ rfl rfl h19 (by rw [h2]; exact extend_uxtx3 j)
          (A_add_A _ _))
        (hm.canRead hb _ 8 (by omega)) hend rfl rfl rfl) ?_
    refine sxR 0x9ba0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_addi 2 (.gpr 2) 1 (A j) 1 (A (j + 1)) rfl h2 rfl (A_add j 1 (by omega))
        rfl) ?_
    refine sxR 0x9ba4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_cbz_f (npc := P 0x9ba8) true 3 0xfffffffffffffff8#64 rfl rfl
        (by decide +kernel)) ?_
    exact hQ _ _ rfl h19 h4 h20
  | succ d ih =>
    intro j r ps hj h2 h19 h4 h20
    obtain ⟨v1, v2, v3⟩ := hev j (by omega)
    refine sxR 0x9b9c _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_ldr .W64 .X64 3 (.RegOffset (.gpr 19) (.gpr 2) .UXTX 3) (A (E + 8 * j))
        (A (ev j)) (A (ev j)) hsp
        (am_reg 19 2 3 (A E) (A (8 * j)) _ rfl rfl h19 (by rw [h2]; exact extend_uxtx3 j)
          (A_add_A _ _))
        (hm.canRead hb _ 8 (by omega)) v1 rfl rfl rfl) ?_
    refine sxR 0x9ba0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_addi 2 (.gpr 2) 1 (A j) 1 (A (j + 1)) rfl h2 rfl (A_add j 1 (by omega))
        rfl) ?_
    refine sxR 0x9ba4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_cbz_t (npc := P 0x9b9c) true 3 0xfffffffffffffff8#64 rfl
        (by show (A (ev j) == 0#64) = false; exact A_ne_zero _ v3 v2)
        (by decide +kernel)) ?_
    exact ih (j + 1) _ _ (by omega) rfl h19 h4 h20

/-! ## The `auxv` scan -/

theorem auxv_loop {k : St → St} {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    {B T : Nat} {m0 m1 : Memory} (hb : Base B T m0) (hm : OK B m0 m1) (X : Nat)
    (hX : B ≤ X ∧ X + 304 ≤ B + 4096) (sp : BitVec 64) (hsp : sp.toNat % 16 = 0)
    (r0 : BitVec 5 → BitVec 64) (AE : Nat) (F : Nat → Nat)
    (hQ : ∀ r' ps' m', OK B m0 m' → Out X 304 m1 m' →
      (∀ j, j < 38 → m'.read64 (A (X + 8 * j)) = A (F j)) →
      r' 21 = r0 21 → r' 20 = r0 20 → r' 4 = r0 4 →
      Reach k (mk e r' sp (P 0x9be0) ps' m') Q) :
    ∀ (l : List (Nat × Nat)) (a : Nat) (f : Nat → Nat) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory), B + 4096 ≤ a → a + 16 * l.length + 8 = AE → AE ≤ T →
      (∀ t (h : t < l.length), m1.read64 (A (a + 16 * t)) = A (l[t]).1 ∧
        m1.read64 (A (a + 16 * t + 8)) = A (l[t]).2 ∧ (l[t]).1 ≠ 0 ∧ (l[t]).1 < 2 ^ 64) →
      m1.read64 (A (a + 16 * l.length)) = A 0 → auxF f l = F → r 0 = A a → r 4 = A X →
      r 21 = r0 21 → r 20 = r0 20 → r 4 = r0 4 → OK B m0 m → Out X 304 m1 m →
      (∀ j, j < 38 → m.read64 (A (X + 8 * j)) = A (f j)) →
      Reach k (mk e r sp (P 0x9bc4) ps m) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  intro l
  induction l with
  | nil =>
    intro a f r ps m ha hlen hAE hl hend hF h0r h4r h21 h20 h4 hok hout haux
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hlen hend
    have h0 := hok.code hb
    have rd0 : m.read64 (A a) = A 0 := by
      rw [hout.r64 (by omega) (by omega)]; exact hend
    refine sxR 0x9bc4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_ldr .W64 .X64 19 (.Offset (.gpr 0) 0) (A a) (A 0) (A 0) hsp
        (am_off _ _ (A a) _ h0r (BitVec.add_zero _))
        (hok.canRead hb _ 8 (by omega)) rd0 rfl rfl rfl) ?_
    refine sxR 0x9bc8 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_cbz_t (npc := P 0x9be0) false 19 0x18 rfl
        (by show (A 0 == 0#64) = true; decide +kernel) (by decide +kernel)) ?_
    exact hQ _ _ _ hok hout (by rw [← hF]; exact haux) h21 h20 h4
  | cons p l ih =>
    intro a f r ps m ha hlen hAE hl hend hF h0r h4r h21 h20 h4 hok hout haux
    obtain ⟨t, v⟩ := p
    have hl0 := hl 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at hl0
    obtain ⟨q1, q2, q3, q4⟩ := hl0
    simp only [List.length_cons] at hlen hend
    have h0 := hok.code hb
    have rd0 : m.read64 (A a) = A t := by
      rw [hout.r64 (by omega) (by omega)]; exact q1
    have rest : ∀ i (h : i < l.length), m1.read64 (A (a + 16 + 16 * i)) = A (l[i]).1 ∧
        m1.read64 (A (a + 16 + 16 * i + 8)) = A (l[i]).2 ∧ (l[i]).1 ≠ 0 ∧ (l[i]).1 < 2 ^ 64 := by
      intro i hi
      have := hl (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rwa [show a + 16 * (i + 1) = a + 16 + 16 * i by omega] at this
    have hend' : m1.read64 (A (a + 16 + 16 * l.length)) = A 0 := by
      rwa [show a + 16 + 16 * l.length = a + 16 * (l.length + 1) by omega]
    refine sxR 0x9bc4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_ldr .W64 .X64 19 (.Offset (.gpr 0) 0) (A a) (A t) (A t) hsp
        (am_off _ _ (A a) _ h0r (BitVec.add_zero _))
        (hok.canRead hb _ 8 (by omega)) rd0 rfl rfl rfl) ?_
    refine sxR 0x9bc8 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_cbz_f (npc := P 0x9bcc) false 19 0x18 rfl
        (by show (A t == 0#64) = false; exact A_ne_zero _ q4 q3) (by decide +kernel)) ?_
    refine sxR 0x9bcc _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_cmpi 19 0x25 false (A t) 0x25 rfl rfl rfl rfl) ?_
    have cond : ConditionHolds .HI (cmpF (A t) 0x25#64) = decide (37 < t) := by
      rw [cond_hi, A_toNat _ q4]; rfl
    by_cases c : 37 < t
    · refine sxR 0x9bd0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_bcond_t (npc := P 0x9bc0) .HI 0xfffffffffffffff0#64
          (cond.trans (decide_eq_true c)) (by decide +kernel)) ?_
      refine sxR 0x9bc0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_addi 0 (.gpr 0) 0x10 (A a) 0x10 (A (a + 16)) rfl h0r rfl
          (A_add a 16 (by omega)) rfl) ?_
      refine ih (a + 16) (fun j => if j = t then v else f j) _ _ _ (by omega) (by omega) hAE rest
        hend' hF rfl h4r h21 h20 h4 hok hout (fun j hj => ?_)
      rw [haux j hj, if_neg (by omega)]
    · refine sxR 0x9bd0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_bcond_f (npc := P 0x9bd4) .HI 0xfffffffffffffff0#64
          (cond.trans (decide_eq_false c)) (by decide +kernel)) ?_
      have rd1 : m.read64 (A (a + 8)) = A v := by
        rw [hout.r64 (by omega) (by omega)]; exact q2
      refine sxR 0x9bd4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_ldr .W64 .X64 1 (.Offset (.gpr 0) 8) (A (a + 8)) (A v) (A v) hsp
          (am_off _ _ (A a) _ h0r (A_add a 8 (by omega)))
          (hok.canRead hb _ 8 (by omega)) rd1 rfl rfl rfl) ?_
      have hok' := hok.w64 hb (X + 8 * t) (A v) (Or.inl (by omega))
      refine sxR 0x9bd8 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_str .X64 1 (.RegOffset (.gpr 4) (.gpr 19) .UXTX 3) (A (X + 8 * t)) (A v) hsp
          (am_reg 4 19 3 (A X) (A (8 * t)) _ rfl rfl h4r (extend_uxtx3 t) (A_add_A _ _))
          (hok.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
      simp only [wsX]
      have h0' := hok'.code hb
      refine sxR 0x9bdc _ hrun h0' (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_b (npc := P 0x9bc0) 0xffffffffffffffe4#64 (by decide +kernel)) ?_
      refine sxR 0x9bc0 _ hrun h0' (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_addi 0 (.gpr 0) 0x10 (A a) 0x10 (A (a + 16)) rfl h0r rfl
          (A_add a 16 (by omega)) rfl) ?_
      refine ih (a + 16) (fun j => if j = t then v else f j) _ _ _ (by omega) (by omega) hAE rest
        hend' hF rfl h4r h21 h20 h4 hok' ?_ (fun j hj => ?_)
      · exact hout.trans (out64 m (X + 8 * t) (A v) (by omega)) (Nat.le_refl _) (Nat.le_refl _)
          (by omega) (by omega)
      by_cases d : j = t
      · subst d
        rw [if_pos rfl]
        exact r64_64_same _ _ _
      · rw [if_neg d, r64_64 m (X + 8 * j) (X + 8 * t) (A v) (by omega) (by omega) (by omega)]
        exact haux j hj

/-! ## From `__init_libc`'s entry to the end of the `auxv` scan -/

theorem Saved.out {C S n lo len : Nat} {m m' : Memory} (h : Saved C S n m) (o : Out lo len m m')
    (hC : C + 40 ≤ 2 ^ 64) (d : C + 40 ≤ lo ∨ lo + len ≤ C) : Saved C S n m' :=
  ⟨by rw [o.r64 (by omega) (by omega)]; exact h.lr,
   by rw [o.r64 (by omega) (by omega)]; exact h.x19,
   by rw [o.r64 (by omega) (by omega)]; exact h.x20,
   by rw [o.r64 (by omega) (by omega)]; exact h.x21⟩

theorem s2 {k : St → St} {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    (hev : e.vregs = VRegFile.empty) {B T : Nat} {m0 m : Memory} (hb : Base B T m0)
    (hm : Stk B m0 m) (S n a0 ne : Nat) (hS : S = B + 4096) (hS16 : S % 16 = 0)
    (hn : n < 2 ^ 31) (g40 : m0.read64 (A 0x100fe40) = A 0x1011080)
    (ev : Nat → Nat) (henv : ∀ j, j < ne → m0.read64 (A (S + 16 + 8 * n + 8 * j)) = A (ev j) ∧
      ev j ≠ 0 ∧ ev j < 2 ^ 64)
    (hend : m0.read64 (A (S + 16 + 8 * n + 8 * ne)) = A 0)
    (l : List (Nat × Nat)) (AV : Nat) (hAV : AV = S + 16 + 8 * n + 8 * ne + 8)
    (hlT : AV + 16 * l.length + 8 ≤ T)
    (haux : ∀ t (h : t < l.length), m0.read64 (A (AV + 16 * t)) = A (l[t]).1 ∧
      m0.read64 (A (AV + 16 * t + 8)) = A (l[t]).2 ∧ (l[t]).1 ≠ 0 ∧ (l[t]).1 < 2 ^ 64)
    (hauxe : m0.read64 (A (AV + 16 * l.length)) = A 0)
    (r : BitVec 5 → BitVec 64) (ps : PState) (h0r : r 0 = A (S + 16 + 8 * n)) (h1r : r 1 = A a0)
    (h19 : r 19 = A (S + 8)) (h20 : r 20 = A n) (h21 : r 21 = P 0x704) (h30 : r 30 = P 0x9ddc)
    (hQ : ∀ r' ps' m', AfterAux B (S - 448) S n a0 m0 AV (auxF (fun _ => 0) l) m' →
      r' 20 = A a0 → r' 21 = A 0x1010000 → r' 4 = A (S - 352) →
      Reach k (mk e r' (A (S - 448)) (P 0x9be0) ps' m') Q) :
    Reach k (mk e r (A (S - 48)) (P 0x9b5c) ps m) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have hlo : 2 ^ 38 ≤ B := hb.lo
  have hfr : B + 4096 ≤ T := hb.fr
  have sa : (A (S - 48)).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  have sb : (A (S - 448)).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  have h0 := hm.code hb
  have f1 := hm.w64 hb (S - 448) (r 29) (by omega)
  have f2 := f1.w64 hb (S - 440) (P 0x9ddc) (by omega)
  refine sxR 0x9b5c _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp_pre 29 30 (-400) (A (S - 448)) (A (S - 440)) (r 29) (P 0x9ddc) sa
      ((A_neg' (S - 48) 400 _ rfl (by omega)).trans
        (by rw [show S - 48 - 400 = S - 448 by omega]))
      (by rw [show S - 440 = S - 448 + 8 by omega]; exact A_add (S - 448) 8 (by omega))
      (hm.canWrite hb _ 8 (by omega)) (hm.canWrite hb _ 8 (by omega)) rfl h30 rfl rfl rfl) ?_
  have c2 := f2.code hb
  refine sxR 0x9b60 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 2 0x130 0 304 rfl (by decide) rfl) ?_
  refine sxR 0x9b64 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 4 .sp 0x60 (A (S - 448)) 0x60 (A (S - 352)) rfl rfl rfl
      (by rw [show S - 352 = S - 448 + 96 by omega]; exact A_add (S - 448) 96 (by omega)) rfl) ?_
  refine sxR 0x9b68 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 29 .sp 0 (A (S - 448)) 0 (A (S - 448)) rfl rfl rfl (BitVec.add_zero _) rfl) ?_
  have f3 := (f2.w64 hb (S - 432) (A (S + 8)) (by omega)).w64 hb (S - 424) (A n) (by omega)
  refine sxR 0x9b6c _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 19 20 (.Offset .sp 16) (A (S - 432)) (A (S - 424)) (A (S + 8)) (A n) sb
      (am_off _ _ (A (S - 448)) _ rfl (by
        rw [show S - 432 = S - 448 + 16 by omega]; exact A_add (S - 448) 16 (by omega)))
      (by rw [show S - 424 = S - 432 + 8 by omega]; exact A_add (S - 432) 8 (by omega))
      (f2.canWrite hb _ 8 (by omega)) (f2.canWrite hb _ 8 (by omega)) h19 h20 rfl rfl rfl) ?_
  have c3 := f3.code hb
  refine sxR 0x9b70 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 19 0 (A (S + 16 + 8 * n)) rfl rfl h0r rfl) ?_
  refine sxR 0x9b74 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 20 1 (A a0) rfl rfl h1r rfl) ?_
  refine sxR 0x9b78 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 0 4 (A (S - 352)) rfl rfl rfl rfl) ?_
  refine sxR 0x9b7c _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz32 1 0 0 0 rfl (by decide) rfl) ?_
  have f4 := f3.w64 hb (S - 416) (P 0x704) (by omega)
  refine sxR 0x9b80 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 21 (.Offset .sp 32) (A (S - 416)) (P 0x704) sb
      (am_off _ _ (A (S - 448)) _ rfl (by
        rw [show S - 416 = S - 448 + 32 by omega]; exact A_add (S - 448) 32 (by omega)))
      (f3.canWrite hb _ 8 (by omega)) h21 rfl rfl) ?_
  simp only [wsX]
  have c4 := f4.code hb
  refine sxR 0x9b84 _ hrun c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bl (npc := P 0xc800) 0x2c7c (P 0x9b88) (by decide +kernel) (by decide +kernel)) ?_
  have saved : Saved (S - 448) S n (((((m.write64 (A (S - 448)) (r 29)).write64 (A (S - 440))
      (P 0x9ddc)).write64 (A (S - 432)) (A (S + 8))).write64 (A (S - 424)) (A n)).write64
      (A (S - 416)) (P 0x704)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals simp (disch := omega) only [show S - 448 + 8 = S - 440 by omega,
      show S - 448 + 16 = S - 432 by omega, show S - 448 + 24 = S - 424 by omega,
      show S - 448 + 32 = S - 416 by omega, r64_64, r64_64_same]
  refine memset_aux hrun hev hb f4 (S - 352) 0x9b88 (by omega) (by omega) _ sb _ _ rfl rfl rfl
    rfl (fun r' ps' m5 hm5 hout hz g19 g20 g21 g00 => ?_)
  have saved5 := saved.out hout (by omega) (by omega)
  have c5 := hm5.code hb
  have k5 : Keep (Unt B) m0 m5 :=
    fun a ha p => hm5.out a ha (by unfold Unt at p; omega)
  have g19' : r' 19 = A (S + 16 + 8 * n) := g19
  have g20' : r' 20 = A a0 := g20
  have g00' : r' 0 = A (S - 352) := g00
  refine sxR 0x9b88 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 4 0 (A (S - 352)) rfl rfl g00' rfl) ?_
  refine sxR 0x9b8c _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 0 0x5000 0x100f000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9b90 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 2 0 0 0 rfl (by decide) rfl) ?_
  have g40' : m5.read64 (A 0x100fe40) = A 0x1011080 := by
    rw [hm5.r64 _ (by omega) (by omega)]; exact g40
  refine sxR 0x9b94 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 0 (.Offset (.gpr 0) 0xe40) (A 0x100fe40) (A 0x1011080)
      (A 0x1011080) sb (am_off _ _ (A 0x100f000) _ rfl rfl)
      (hm5.canRead hb _ 8 (by omega)) g40' rfl rfl rfl) ?_
  have o6 := hm5.ok.w64 hb 0x1011080 (A (S + 16 + 8 * n)) (by unfold Wr; omega)
  refine sxR 0x9b98 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 19 (.Offset (.gpr 0) 0) (A 0x1011080) (A (S + 16 + 8 * n)) sb
      (am_off _ _ (A 0x1011080) _ rfl (BitVec.add_zero _))
      (hm5.canWrite hb _ 8 (by omega)) g19' rfl rfl) ?_
  simp only [wsX]
  have w6 := out64 m5 0x1011080 (A (S + 16 + 8 * n)) (by omega)
  have k6 := k5.out w6 (fun c h1 h2 p => by unfold Unt at p; omega)
  have saved6 := saved5.out w6 (by omega) (by omega)
  have st6 : ∀ a, a + 8 ≤ 2 ^ 64 → B + 4096 ≤ a → (m5.write64 (A 0x1011080)
      (A (S + 16 + 8 * n))).read64 (A a) = m0.read64 (A a) := fun a ha hd => by
    rw [w6.r64 ha (by omega), hm5.r64 a ha (by omega)]
  refine envp_loop hrun hb o6 (S + 16 + 8 * n) ne (by omega) (by omega) (by omega) ev
    (fun j hj => ?_) ?_ _ sb _ (fun r'' ps'' q2 q19 q4 q20' => ?_) ne 0 _ _ (by omega) rfl g19' rfl rfl
  · obtain ⟨a1, a2, a3⟩ := henv j hj
    exact ⟨by rw [st6 _ (by omega) (by omega)]; exact a1, a2, a3⟩
  · rw [st6 _ (by omega) (by omega)]; exact hend
  have c6 := o6.code hb
  refine sxR 0x9ba8 _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 21 0x6000 0x1010000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9bac _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 1 (.gpr 21) 0xf78 (A 0x1010000) 0xf78 (A 0x1010f78) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9bb0 _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 2 19 2 3 (A AV) rfl rfl rfl (by omega)
      (by
        show r'' 19 + r'' 2 <<< 3 = A AV
        rw [q19, q2, show A (ne + 1) <<< 3 = A (8 * (ne + 1)) from by
          apply BitVec.eq_of_toNat_eq
          simp only [A, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
          omega, A_add_A, show S + 16 + 8 * n + 8 * (ne + 1) = AV by omega]) rfl) ?_
  refine sxR 0x9bb4 _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 0 2 (A AV) rfl rfl rfl rfl) ?_
  have o7 := o6.w64 hb 0x1010f80 (A AV) (by unfold Wr; omega)
  refine sxR 0x9bb8 _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 2 (.Offset (.gpr 1) 8) (A 0x1010f80) (A AV) sb
      (am_off _ _ (A 0x1010f78) _ rfl rfl)
      (o6.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have w7 := out64 (m5.write64 (A 0x1011080) (A (S + 16 + 8 * n))) 0x1010f80 (A AV) (by omega)
  have k7 := k6.out w7 (fun c h1 h2 p => by unfold Unt at p; omega)
  have saved7 := saved6.out w7 (by omega) (by omega)
  have c7 := o7.code hb
  refine sxR 0x9bbc _ hrun c7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_b (npc := P 0x9bc4) 8 (by decide +kernel)) ?_
  have st7 : ∀ a, a + 8 ≤ 2 ^ 64 → B + 4096 ≤ a → (((m5.write64 (A 0x1011080)
      (A (S + 16 + 8 * n))).write64 (A 0x1010f80) (A AV))).read64 (A a) = m0.read64 (A a) :=
    fun a ha hd => by rw [w7.r64 ha (by omega), st6 a ha hd]
  refine auxv_loop hrun hb o7 (S - 352) (by omega) _ sb _ (AV + 16 * l.length + 8) (auxF (fun _ => 0) l)
    (fun r8 ps8 m8 o8 w8 hx q21 q20 q4' => ?_) l AV (fun _ => 0) _ _ _ (by omega) (by omega) hlT
    (fun t ht => ?_) ?_ rfl rfl ?_ rfl rfl rfl o7 (fun _ _ _ => rfl) (fun j hj => ?_)
  · refine hQ _ _ _ ⟨o8, k7.out w8 (fun c h1 h2 p => by unfold Unt at p; omega),
      saved7.out w8 (by omega) (by omega), ?_, fun j hj => ?_⟩ ?_ ?_ ?_
    · rw [w8.r64 (by omega) (by omega)]; exact r64_64_same _ _ _
    · rw [show S - 448 + 96 + 8 * j = S - 352 + 8 * j by omega]; exact hx j hj
    · exact q20.trans (q20'.trans g20')
    · exact q21
    · exact q4'.trans q4
  · obtain ⟨a1, a2, a3, a4⟩ := haux t ht
    exact ⟨by rw [st7 _ (by omega) (by omega)]; exact a1,
      by rw [st7 _ (by omega) (by omega)]; exact a2, a3, a4⟩
  · rw [st7 _ (by omega) (by omega)]; exact hauxe
  · exact q4
  · rw [r64_64 _ _ _ _ (by omega) (by omega) (by omega),
      r64_64 _ _ _ _ (by omega) (by omega) (by omega)]
    refine read64_bytes _ _ _ (fun i hi => ?_)
    rw [hz _ (by omega) (by omega)]
    simp [A]

end Q770
end

section
-- module Solutions.Q807S.Q770.Start9
/-!
# Startup (q770): `libc` fields and `__progname`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

theorem byte_cbz : ∀ b : BitVec 8, (w32 (w32 (b.zeroExtend 64)) == 0#64) = (b == 0#8) := by
  decide +kernel

theorem byte_ne : ∀ b : BitVec 8,
    ConditionHolds .NE (cmpF32 (w32 (w32 (b.zeroExtend 64))) 0x2f#64) = !(b == 0x2f#8) := by
  decide +kernel

/-- The `argv[0]` scan: it only writes `__progname`. -/
theorem prog_loop {k : St → St} {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    {B T : Nat} {m0 m1 : Memory} (hb : Base B T m0) (a0 len : Nat)
    (ha0 : B + 4096 ≤ a0) (haT : a0 + len + 1 ≤ T) (hz : m1.read8 (A (a0 + len)) = 0#8)
    (sp : BitVec 64) (hsp : sp.toNat % 16 = 0) (r0 : BitVec 5 → BitVec 64)
    (hQ : ∀ r' ps' m', OK B m0 m' → Out 0x1011208 8 m1 m' → r' 4 = r0 4 →
      Reach k (mk e r' sp (P 0x9c60) ps' m') Q) :
    ∀ (d p : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory), p + d = len →
      r 0 = A (a0 + p + 1) → r 2 = A 0x1011208 → r 4 = r0 4 → OK B m0 m →
      Out 0x1011208 8 m1 m → Reach k (mk e r sp (P 0x9c48) ps m) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have hlo : 2 ^ 38 ≤ B := hb.lo
  intro d
  induction d with
  | zero =>
    intro p r ps m hp h00 h2 h4 hok hout
    have hp' : p = len := by omega
    subst hp'
    have h0 := hok.code hb
    have rd : m.read8 (A (a0 + p)) = 0#8 := by
      rw [hout.r8 (by omega) (by omega)]; exact hz
    refine sxR 0x9c48 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_ldr .W32 .B8 1 (.UnscaledOffset (.gpr 0) (-1)) (A (a0 + p))
        ((0#8).zeroExtend 64) (w32 ((0#8).zeroExtend 64)) hsp
        (am_uns _ _ (A (a0 + p + 1)) _ h00 (A_neg' (a0 + p + 1) 1 _ rfl (by omega)))
        (hok.canRead hb _ 1 (by omega))
        (by show (m.read8 (A (a0 + p))).zeroExtend 64 = _; rw [rd]) rfl rfl rfl) ?_
    refine sxR 0x9c4c _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_cbz32_t (npc := P 0x9c60) 1 0x14 rfl
        ((byte_cbz 0#8).trans rfl) (by decide +kernel)) ?_
    exact hQ _ _ _ hok hout h4
  | succ d ih =>
    intro p r ps m hp h00 h2 h4 hok hout
    have h0 := hok.code hb
    obtain ⟨b, rd⟩ : ∃ b, m.read8 (A (a0 + p)) = b := ⟨_, rfl⟩
    refine sxR 0x9c48 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_ldr .W32 .B8 1 (.UnscaledOffset (.gpr 0) (-1)) (A (a0 + p))
        (b.zeroExtend 64) (w32 (b.zeroExtend 64)) hsp
        (am_uns _ _ (A (a0 + p + 1)) _ h00 (A_neg' (a0 + p + 1) 1 _ rfl (by omega)))
        (hok.canRead hb _ 1 (by omega))
        (by show (m.read8 (A (a0 + p))).zeroExtend 64 = _; rw [rd]) rfl rfl rfl) ?_
    by_cases c : b = 0#8
    · refine sxR 0x9c4c _ hrun h0 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_cbz32_t (npc := P 0x9c60) 1 0x14 rfl
          ((byte_cbz b).trans (by rw [c]; rfl)) (by decide +kernel)) ?_
      exact hQ _ _ _ hok hout h4
    refine sxR 0x9c4c _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_cbz32_f (npc := P 0x9c50) 1 0x14 rfl
        ((byte_cbz b).trans (beq_eq_false_iff_ne.2 c)) (by decide +kernel)) ?_
    refine sxR 0x9c50 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_cmpi32 1 0x2f (w32 (w32 (b.zeroExtend 64))) 0x2f rfl rfl rfl rfl) ?_
    by_cases s : b = 0x2f#8
    · refine sxR 0x9c54 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_bcond_f (npc := P 0x9c58) .NE 0xfffffffffffffff0#64
          ((byte_ne b).trans (by rw [s]; rfl)) (by decide +kernel)) ?_
      have hok' := hok.w64 hb 0x1011208 (A (a0 + p + 1)) (by unfold Wr; omega)
      refine sxR 0x9c58 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_str .X64 0 (.Offset (.gpr 2) 0) (A 0x1011208) (A (a0 + p + 1)) hsp
          (am_off _ _ (A 0x1011208) _ h2 (BitVec.add_zero _))
          (hok.canWrite hb _ 8 (by omega)) h00 rfl rfl) ?_
      simp only [wsX]
      have h0' := hok'.code hb
      refine sxR 0x9c5c _ hrun h0' (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_b (npc := P 0x9c44) 0xffffffffffffffe8#64 (by decide +kernel)) ?_
      refine sxR 0x9c44 _ hrun h0' (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_addi 0 (.gpr 0) 1 (A (a0 + p + 1)) 1 (A (a0 + p + 1 + 1)) rfl h00 rfl
          (A_add _ 1 (by omega)) rfl) ?_
      exact ih (p + 1) _ _ _ (by omega)
        (show A (a0 + p + 1 + 1) = A (a0 + (p + 1) + 1) from by
          rw [show a0 + p + 1 + 1 = a0 + (p + 1) + 1 by omega]) h2 h4 hok'
        (hout.trans (out64 m 0x1011208 (A (a0 + p + 1)) (by omega)) (Nat.le_refl _)
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
    · refine sxR 0x9c54 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_bcond_t (npc := P 0x9c44) .NE 0xfffffffffffffff0#64
          ((byte_ne b).trans (by rw [beq_eq_false_iff_ne.2 s]; rfl)) (by decide +kernel)) ?_
      refine sxR 0x9c44 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_addi 0 (.gpr 0) 1 (A (a0 + p + 1)) 1 (A (a0 + p + 1 + 1)) rfl h00 rfl
          (A_add _ 1 (by omega)) rfl) ?_
      exact ih (p + 1) _ _ _ (by omega)
        (show A (a0 + p + 1 + 1) = A (a0 + (p + 1) + 1) from by
          rw [show a0 + p + 1 + 1 = a0 + (p + 1) + 1 by omega]) h2 h4 hok hout

theorem s4 {k : St → St} {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    {B T : Nat} {m0 m : Memory} (hb : Base B T m0) (hg : Got m0) (S n a0 len AV : Nat)
    (F : Nat → Nat) (hS : S = B + 4096) (hS16 : S % 16 = 0) (h6 : F 6 = 4096)
    (ha0 : B + 4096 ≤ a0) (haT : a0 + len + 1 ≤ T) (hz : m0.read8 (A (a0 + len)) = 0#8)
    (hm : AfterAux B (S - 448) S n a0 m0 AV F m)
    (r : BitVec 5 → BitVec 64) (ps : PState) (h20 : r 20 = A a0) (h21 : r 21 = A 0x1010000)
    (h4 : r 4 = A (S - 352))
    (hQ : ∀ r' ps' m', AfterAux B (S - 448) S n a0 m0 AV F m' → m'.read64 (A 0x1010fa8) = A 4096 →
      r' 0 = A (S - 352) → r' 30 = P 0x9c68 → Reach k (mk e r' (A (S - 448)) (P 0x9f40) ps' m') Q) :
    Reach k (mk e r (A (S - 448)) (P 0x9be0) ps m) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have hlo : 2 ^ 38 ≤ B := hb.lo
  have hfr : B + 4096 ≤ T := hb.fr
  have sb : (A (S - 448)).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  have h0 := hm.ok.code hb
  have stkrd : ∀ j o, j < 38 → o = 96 + 8 * j →
      m.read64 (A (S - 448 + o)) = A (F j) := fun j o hj ho => by
    rw [ho, show S - 448 + (96 + 8 * j) = S - 448 + 96 + 8 * j by omega]; exact hm.aux j hj
  refine sxR 0x9be0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 1 0x6000 0x1010000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9be4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 0 (.Offset .sp 0x160) (A (S - 448 + 352)) (A (F 32)) (A (F 32)) sb
      (am_off _ _ (A (S - 448)) _ rfl (A_add (S - 448) 352 (by omega)))
      (hm.ok.canRead hb _ 8 (by omega)) (stkrd 32 352 (by omega) rfl) rfl rfl rfl) ?_
  refine sxR 0x9be8 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 2 (.Offset .sp 0xe0) (A (S - 448 + 224)) (A (F 16)) (A (F 16)) sb
      (am_off _ _ (A (S - 448)) _ rfl (A_add (S - 448) 224 (by omega)))
      (hm.ok.canRead hb _ 8 (by omega)) (stkrd 16 224 (by omega) rfl) rfl rfl rfl) ?_
  have o1 := hm.ok.w64 hb 0x1010ff8 (A (F 16)) (by unfold Wr; omega)
  refine sxR 0x9bec _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 2 (.Offset (.gpr 1) 0xff8) (A 0x1010ff8) (A (F 16)) sb
      (am_off _ _ (A 0x1010000) _ rfl rfl) (hm.ok.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have w1 := out64 m 0x1010ff8 (A (F 16)) (by omega)
  -- the optional `__sysinfo` store
  have key : ∀ (r1 : BitVec 5 → BitVec 64) (ps1 : PState) (m1 : Memory),
      OK B m0 m1 → Out 0x1010fe8 24 m m1 → r1 20 = A a0 → r1 21 = A 0x1010000 →
      r1 4 = A (S - 352) → Reach k (mk e r1 (A (S - 448)) (P 0x9bfc) ps1 m1) Q := by
    intro r1 ps1 m1 ok1 out1 q20 q21 q4
    have c1 := ok1.code hb
    refine sxR 0x9bfc _ hrun c1 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_addi 0 (.gpr 21) 0xf78 (A 0x1010000) 0xf78 (A 0x1010f78) rfl q21 rfl rfl rfl) ?_
    have rd6 : m1.read64 (A (S - 448 + 144)) = A (F 6) := by
      rw [out1.r64 (by omega) (by omega)]; exact stkrd 6 144 (by omega) rfl
    refine sxR 0x9c00 _ hrun c1 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_ldr .W64 .X64 1 (.Offset .sp 0x90) (A (S - 448 + 144)) (A (F 6)) (A (F 6)) sb
        (am_off _ _ (A (S - 448)) _ rfl (A_add (S - 448) 144 (by omega)))
        (ok1.canRead hb _ 8 (by omega)) rd6 rfl rfl rfl) ?_
    have o2 := ok1.w64 hb 0x1010fa8 (A (F 6)) (by unfold Wr; omega)
    refine sxR 0x9c04 _ hrun c1 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_str .X64 1 (.Offset (.gpr 0) 0x30) (A 0x1010fa8) (A (F 6)) sb
        (am_off _ _ (A 0x1010f78) _ rfl rfl) (ok1.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
    simp only [wsX]
    have c2 := o2.code hb
    have a0nz : (A a0 == 0#64) = false := A_ne_zero _ (by omega) (by omega)
    refine sxR 0x9c08 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_cbz_f (npc := P 0x9c0c) false 20 0x28 rfl
        (by show (r1 20 == 0#64) = false; rw [q20]; exact a0nz) (by decide +kernel)) ?_
    refine sxR 0x9c0c _ hrun c2 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_adr true 2 0x5000 0x100f000 rfl (by decide +kernel) rfl) ?_
    refine sxR 0x9c10 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_adr true 1 0x5000 0x100f000 rfl (by decide +kernel) rfl) ?_
    refine sxR 0x9c14 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_addi 0 (.gpr 20) 1 (A a0) 1 (A (a0 + 0 + 1)) rfl q20 rfl
        (A_add a0 1 (by omega)) rfl) ?_
    have gl : ∀ a, 0x100f000 ≤ a → a + 8 ≤ 0x1010000 →
        (m1.write64 (A 0x1010fa8) (A (F 6))).read64 (A a) = m0.read64 (A a) := fun a h1 h2 => by
      rw [r64_64 _ _ _ _ (by omega) (by omega) (by omega), out1.r64 (by omega) (by omega),
        hm.keep.r64 a (by omega) (fun c d1 d2 => by unfold Unt; omega)]
    refine sxR 0x9c18 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_ldr .W64 .X64 2 (.Offset (.gpr 2) 0xe48) (A 0x100fe48) (A 0x1011210)
        (A 0x1011210) sb (am_off _ _ (A 0x100f000) _ rfl rfl) (o2.canRead hb _ 8 (by omega))
        (by show Mem.read64 _ (A 0x100fe48) = _
            rw [gl _ (by omega) (by omega)]; exact hg.progFull) rfl rfl rfl) ?_
    refine sxR 0x9c1c _ hrun c2 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_ldr .W64 .X64 1 (.Offset (.gpr 1) 0xe50) (A 0x100fe50) (A 0x1011208)
        (A 0x1011208) sb (am_off _ _ (A 0x100f000) _ rfl rfl) (o2.canRead hb _ 8 (by omega))
        (by show Mem.read64 _ (A 0x100fe50) = _
            rw [gl _ (by omega) (by omega)]; exact hg.prog) rfl rfl rfl) ?_
    have o3 := o2.w64 hb 0x1011210 (A a0) (by unfold Wr; omega)
    refine sxR 0x9c20 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_str .X64 20 (.Offset (.gpr 2) 0) (A 0x1011210) (A a0) sb
        (am_off _ _ (A 0x1011210) _ rfl (BitVec.add_zero _)) (o2.canWrite hb _ 8 (by omega))
        q20 rfl rfl) ?_
    simp only [wsX]
    have c3 := o3.code hb
    refine sxR 0x9c24 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_mov 2 1 (A 0x1011208) rfl rfl rfl rfl) ?_
    have o4 := o3.w64 hb 0x1011208 (A a0) (by unfold Wr; omega)
    refine sxR 0x9c28 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_str .X64 20 (.Offset (.gpr 1) 0) (A 0x1011208) (A a0) sb
        (am_off _ _ (A 0x1011208) _ rfl (BitVec.add_zero _)) (o3.canWrite hb _ 8 (by omega))
        q20 rfl rfl) ?_
    simp only [wsX]
    have c4 := o4.code hb
    refine sxR 0x9c2c _ hrun c4 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_b (npc := P 0x9c48) 0x1c (by decide +kernel)) ?_
    have w2 : Out 0x1010fa8 8 m1 (m1.write64 (A 0x1010fa8) (A (F 6))) :=
      out64 _ _ _ (by omega)
    have w3 : Out 0x1011208 16 (m1.write64 (A 0x1010fa8) (A (F 6)))
        (((m1.write64 (A 0x1010fa8) (A (F 6))).write64 (A 0x1011210) (A a0)).write64
          (A 0x1011208) (A a0)) :=
      (out64 _ 0x1011210 (A a0) (by omega)).trans (out64 _ 0x1011208 (A a0) (by omega))
        (by omega) (by omega) (by omega) (by omega)
    have z4 : (((m1.write64 (A 0x1010fa8) (A (F 6))).write64 (A 0x1011210) (A a0)).write64
        (A 0x1011208) (A a0)).read8 (A (a0 + len)) = 0#8 := by
      rw [w3.r8 (by omega) (by omega), w2.r8 (by omega) (by omega), out1.r8 (by omega) (by omega),
        hm.keep _ (by omega) (by unfold Unt; omega)]
      exact hz
    refine prog_loop hrun hb a0 len ha0 haT z4 _ sb _ (fun r5 ps5 m5 ok5 w5 q4' => ?_)
      len 0 _ _ _ (by omega) rfl rfl rfl o4 (fun _ _ _ => rfl)
    have c5 := ok5.code hb
    have q4'' : r5 4 = A (S - 352) := q4'.trans q4
    refine sxR 0x9c60 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_mov 0 4 (A (S - 352)) rfl rfl q4'' rfl) ?_
    refine sxR 0x9c64 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_bl (npc := P 0x9f40) 0x2dc (P 0x9c68) (by decide +kernel) (by decide +kernel))
      ?_
    have keep5 : Keep (Unt B) m0 m5 :=
      (((hm.keep.out out1 (fun c d1 d2 p => by unfold Unt at p; omega)).out w2
        (fun c d1 d2 p => by unfold Unt at p; omega)).out w3
        (fun c d1 d2 p => by unfold Unt at p; omega)).out w5
        (fun c d1 d2 p => by unfold Unt at p; omega)
    have up : ∀ a, a + 8 ≤ 2 ^ 64 → (a + 8 ≤ 0x1010fa8 ∨ 0x1011218 ≤ a ∨
        (0x1010fb0 ≤ a ∧ a + 8 ≤ 0x1011208)) → m5.read64 (A a) = m1.read64 (A a) :=
      fun a ha hd => by
        rw [w5.r64 ha (by omega), w3.r64 ha (by omega), w2.r64 ha (by omega)]
    refine hQ _ _ _ ⟨ok5, keep5, ?_, ?_, fun j hj => ?_⟩ ?_ rfl rfl
    · exact ((hm.saved.out out1 (by omega) (by omega)).out w2 (by omega) (by omega)).out w3
        (by omega) (by omega) |>.out w5 (by omega) (by omega)
    · rw [up _ (by omega) (by omega), out1.r64 (by omega) (by omega)]; exact hm.auxv
    · rw [up _ (by omega) (by omega), out1.r64 (by omega) (by omega)]; exact hm.aux j hj
    · rw [w5.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), r64_64_same, h6]
  by_cases c : F 32 = 0
  · refine sxR 0x9bf0 _ hrun (o1.code hb) (by omega) (by decide +kernel) (by rfl)
      (fun os => ex_cbz_t (npc := P 0x9bfc) false 0 0xc rfl
        (by show (A (F 32) == 0#64) = true; rw [c]; decide +kernel) (by decide +kernel)) ?_
    exact key _ _ _ o1 (w1.trans (fun _ _ _ => rfl : Out 0x1010fe8 24 _ _) (by omega) (by omega)
      (by omega) (by omega)) h20 h21 h4
  · obtain ⟨v, hv⟩ : ∃ v, A (F 32) = v := ⟨_, rfl⟩
    by_cases c' : v = 0#64
    · refine sxR 0x9bf0 _ hrun (o1.code hb) (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_cbz_t (npc := P 0x9bfc) false 0 0xc rfl
          (by show (A (F 32) == 0#64) = true; rw [hv, c']; decide +kernel) (by decide +kernel)) ?_
      exact key _ _ _ o1 (w1.trans (fun _ _ _ => rfl : Out 0x1010fe8 24 _ _) (by omega) (by omega)
        (by omega) (by omega)) h20 h21 h4
    · refine sxR 0x9bf0 _ hrun (o1.code hb) (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_cbz_f (npc := P 0x9bf4) false 0 0xc rfl
          (by show (A (F 32) == 0#64) = false; rw [hv]; exact beq_eq_false_iff_ne.2 c')
          (by decide +kernel)) ?_
      have c1 := o1.code hb
      refine sxR 0x9bf4 _ hrun c1 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_adr true 1 0x6000 0x1010000 rfl (by decide +kernel) rfl) ?_
      have o2 := o1.w64 hb 0x1010fe8 (A (F 32)) (by unfold Wr; omega)
      refine sxR 0x9bf8 _ hrun c1 (by omega) (by decide +kernel) (by rfl)
        (fun os => ex_str .X64 0 (.Offset (.gpr 1) 0xfe8) (A 0x1010fe8) (A (F 32)) sb
          (am_off _ _ (A 0x1010000) _ rfl rfl) (o1.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
      simp only [wsX]
      exact key _ _ _ o2 (w1.trans (out64 _ 0x1010fe8 (A (F 32)) (by omega)) (by omega)
        (by omega) (by omega) (by omega)) h20 h21 h4

end Q770
end

section
-- module Solutions.Q807S.Q770.Start10
/-!
# Startup (q770): `static_init_tls`, `__copy_tls`, `__init_tp`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## The invariant during TLS set-up -/

section

variable {B T C : Nat} {m0 m1 m : Memory}

theorem J.step (h : J B C m0 m1 m) {m' : Memory} {lo n : Nat} (o : Out lo n m m')
    (ok : OK B m0 m') (d : ∀ c, lo ≤ c → c < lo + n → ¬ Unt2 B c) (u : Low C lo n)
    (hC : 0x2000000 ≤ C) : J B C m0 m1 m' :=
  ⟨ok, h.keep.out o d, fun a ha ha' => by
    unfold Low at u
    rw [o.r64 ha' (by omega)]; exact h.up a ha ha'⟩

theorem J.w64 (hb : Base B T m0) (h : J B C m0 m1 m) (a : Nat) (v : BitVec 64) (w : Wr B a 8)
    (ha : a + 8 ≤ 2 ^ 64) (d : ∀ c, a ≤ c → c < a + 8 → ¬ Unt2 B c) (u : Low C a 8)
    (hC : 0x2000000 ≤ C) : J B C m0 m1 (m.write64 (A a) v) :=
  h.step (out64 m a v ha) (h.ok.w64 hb a v w) d u hC

theorem J.w32 (hb : Base B T m0) (h : J B C m0 m1 m) (a : Nat) (v : BitVec 32) (w : Wr B a 4)
    (ha : a + 4 ≤ 2 ^ 64) (d : ∀ c, a ≤ c → c < a + 4 → ¬ Unt2 B c) (u : Low C a 4)
    (hC : 0x2000000 ≤ C) : J B C m0 m1 (m.write32 (A a) v) :=
  h.step (out32 m a v ha) (h.ok.w32 hb a v w) d u hC

theorem J.w8 (hb : Base B T m0) (h : J B C m0 m1 m) (a : Nat) (v : BitVec 8) (w : Wr B a 1)
    (ha : a < 2 ^ 64) (d : ∀ c, a ≤ c → c < a + 1 → ¬ Unt2 B c) (u : Low C a 1)
    (hC : 0x2000000 ≤ C) : J B C m0 m1 (m.write8 (A a) v) :=
  h.step (out8 m a v ha) (h.ok.w8 hb a v w) d u hC

/-- A write into the stack below `C`. -/
theorem J.s64 (hb : Base B T m0) (h : J B C m0 m1 m) (a : Nat) (v : BitVec 64)
    (w : B ≤ a ∧ a + 8 ≤ B + 4096) (u : a + 8 ≤ C) (hC : 0x2000000 ≤ C) :
    J B C m0 m1 (m.write64 (A a) v) :=
  h.w64 hb a v (Or.inl w) (by have := hb.fr; have := hb.hi; omega)
    (fun c h1 h2 p => by unfold Unt2 Unt at p; omega)
    (by have := hb.lo; unfold Low; omega) hC

theorem J.canRead (hb : Base B T m0) (h : J B C m0 m1 m) (a n : Nat)
    (hr : (0x1000000 ≤ a ∧ a + n ≤ 0x1001000) ∨ (0x100f000 ≤ a ∧ a + n ≤ 0x1012000) ∨
      (B ≤ a ∧ a + n ≤ T)) : m.canRead (A a) n = true := h.ok.canRead hb a n hr

theorem J.canWrite (hb : Base B T m0) (h : J B C m0 m1 m) (a n : Nat)
    (hr : (0x100f000 ≤ a ∧ a + n ≤ 0x1012000) ∨ (B ≤ a ∧ a + n ≤ T)) :
    m.canWrite (A a) n = true := h.ok.canWrite hb a n hr

theorem J.code (hb : Base B T m0) (h : J B C m0 m1 m) : Code m := h.ok.code hb

end

/-! ## The program-header loop -/

/-- An entry that is neither `PT_PHDR`, `PT_DYNAMIC`, `PT_TLS` nor `PT_GNU_STACK`. -/
theorem phdr_other {k : St → St} {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    {B T C : Nat} {m0 m1 m : Memory} (hb : Base B T m0) (hm : J B C m0 m1 m) (X p c : Nat)
    (t : BitVec 32) (hX : B ≤ X ∧ X + 304 ≤ T) (hp : 0x1000000 ≤ p ∧ p + 56 ≤ 0x1001000)
    (hc : 0 < c ∧ c < 2 ^ 32) (ht : m.read32 (A p) = t)
    (ht6 : ConditionHolds .EQ (cmpF32 (w32 (w32 (t.zeroExtend 64))) 6#64) = false)
    (ht2 : ConditionHolds .NE (cmpF32 (w32 (w32 (t.zeroExtend 64))) 2#64) = true)
    (ht7 : ConditionHolds .NE (cmpF32 (w32 (w32 (t.zeroExtend 64))) 7#64) = true)
    (htg : ConditionHolds .NE
      (cmpF32 (w32 (w32 (t.zeroExtend 64))) (w32 (A 0x6474e551))) = true)
    (h56 : m.read64 (A (X + 32)) = A 56)
    (sp : BitVec 64) (hsp : sp.toNat % 16 = 0) (r : BitVec 5 → BitVec 64) (ps : PState)
    (h0r : r 0 = A X) (h1r : r 1 = A p) (h4r : r 4 = A c) (h10 : r 10 = A 0x6474e551)
    (hQ : ∀ r' ps', r' 1 = A (p + 56) → r' 4 = A (c - 1) →
      (∀ j, j ≠ 1 → j ≠ 2 → j ≠ 4 → r' j = r j) → Reach k (mk e r' sp (P 0x9fa0) ps' m) Q) :
    Reach k (mk e r sp (P 0x9fa0) ps m) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have hlo : 2 ^ 38 ≤ B := hb.lo
  have h0 := hm.code hb
  refine sxR 0x9fa0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cbz_f (npc := P 0x9fa4) false 4 0x50 rfl
      (by show (r 4 == 0#64) = false; rw [h4r]; exact A_ne_zero _ (by omega) (by omega))
      (by decide +kernel)) ?_
  refine sxR 0x9fa4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W32 .W32 2 (.Offset (.gpr 1) 0) (A p) (t.zeroExtend 64)
      (w32 (t.zeroExtend 64)) hsp (am_off _ _ (A p) _ h1r (BitVec.add_zero _))
      (hm.canRead hb _ 4 (by omega))
      (by show (m.read32 (A p)).zeroExtend 64 = _; rw [ht]) rfl rfl rfl) ?_
  refine sxR 0x9fa8 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi32 2 6 (w32 (w32 (t.zeroExtend 64))) 6 rfl rfl rfl rfl) ?_
  refine sxR 0x9fac _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_f (npc := P 0x9fb0) .EQ 0xffffffffffffffd0#64 ht6 (by decide +kernel)) ?_
  refine sxR 0x9fb0 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi32 2 2 (w32 (w32 (t.zeroExtend 64))) 2 rfl rfl rfl rfl) ?_
  refine sxR 0x9fb4 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0x9f88) .NE 0xffffffffffffffd4#64 ht2 (by decide +kernel)) ?_
  refine sxR 0x9f88 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi32 2 7 (w32 (w32 (t.zeroExtend 64))) 7 rfl rfl rfl rfl) ?_
  refine sxR 0x9f8c _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0x9fc8) .NE 0x3c ht7 (by decide +kernel)) ?_
  refine sxR 0x9fc8 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmp32 2 10 (w32 (w32 (t.zeroExtend 64))) (w32 (A 0x6474e551)) rfl rfl rfl
      (by show w32 (r 10) = _; rw [h10]) rfl) ?_
  refine sxR 0x9fcc _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0x9f94) .NE 0xffffffffffffffc8#64 htg (by decide +kernel)) ?_
  refine sxR 0x9f94 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 2 (.Offset (.gpr 0) 0x20) (A (X + 32)) (A 56) (A 56) hsp
      (am_off _ _ (A X) _ h0r (A_add X 32 (by omega)))
      (hm.canRead hb _ 8 (by omega)) h56 rfl rfl rfl) ?_
  refine sxR 0x9f98 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_subi 4 4 1 1 (A (c - 1)) rfl rfl rfl
      (by show r 4 - 1#64 = _; rw [h4r]; exact A_sub c 1 (by omega)) rfl) ?_
  refine sxR 0x9f9c _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 1 1 2 0 (A (p + 56)) rfl rfl rfl (by omega)
      (by show r 1 + A 56 <<< 0 = _; rw [h1r, BitVec.shiftLeft_zero, A_add_A]) rfl) ?_
  refine hQ _ _ rfl rfl (fun j h1 h2 h4 => ?_)
  simp only [upd, if_neg h1, if_neg h2, if_neg h4]

/-! ## `__init_tp` -/

theorem init_tp {k : St → St} (hk : KernelOk k) {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    {B T C : Nat} {m0 m1 m : Memory} (hb : Base B T m0) (hm : J B C m0 m1 m) (S : Nat)
    (hS : B + 128 ≤ S ∧ S ≤ B + 4096) (hS16 : S % 16 = 0) (hC : S ≤ C) (hCm : 0x2000000 ≤ C)
    (r : BitVec 5 → BitVec 64) (ps : PState) (h0r : r 0 = A 0x1011088) (o : Nat)
    (h30 : r 30 = P o)
    (hQ : ∀ r' ps' m', J B C m0 m1 m' → (∀ a, S ≤ a → a + 8 ≤ 2 ^ 64 →
        m'.read64 (A a) = m.read64 (A a)) → r' 0 = A 0 →
      Reach k (mk { e with tpidrEl0 := A 0x1011150 } r' (A S) (P o) ps' m') Q) :
    Reach k (mk e r (A S) (P 0x9e04) ps m) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have hlo : 2 ^ 38 ≤ B := hb.lo
  have hfr : B + 4096 ≤ T := hb.fr
  have sa : (A S).toNat % 16 = 0 := sp16 _ (by omega) hS16
  have sb : (A (S - 32)).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  have h0 := hm.code hb
  have f1 := hm.s64 hb (S - 32) (r 29) (by omega) (by omega) hCm
  have f2 := f1.s64 hb (S - 24) (P o) (by omega) (by omega) hCm
  refine sxR 0x9e04 _ hrun h0 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp_pre 29 30 (-32) (A (S - 32)) (A (S - 24)) (r 29) (P o) sa
      ((A_neg' S 32 _ rfl (by omega)).trans rfl)
      (by rw [show S - 24 = S - 32 + 8 by omega]; exact A_add (S - 32) 8 (by omega))
      (hm.canWrite hb _ 8 (by omega)) (hm.canWrite hb _ 8 (by omega)) rfl h30 rfl rfl rfl) ?_
  have c2 := f2.code hb
  refine sxR 0x9e08 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 29 .sp 0 (A (S - 32)) 0 (A (S - 32)) rfl rfl rfl (BitVec.add_zero _) rfl) ?_
  have f3 := f2.s64 hb (S - 16) (r 19) (by omega) (by omega) hCm
  refine sxR 0x9e0c _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 19 (.Offset .sp 16) (A (S - 16)) (r 19) sb
      (am_off _ _ (A (S - 32)) _ rfl (by
        rw [show S - 16 = S - 32 + 16 by omega]; exact A_add (S - 32) 16 (by omega)))
      (f2.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have c3 := f3.code hb
  refine sxR 0x9e10 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 19 0 (A 0x1011088) rfl rfl h0r rfl) ?_
  refine sxR 0x9e14 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 0 (.gpr 0) 0xc8 (A 0x1011088) 0xc8 (A 0x1011150) rfl h0r rfl rfl rfl) ?_
  have f4 := f3.w64 hb 0x1011088 (A 0x1011088) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega)
    (by unfold Low; omega) hCm
  refine sxR 0x9e18 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 19 (.Offset (.gpr 19) 0) (A 0x1011088) (A 0x1011088) sb
      (am_off _ _ (A 0x1011088) _ rfl (BitVec.add_zero _))
      (f3.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have c4 := f4.code hb
  refine sxR 0x9e1c _ hrun c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bl (npc := P 0xcc3c) 0x2e20 (P 0x9e20) (by decide +kernel) (by decide +kernel)) ?_
  refine sxR (e' := { e with tpidrEl0 := A 0x1011150 }) 0xcc3c _ hrun c4 (by omega)
    (by decide +kernel) (by rfl) (fun os => ex_msr_tp 0 (A 0x1011150) rfl rfl rfl) ?_
  have hrun' : ({ e with tpidrEl0 := A 0x1011150 } : St).status = .Running := hrun
  refine sxR 0xcc40 _ hrun' c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz32 0 0 0 0 rfl (by decide) rfl) ?_
  refine sxR 0xcc44 _ hrun' c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ret (npc := P 0x9e20) 30 rfl rfl) ?_
  refine sxR 0x9e20 _ hrun' c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi32 0 0 (A 0) 0 rfl rfl (by show w32 (A 0) = A 0; rfl) rfl) ?_
  refine sxR 0x9e24 _ hrun' c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_f (npc := P 0x9e28) .LT 0x68 (by decide +kernel) (by decide +kernel)) ?_
  refine sxR 0x9e28 _ hrun' c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_f (npc := P 0x9e2c) .NE 0x10 (by decide +kernel) (by decide +kernel)) ?_
  refine sxR 0x9e2c _ hrun' c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 0 0x6000 0x1010000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9e30 _ hrun' c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz32 1 1 0 1 rfl (by decide) rfl) ?_
  have f5 := f4.w8 hb 0x1010f78 ((A 1).setWidth 8) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega)
    (by unfold Low; omega) hCm
  refine sxR 0x9e34 _ hrun' c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .B8 1 (.Offset (.gpr 0) 0xf78) (A 0x1010f78) (A 1) sb
      (am_off _ _ (A 0x1010000) _ rfl rfl) (f4.canWrite hb _ 1 (by omega)) rfl rfl rfl) ?_
  simp only [wsB]
  have c5 := f5.code hb
  refine sxR 0x9e38 _ hrun' c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz32 1 2 0 2 rfl (by decide) rfl) ?_
  refine sxR 0x9e3c _ hrun' c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 0 0x6000 0x1010000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9e40 _ hrun' c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 8 0x60 0 96 rfl (by decide) rfl) ?_
  refine sxR 0x9e44 _ hrun' c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 0 (.gpr 0) 0xfe0 (A 0x1010000) 0xfe0 (A 0x1010fe0) rfl rfl rfl rfl rfl) ?_
  have f6 := f5.w32 hb 0x10110b0 ((A 2).setWidth 32) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega)
    (by unfold Low; omega) hCm
  refine sxR 0x9e48 _ hrun' c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .W32 1 (.Offset (.gpr 19) 0x28) (A 0x10110b0) (A 2) sb
      (am_off _ _ (A 0x1011088) _ rfl rfl) (f5.canWrite hb _ 4 (by omega)) rfl rfl rfl) ?_
  simp only [wsW]
  have c6 := f6.code hb
  refine sxSvc hk 0x9e4c hrun' c6 (by omega) (by decide +kernel) rfl (pc' := P 0x9e50)
    (by decide +kernel) ?_
  refine sxR 0x9e50 _ hrun' c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 4 0x6000 0x1010000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9e54 _ hrun' c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 3 0 1#64 rfl rfl rfl rfl) ?_
  refine sxR 0x9e58 _ hrun' c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 2 (.gpr 19) 0x78 (A 0x1011088) 0x78 (A 0x1011100) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9e5c _ hrun' c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 1 0x6000 0x1010000 rfl (by decide +kernel) rfl) ?_
  obtain ⟨si, hsi⟩ : ∃ v, Mem.read64 (((((((m.write64 (A (S - 32)) (r 29)).write64 (A (S - 24))
      (P o)).write64 (A (S - 16)) (r 19)).write64 (A 0x1011088) (A 0x1011088)).write8 (A 0x1010f78)
      ((A 1).setWidth 8))).write32 (A 0x10110b0) ((A 2).setWidth 32)) (A 0x1010fe8) = v :=
    ⟨_, rfl⟩
  refine sxR 0x9e60 _ hrun' c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 4 (.Offset (.gpr 4) 0xfe8) (A 0x1010fe8) si si sb
      (am_off _ _ (A 0x1010000) _ rfl rfl) (f6.canRead hb _ 8 (by omega)) hsi rfl rfl rfl) ?_
  refine sxR 0x9e64 _ hrun' c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 1 (.gpr 1) 0xfb0 (A 0x1010000) 0xfb0 (A 0x1010fb0) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9e68 _ hrun' c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz32 0 0 0 0 rfl (by decide) rfl) ?_
  have f7 := (f6.w64 hb 0x1011090 (A 0x1011088) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega) (by unfold Low; omega) hCm).w64 hb 0x1011098
    (A 0x1011088) (by unfold Wr; omega) (by omega) (fun c h1 h2 p => by unfold Unt2 at p; omega)
    (by unfold Low; omega) hCm
  refine sxR 0x9e6c _ hrun' c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 19 19 (.Offset (.gpr 19) 8) (A 0x1011090) (A 0x1011098) (A 0x1011088)
      (A 0x1011088) sb (am_off _ _ (A 0x1011088) _ rfl rfl) rfl
      (f6.canWrite hb _ 8 (by omega)) (f6.canWrite hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  have c7 := f7.code hb
  have f8 := f7.w64 hb 0x10110a0 si (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega)
    (by unfold Low; omega) hCm
  refine sxR 0x9e70 _ hrun' c7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 4 (.Offset (.gpr 19) 0x18) (A 0x10110a0) si sb
      (am_off _ _ (A 0x1011088) _ rfl rfl) (f7.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have c8 := f8.code hb
  have f9 := f8.w32 hb 0x10110a8 ((1#64).setWidth 32) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega)
    (by unfold Low; omega) hCm
  refine sxR 0x9e74 _ hrun' c8 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .W32 3 (.Offset (.gpr 19) 0x20) (A 0x10110a8) 1#64 sb
      (am_off _ _ (A 0x1011088) _ rfl rfl) (f8.canWrite hb _ 4 (by omega)) rfl rfl rfl) ?_
  simp only [wsW]
  have c9 := f9.code hb
  have f10 := f9.w64 hb 0x1011100 (A 0x1011100) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega)
    (by unfold Low; omega) hCm
  refine sxR 0x9e78 _ hrun' c9 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 2 (.Offset (.gpr 19) 0x78) (A 0x1011100) (A 0x1011100) sb
      (am_off _ _ (A 0x1011088) _ rfl rfl) (f9.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have c10 := f10.code hb
  have f11 := f10.w64 hb 0x1011120 (A 0x1010fb0) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega)
    (by unfold Low; omega) hCm
  refine sxR 0x9e7c _ hrun' c10 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 1 (.Offset (.gpr 19) 0x98) (A 0x1011120) (A 0x1010fb0) sb
      (am_off _ _ (A 0x1011088) _ rfl rfl) (f10.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have c11 := f11.code hb
  -- the epilogue
  have rd : ∀ (v : BitVec 64) a, a + 8 ≤ 2 ^ 64 → S - 32 ≤ a → (a + 8 ≤ S) →
      Mem.read64 ((((((((m.write64 (A (S - 32)) (r 29)).write64 (A (S - 24)) (P o)).write64
        (A (S - 16)) (r 19)).write64 (A 0x1011088) (A 0x1011088)).write8 (A 0x1010f78)
        ((A 1).setWidth 8)).write32 (A 0x10110b0) ((A 2).setWidth 32)).write64 (A 0x1011090)
        (A 0x1011088) |>.write64 (A 0x1011098) (A 0x1011088) |>.write64 (A 0x10110a0) si
        |>.write32 (A 0x10110a8) ((1#64).setWidth 32) |>.write64 (A 0x1011100) (A 0x1011100)
        |>.write64 (A 0x1011120) (A 0x1010fb0))) (A a)
      = Mem.read64 (((m.write64 (A (S - 32)) (r 29)).write64 (A (S - 24)) (P o)).write64
        (A (S - 16)) (r 19)) (A a) := by
    intro _ a ha h1 h2
    simp (disch := omega) only [r64_64, r64_32, r64_8]
  have r19 : Mem.read64 (((m.write64 (A (S - 32)) (r 29)).write64 (A (S - 24)) (P o)).write64
      (A (S - 16)) (r 19)) (A (S - 16)) = r 19 := r64_64_same _ _ _
  have r29 : Mem.read64 (((m.write64 (A (S - 32)) (r 29)).write64 (A (S - 24)) (P o)).write64
      (A (S - 16)) (r 19)) (A (S - 32)) = r 29 := by
    simp (disch := omega) only [r64_64, r64_64_same]
  have r30 : Mem.read64 (((m.write64 (A (S - 32)) (r 29)).write64 (A (S - 24)) (P o)).write64
      (A (S - 16)) (r 19)) (A (S - 24)) = P o := by
    simp (disch := omega) only [r64_64, r64_64_same]
  refine sxR 0x9e80 _ hrun' c11 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 19 (.Offset .sp 16) (A (S - 16)) (r 19) (r 19) sb
      (am_off _ _ (A (S - 32)) _ rfl (by
        rw [show S - 16 = S - 32 + 16 by omega]; exact A_add (S - 32) 16 (by omega)))
      (f11.canRead hb _ 8 (by omega))
      (by show Mem.read64 _ (A (S - 16)) = _
          rw [rd 0 _ (by omega) (by omega) (by omega)]; exact r19) rfl rfl rfl) ?_
  refine sxR 0x9e84 _ hrun' c11 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp_post 29 30 32 (A (S - 24)) (A S) (r 29) (P o) sb
      (by rw [show A S = A (S - 32 + 32) by rw [show S - 32 + 32 = S by omega]]
          exact A_add (S - 32) 32 (by omega))
      (by rw [show S - 24 = S - 32 + 8 by omega]; exact A_add (S - 32) 8 (by omega))
      (f11.canRead hb _ 8 (by omega)) (f11.canRead hb _ 8 (by omega))
      (by rw [rd 0 _ (by omega) (by omega) (by omega)]; exact r29)
      (by rw [rd 0 _ (by omega) (by omega) (by omega)]; exact r30) rfl rfl rfl) ?_
  refine sxR 0x9e88 _ hrun' c11 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ret (npc := P o) 30 rfl rfl) ?_
  refine hQ _ _ _ f11 (fun a h1 h2 => ?_) rfl
  simp (disch := omega) only [r64_64, r64_32, r64_8]

end Q770
end

section
-- module Solutions.Q807S.Q770.Start11
/-!
# Startup (q770): `static_init_tls`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

set_option maxHeartbeats 1000000 in
theorem static_tls {k : St → St} (hk : KernelOk k) {e : St} {Q : St → Prop}
    (hrun : e.status = .Running) {B T : Nat} {m0 m : Memory} (hb : Base B T m0) (hh : Hdr m0)
    (hd : Dat m0) (C X : Nat) (hC : C = B + 3648) (hC16 : C % 16 = 0) (hX : X = C + 96)
    (ok : OK B m0 m) (kp : Keep (Unt B) m0 m)
    (a3 : m.read64 (A (X + 24)) = A 0x1000040) (a4 : m.read64 (A (X + 32)) = A 56)
    (a5 : m.read64 (A (X + 40)) = A 8)
    (r : BitVec 5 → BitVec 64) (ps : PState) (h0r : r 0 = A X) (h30 : r 30 = P 0x9c68)
    (hQ : ∀ r' ps' m', J B C m0 m m' →
      Reach k (mk { e with tpidrEl0 := A 0x1011150 } r' (A C) (P 0x9c68) ps' m') Q) :
    Reach k (mk e r (A C) (P 0x9f40) ps m) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have hlo : 2 ^ 38 ≤ B := hb.lo
  have hfr : B + 4096 ≤ T := hb.fr
  have hC2 : 0x2000000 ≤ C := by omega
  have sa : (A C).toNat % 16 = 0 := sp16 _ (by omega) hC16
  have sb : (A (C - 16)).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  have j0 : J B C m0 m m := ⟨ok, fun a ha p => kp a ha p.1, fun _ _ _ => rfl⟩
  have gl64 : ∀ a, a + 8 ≤ 2 ^ 64 → (∀ c, a ≤ c → c < a + 8 → Unt B c) →
      m.read64 (A a) = m0.read64 (A a) := fun a ha d => kp.r64 a ha d
  have f1 := j0.s64 hb (C - 16) (r 29) (by omega) (by omega) hC2
  have f2 := f1.s64 hb (C - 8) (P 0x9c68) (by omega) (by omega) hC2
  refine sxR 0x9f40 _ hrun (j0.code hb) (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp_pre 29 30 (-16) (A (C - 16)) (A (C - 8)) (r 29) (P 0x9c68) sa
      ((A_neg' C 16 _ rfl (by omega)).trans rfl)
      (by rw [show C - 8 = C - 16 + 8 by omega]; exact A_add (C - 16) 8 (by omega))
      (j0.canWrite hb _ 8 (by omega)) (j0.canWrite hb _ 8 (by omega)) rfl h30 rfl rfl rfl) ?_
  have c2 := f2.code hb
  refine sxR 0x9f44 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 5 0x5000 0x100f000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9f48 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz32 10 0xe551 0 0xe551 rfl (by decide) rfl) ?_
  refine sxR 0x9f4c _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 29 .sp 0 (A (C - 16)) 0 (A (C - 16)) rfl rfl rfl (BitVec.add_zero _) rfl) ?_
  have rda3 : (((m.write64 (A (C - 16)) (r 29)).write64 (A (C - 8)) (P 0x9c68))).read64
      (A (X + 24)) = A 0x1000040 := by
    simp (disch := omega) only [r64_64]; exact a3
  have rda4 : (((m.write64 (A (C - 16)) (r 29)).write64 (A (C - 8)) (P 0x9c68))).read64
      (A (X + 32)) = A 56 := by
    simp (disch := omega) only [r64_64]; exact a4
  have rda5 : (((m.write64 (A (C - 16)) (r 29)).write64 (A (C - 8)) (P 0x9c68))).read64
      (A (X + 40)) = A 8 := by
    simp (disch := omega) only [r64_64]; exact a5
  refine sxR 0x9f50 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 9 (.Offset (.gpr 0) 0x18) (A (X + 24)) (A 0x1000040)
      (A 0x1000040) sb (am_off _ _ (A X) _ h0r (A_add X 24 (by omega)))
      (f2.canRead hb _ 8 (by omega)) rda3 rfl rfl rfl) ?_
  refine sxR 0x9f54 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 7 0x6000 0x1010000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9f58 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 5 (.Offset (.gpr 5) 0xe10) (A 0x100fe10) (A 0) (A 0) sb
      (am_off _ _ (A 0x100f000) _ rfl rfl) (f2.canRead hb _ 8 (by omega))
      (by show Mem.read64 _ (A 0x100fe10) = _
          simp (disch := omega) only [r64_64]
          rw [gl64 _ (by omega) (fun c h1 h2 => by unfold Unt; omega)]; exact hd.dyn)
      rfl rfl rfl) ?_
  refine sxR 0x9f5c _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 7 (.gpr 7) 0xf68 (A 0x1010000) 0xf68 (A 0x1010f68) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9f60 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 1 9 (A 0x1000040) rfl rfl rfl rfl) ?_
  refine sxR 0x9f64 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 3 0 0 0 rfl (by decide) rfl) ?_
  refine sxR 0x9f68 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 6 0 0 0 rfl (by decide) rfl) ?_
  refine sxR 0x9f6c _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movk32 10 0x6474 16 0x6474e551 rfl
      (by show w32 ((w32 (A 0xe551) &&& ~~~(0xffff#64 <<< 16)) |||
            (0x6474#16).zeroExtend 64 <<< 16) = A 0x6474e551
          decide +kernel) rfl) ?_
  refine sxR 0x9f70 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 11 0x80 16 0x800000 rfl (by decide) rfl) ?_
  refine sxR 0x9f74 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 4 (.Offset (.gpr 0) 0x28) (A (X + 40)) (A 8) (A 8) sb
      (am_off _ _ (A X) _ h0r (A_add X 40 (by omega)))
      (f2.canRead hb _ 8 (by omega)) rda5 rfl rfl rfl) ?_
  refine sxR 0x9f78 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_b (npc := P 0x9fa0) 0x28 (by decide +kernel)) ?_
  -- program headers
  have hX2 : B ≤ X ∧ X + 304 ≤ T := by omega
  have ph32 : ∀ p, 0x1000000 ≤ p → p + 4 ≤ 0x1001000 →
      (((m.write64 (A (C - 16)) (r 29)).write64 (A (C - 8)) (P 0x9c68))).read32 (A p)
        = m0.read32 (A p) := fun p h1 h2 => by
    simp (disch := omega) only [r32_64]
    exact kp.r32 p (by omega) (fun c d1 d2 => by unfold Unt; omega)
  have ph64 : ∀ p, 0x1000000 ≤ p → p + 8 ≤ 0x1001000 →
      (((m.write64 (A (C - 16)) (r 29)).write64 (A (C - 8)) (P 0x9c68))).read64 (A p)
        = m0.read64 (A p) := fun p h1 h2 => by
    simp (disch := omega) only [r64_64]
    exact gl64 p (by omega) (fun c d1 d2 => by unfold Unt; omega)
  -- PT_PHDR
  refine sxR 0x9fa0 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cbz_f (npc := P 0x9fa4) false 4 0x50 rfl
      (by show (A 8 == 0#64) = false; decide +kernel) (by decide +kernel)) ?_
  refine sxR 0x9fa4 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W32 .W32 2 (.Offset (.gpr 1) 0) (A 0x1000040) ((6#32).zeroExtend 64)
      (A 6) sb (am_off _ _ (A 0x1000040) _ rfl (BitVec.add_zero _))
      (f2.canRead hb _ 4 (by omega))
      (by show (Mem.read32 _ (A 0x1000040)).zeroExtend 64 = _
          rw [ph32 _ (by omega) (by omega), hh.t0]) (by decide +kernel) rfl rfl) ?_
  refine sxR 0x9fa8 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi32 2 6 (A 6) 6 rfl rfl (by show w32 (A 6) = A 6; decide +kernel) rfl) ?_
  refine sxR 0x9fac _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0x9f7c) .EQ 0xffffffffffffffd0#64 (by decide +kernel)
      (by decide +kernel)) ?_
  refine sxR 0x9f7c _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 3 (.Offset (.gpr 1) 0x10) (A 0x1000050) (A 0x1000040)
      (A 0x1000040) sb (am_off _ _ (A 0x1000040) _ rfl rfl) (f2.canRead hb _ 8 (by omega))
      (by show Mem.read64 _ (A 0x1000050) = _
          rw [ph64 _ (by omega) (by omega)]; exact hh.v0) rfl rfl rfl) ?_
  refine sxR 0x9f80 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_sub 3 9 3 0 (A 0) rfl rfl rfl (by omega)
      (by show A 0x1000040 - A 0x1000040 <<< 0 = A 0; decide +kernel) rfl) ?_
  refine sxR 0x9f84 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_b (npc := P 0x9f94) 0x10 (by decide +kernel)) ?_
  refine sxR 0x9f94 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 2 (.Offset (.gpr 0) 0x20) (A (X + 32)) (A 56) (A 56) sb
      (am_off _ _ (A X) _ h0r (A_add X 32 (by omega)))
      (f2.canRead hb _ 8 (by omega)) rda4 rfl rfl rfl) ?_
  refine sxR 0x9f98 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_subi 4 4 1 1 (A 7) rfl rfl rfl
      (by show A 8 - 1#64 = A 7; decide +kernel) rfl) ?_
  refine sxR 0x9f9c _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 1 1 2 0 (A 0x1000078) rfl rfl rfl (by omega)
      (by show A 0x1000040 + A 56 <<< 0 = A 0x1000078; decide +kernel) rfl) ?_
  -- the six ordinary entries
  refine phdr_other hrun hb f2 X 0x1000078 7 1#32 hX2 (by omega) (by omega)
    (by rw [ph32 _ (by omega) (by omega)]; exact hh.t1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rda4 _ sb _ _ h0r rfl rfl rfl
    (fun r1 ps1 a1 b1 s1 => ?_)
  have k1 := s1
  refine phdr_other hrun hb f2 X 0x10000b0 6 1#32 hX2 (by omega) (by omega)
    (by rw [ph32 _ (by omega) (by omega)]; exact hh.t2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rda4 _ sb _ _ ((k1 0 (by decide) (by decide) (by decide)).trans h0r) a1 b1
    ((k1 10 (by decide) (by decide) (by decide)).trans rfl)
    (fun r2 ps2 a2 b2 s2 => ?_)
  have k2 : ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 4 → r2 j = _ := fun j h1 h2 h4 =>
    (s2 j h1 h2 h4).trans (k1 j h1 h2 h4)
  refine phdr_other hrun hb f2 X 0x10000e8 5 1#32 hX2 (by omega) (by omega)
    (by rw [ph32 _ (by omega) (by omega)]; exact hh.t3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rda4 _ sb _ _ ((k2 0 (by decide) (by decide) (by decide)).trans h0r) a2 b2
    ((k2 10 (by decide) (by decide) (by decide)).trans rfl)
    (fun r3 ps3 a3 b3 s3 => ?_)
  have k3 : ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 4 → r3 j = _ := fun j h1 h2 h4 =>
    (s3 j h1 h2 h4).trans (k2 j h1 h2 h4)
  refine phdr_other hrun hb f2 X 0x1000120 4 1#32 hX2 (by omega) (by omega)
    (by rw [ph32 _ (by omega) (by omega)]; exact hh.t4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rda4 _ sb _ _ ((k3 0 (by decide) (by decide) (by decide)).trans h0r) a3 b3
    ((k3 10 (by decide) (by decide) (by decide)).trans rfl)
    (fun r4 ps4 a4 b4 s4 => ?_)
  have k4 : ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 4 → r4 j = _ := fun j h1 h2 h4 =>
    (s4 j h1 h2 h4).trans (k3 j h1 h2 h4)
  refine phdr_other hrun hb f2 X 0x1000158 3 0x6474e552#32 hX2 (by omega) (by omega)
    (by rw [ph32 _ (by omega) (by omega)]; exact hh.t5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rda4 _ sb _ _ ((k4 0 (by decide) (by decide) (by decide)).trans h0r) a4 b4
    ((k4 10 (by decide) (by decide) (by decide)).trans rfl)
    (fun r5 ps5 a5 b5 s5 => ?_)
  have k5 : ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 4 → r5 j = _ := fun j h1 h2 h4 =>
    (s5 j h1 h2 h4).trans (k4 j h1 h2 h4)
  refine phdr_other hrun hb f2 X 0x1000190 2 0x6474e550#32 hX2 (by omega) (by omega)
    (by rw [ph32 _ (by omega) (by omega)]; exact hh.t6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rda4 _ sb _ _ ((k5 0 (by decide) (by decide) (by decide)).trans h0r) a5 b5
    ((k5 10 (by decide) (by decide) (by decide)).trans rfl)
    (fun r6 ps6 a6 b6 s6 => ?_)
  have k6 : ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 4 → r6 j = _ := fun j h1 h2 h4 =>
    (s6 j h1 h2 h4).trans (k5 j h1 h2 h4)
  have kk : ∀ (j : BitVec 5) (v : BitVec 64), j ≠ 1 → j ≠ 2 → j ≠ 4 → _ = v → r6 j = v :=
    fun j v h1 h2 h4 h => (k6 j h1 h2 h4).trans h
  have q0 : r6 0 = A X := kk 0 _ (by decide) (by decide) (by decide) h0r
  have q10' : r6 10 = A 0x6474e551 := kk 10 _ (by decide) (by decide) (by decide) rfl
  have q6' : r6 6 = A 0 := kk 6 _ (by decide) (by decide) (by decide) rfl
  have q7' : r6 7 = A 0x1010f68 := kk 7 _ (by decide) (by decide) (by decide) rfl
  have q11' : r6 11 = A 0x800000 := kk 11 _ (by decide) (by decide) (by decide) rfl
  have q29 : r6 29 = A (C - 16) := kk 29 _ (by decide) (by decide) (by decide) rfl
  have v1 := a6
  have v4 := b6
  -- PT_GNU_STACK
  refine sxR 0x9fa0 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cbz_f (npc := P 0x9fa4) false 4 0x50 rfl
      (by show (r6 4 == 0#64) = false; rw [v4]; decide +kernel) (by decide +kernel)) ?_
  refine sxR 0x9fa4 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W32 .W32 2 (.Offset (.gpr 1) 0) (A 0x10001c8)
      ((0x6474e551#32).zeroExtend 64) (A 0x6474e551) sb
      (am_off _ _ (A 0x10001c8) _ v1 (BitVec.add_zero _)) (f2.canRead hb _ 4 (by omega))
      (by show (Mem.read32 _ (A 0x10001c8)).zeroExtend 64 = _
          rw [ph32 _ (by omega) (by omega), hh.t7]) (by decide +kernel) rfl rfl) ?_
  refine sxR 0x9fa8 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi32 2 6 (A 0x6474e551) 6 rfl rfl
      (by show w32 (A 0x6474e551) = A 0x6474e551; decide +kernel) rfl) ?_
  refine sxR 0x9fac _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_f (npc := P 0x9fb0) .EQ 0xffffffffffffffd0#64 (by decide +kernel)
      (by decide +kernel)) ?_
  refine sxR 0x9fb0 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi32 2 2 (A 0x6474e551) 2 rfl rfl
      (by show w32 (A 0x6474e551) = A 0x6474e551; decide +kernel) rfl) ?_
  refine sxR 0x9fb4 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0x9f88) .NE 0xffffffffffffffd4#64 (by decide +kernel)
      (by decide +kernel)) ?_
  refine sxR 0x9f88 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi32 2 7 (A 0x6474e551) 7 rfl rfl
      (by show w32 (A 0x6474e551) = A 0x6474e551; decide +kernel) rfl) ?_
  refine sxR 0x9f8c _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0x9fc8) .NE 0x3c (by decide +kernel) (by decide +kernel)) ?_
  refine sxR 0x9fc8 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmp32 2 10 (A 0x6474e551) (A 0x6474e551) rfl rfl
      (by show w32 (A 0x6474e551) = A 0x6474e551; decide +kernel)
      (by show w32 (r6 10) = A 0x6474e551; rw [q10']; decide +kernel) rfl) ?_
  refine sxR 0x9fcc _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_f (npc := P 0x9fd0) .NE 0xffffffffffffffc8#64 (by decide +kernel)
      (by decide +kernel)) ?_
  refine sxR 0x9fd0 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 2 (.Offset (.gpr 1) 0x28) (A 0x10001f0) (A 0x1000000)
      (A 0x1000000) sb (am_off _ _ (A 0x10001c8) _ v1 rfl) (f2.canRead hb _ 8 (by omega))
      (by show Mem.read64 _ (A 0x10001f0) = _
          rw [ph64 _ (by omega) (by omega)]; exact hh.s7) rfl rfl rfl) ?_
  refine sxR 0x9fd4 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W32 .W32 8 (.Offset (.gpr 7) 0) (A 0x1010f68) ((0x20000#32).zeroExtend 64)
      (A 0x20000) sb (am_off _ _ (A 0x1010f68) _ q7' (BitVec.add_zero _))
      (f2.canRead hb _ 4 (by omega))
      (by show (Mem.read32 _ (A 0x1010f68)).zeroExtend 64 = _
          simp (disch := omega) only [r32_64]
          rw [kp.r32 _ (by omega) (fun c d1 d2 => by unfold Unt; omega), hd.stk])
      (by decide +kernel) rfl rfl) ?_
  refine sxR 0x9fd8 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmp 2 8 (A 0x1000000) (A 0x20000) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9fdc _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_f (npc := P 0x9fe0) .LS 0xffffffffffffffb8#64 (by decide +kernel)
      (by decide +kernel)) ?_
  refine sxR 0x9fe0 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi 2 0x800 true (A 0x1000000) (A 0x800000) rfl
      (by show (if true = true then (0x800#12).zeroExtend 64 <<< 12
            else (0x800#12).zeroExtend 64) = A 0x800000
          decide +kernel) rfl rfl) ?_
  refine sxR 0x9fe4 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_csel 2 2 11 .LS (A 0x800000) rfl rfl rfl
      (by show (if ConditionHolds .LS (cmpF (A 0x1000000) (A 0x800000)) then A 0x1000000
            else r6 11) = A 0x800000
          rw [q11', if_neg (by decide +kernel)]) rfl) ?_
  have f3 := f2.w32 hb 0x1010f68 ((A 0x800000).setWidth 32) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega) (by unfold Low; omega) hC2
  refine sxR 0x9fe8 _ hrun c2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .W32 2 (.Offset (.gpr 7) 0) (A 0x1010f68) (A 0x800000) sb
      (am_off _ _ (A 0x1010f68) _ q7' (BitVec.add_zero _)) (f2.canWrite hb _ 4 (by omega))
      rfl rfl rfl) ?_
  simp only [wsW]
  have c3 := f3.code hb
  have rda4' : ((((m.write64 (A (C - 16)) (r 29)).write64 (A (C - 8)) (P 0x9c68)).write32
      (A 0x1010f68) ((A 0x800000).setWidth 32))).read64 (A (X + 32)) = A 56 := by
    simp (disch := omega) only [r64_32]; exact rda4
  refine sxR 0x9fec _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_b (npc := P 0x9f94) 0xffffffffffffffa8#64 (by decide +kernel)) ?_
  refine sxR 0x9f94 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 2 (.Offset (.gpr 0) 0x20) (A (X + 32)) (A 56) (A 56) sb
      (am_off _ _ (A X) _ q0 (A_add X 32 (by omega)))
      (f3.canRead hb _ 8 (by omega)) rda4' rfl rfl rfl) ?_
  refine sxR 0x9f98 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_subi 4 4 1 1 (A 0) rfl rfl rfl
      (by show r6 4 - 1#64 = A 0; rw [v4]; decide +kernel) rfl) ?_
  refine sxR 0x9f9c _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 1 1 2 0 (A 0x1000200) rfl rfl rfl (by omega)
      (by show r6 1 + A 56 <<< 0 = A 0x1000200; rw [v1]; decide +kernel) rfl) ?_
  refine sxR 0x9fa0 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cbz_t (npc := P 0x9ff0) false 4 0x50 rfl
      (by show (A 0 == 0#64) = true; decide +kernel) (by decide +kernel)) ?_
  -- no `PT_TLS`
  refine sxR 0x9ff0 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 2 0x7000 0x1011000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9ff4 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cbz_t (npc := P 0xa0a0) false 6 0xac rfl
      (by show (r6 6 == 0#64) = true; rw [q6']; decide +kernel) (by decide +kernel)) ?_
  have gz : ∀ a, 0x10111d8 ≤ a → a + 8 ≤ 0x1011200 →
      ((((m.write64 (A (C - 16)) (r 29)).write64 (A (C - 8)) (P 0x9c68)).write32
      (A 0x1010f68) ((A 0x800000).setWidth 32))).read64 (A a) = m0.read64 (A a) := fun a h1 h2 => by
    simp (disch := omega) only [r64_32, r64_64]
    exact gl64 a (by omega) (fun c d1 d2 => by unfold Unt; omega)
  refine sxR 0xa0a0 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 0 (.gpr 2) 0x1d8 (A 0x1011000) 0x1d8 (A 0x10111d8) rfl rfl rfl rfl rfl) ?_
  refine sxR 0xa0a4 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 4 0x5000 0x1010000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0xa0a8 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 3 (.Offset (.gpr 0) 8) (A 0x10111e0) (A 0) (A 0) sb
      (am_off _ _ (A 0x10111d8) _ rfl rfl) (f3.canRead hb _ 8 (by omega))
      (by show Mem.read64 _ (A 0x10111e0) = _
          rw [gz _ (by omega) (by omega)]; exact hd.tls1) rfl rfl rfl) ?_
  refine sxR 0xa0ac _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 6 5 (.Offset (.gpr 0) 0x18) (A 0x10111f0) (A 0x10111f8) (A 0) (A 0) sb
      (am_off _ _ (A 0x10111d8) _ rfl rfl) rfl (f3.canRead hb _ 8 (by omega))
      (f3.canRead hb _ 8 (by omega))
      (by rw [gz _ (by omega) (by omega)]; exact hd.tls3)
      (by rw [gz _ (by omega) (by omega)]; exact hd.tls4) rfl rfl rfl) ?_
  refine sxR 0xa0b0 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_b (npc := P 0xa02c) 0xffffffffffffff7c#64 (by decide +kernel)) ?_
  refine sxR 0xa02c _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 2 (.gpr 2) 0x1d8 (A 0x1011000) 0x1d8 (A 0x10111d8) rfl rfl rfl rfl rfl) ?_
  refine sxR 0xa030 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 1 6 3 0 (A 0) rfl rfl rfl (by omega)
      (by show A 0 + A 0 <<< 0 = A 0; decide +kernel) rfl) ?_
  refine sxR 0xa034 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_subi 0 5 1 1 0xffffffffffffffff#64 rfl rfl rfl
      (by show A 0 - 1#64 = 0xffffffffffffffff#64; decide +kernel) rfl) ?_
  refine sxR 0xa038 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_neg 1 1 (A 0) rfl rfl (by show 0#64 - A 0 = A 0; decide +kernel) rfl) ?_
  refine sxR 0xa03c _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_subi 3 3 0x10 0x10 0xfffffffffffffff0#64 rfl rfl rfl
      (by show A 0 - 0x10#64 = 0xfffffffffffffff0#64; decide +kernel) rfl) ?_
  refine sxR 0xa040 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_and 1 1 0 (A 0) rfl rfl rfl
      (by show A 0 &&& 0xffffffffffffffff#64 = A 0; decide +kernel) rfl) ?_
  refine sxR 0xa044 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_and 0 3 0 0xfffffffffffffff0#64 rfl rfl rfl
      (by show 0xfffffffffffffff0#64 &&& 0xffffffffffffffff#64 = 0xfffffffffffffff0#64
          decide +kernel) rfl) ?_
  refine sxR 0xa048 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 1 1 6 0 (A 0) rfl rfl rfl (by omega)
      (by show A 0 + A 0 <<< 0 = A 0; decide +kernel) rfl) ?_
  refine sxR 0xa04c _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 0 (.gpr 0) 0x10 0xfffffffffffffff0#64 0x10 (A 0) rfl rfl rfl
      (by decide +kernel) rfl) ?_
  have f4 := f3.w64 hb 0x10111f0 (A 0) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega) (by unfold Low; omega) hC2
  refine sxR 0xa050 _ hrun c3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 1 (.Offset (.gpr 2) 0x18) (A 0x10111f0) (A 0) sb
      (am_off _ _ (A 0x10111d8) _ rfl rfl) (f3.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have c4 := f4.code hb
  have f5 := f4.w64 hb 0x1011200 (A 0) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega) (by unfold Low; omega) hC2
  refine sxR 0xa054 _ hrun c4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 0 (.Offset (.gpr 2) 0x28) (A 0x1011200) (A 0) sb
      (am_off _ _ (A 0x10111d8) _ rfl rfl) (f4.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have c5 := f5.code hb
  refine sxR 0xa058 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi 5 7 false (A 0) 7 rfl rfl rfl rfl) ?_
  refine sxR 0xa05c _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0xa0b4) .LS 0x58 (by decide +kernel) (by decide +kernel)) ?_
  refine sxR 0xa0b4 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 6 8 0 8 rfl (by decide) rfl) ?_
  refine sxR 0xa0b8 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movz 3 0xe7 0 0xe7 rfl (by decide) rfl) ?_
  refine sxR 0xa0bc _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 5 6 (A 8) rfl rfl rfl rfl) ?_
  have f6 := f5.w64 hb 0x10111f8 (A 8) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega) (by unfold Low; omega) hC2
  refine sxR 0xa0c0 _ hrun c5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 6 (.Offset (.gpr 2) 0x20) (A 0x10111f8) (A 8) sb
      (am_off _ _ (A 0x10111d8) _ rfl rfl) (f5.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have c6 := f6.code hb
  refine sxR 0xa0c4 _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_b (npc := P 0xa064) 0xffffffffffffffa0#64 (by decide +kernel)) ?_
  refine sxR 0xa064 _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 2 (.gpr 4) 0xf78 (A 0x1010000) 0xf78 (A 0x1010f78) rfl rfl rfl rfl rfl) ?_
  refine sxR 0xa068 _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 1 1 0 0 (A 0) rfl rfl rfl (by omega)
      (by show A 0 + A 0 <<< 0 = A 0; decide +kernel) rfl) ?_
  refine sxR 0xa06c _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 1 1 3 0 (A 0xe7) rfl rfl rfl (by omega)
      (by show A 0 + A 0xe7 <<< 0 = A 0xe7; decide +kernel) rfl) ?_
  refine sxR 0xa070 _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_andi 1 1 0xfffffffffffffff8#64 (A 0xe0) rfl rfl
      (by show A 0xe7 &&& 0xfffffffffffffff8#64 = A 0xe0; decide +kernel) rfl) ?_
  have f7 := (f6.w64 hb 0x1010f90 (A 0xe0) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega) (by unfold Low; omega) hC2).w64 hb 0x1010f98
    (A 8) (by unfold Wr; omega) (by omega) (fun c h1 h2 p => by unfold Unt2 at p; omega)
    (by unfold Low; omega) hC2
  refine sxR 0xa074 _ hrun c6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 1 5 (.Offset (.gpr 2) 0x18) (A 0x1010f90) (A 0x1010f98) (A 0xe0) (A 8) sb
      (am_off _ _ (A 0x1010f78) _ rfl rfl) rfl (f6.canWrite hb _ 8 (by omega))
      (f6.canWrite hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  have c7 := f7.code hb
  refine sxR 0xa078 _ hrun c7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmpi 1 0x150 false (A 0xe0) 0x150 rfl rfl rfl rfl) ?_
  refine sxR 0xa07c _ hrun c7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0xa0c8) .LS 0x4c (by decide +kernel) (by decide +kernel)) ?_
  refine sxR 0xa0c8 _ hrun c7 (by omega) (by decide +kernel) (by rfl) (fun os => ex_nop rfl) ?_
  refine sxR 0xa0cc _ hrun c7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr false 0 0x5fbc 0x1011088 rfl (by decide +kernel) rfl) ?_
  refine sxR 0xa0d0 _ hrun c7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bl (npc := P 0x9e94) 0xfffffffffffffdc4#64 (P 0xa0d4) (by decide +kernel)
      (by decide +kernel)) ?_
  -- `__copy_tls`
  generalize hm7 : ((((((((m.write64 (A (C - 16)) (r 29)).write64 (A (C - 8))
      (P 0x9c68)).write32 (A 0x1010f68) ((A 0x800000).setWidth 32)).write64 (A 0x10111f0)
      (A 0)).write64 (A 0x1011200) (A 0)).write64 (A 0x10111f8) (A 8)).write64 (A 0x1010f90)
      (A 0xe0)).write64 (A 0x1010f98) (A 8)) = m7 at f7 c7 ⊢
  have head : m7.read64 (A 0x1010f88) = A 0 := by
    subst hm7
    simp (disch := omega) only [r64_64, r64_32]
    rw [gl64 _ (by omega) (fun c d1 d2 => by unfold Unt; omega)]; exact hd.head
  have cnt : m7.read64 (A 0x1010fa0) = A 0 := by
    subst hm7
    simp (disch := omega) only [r64_64, r64_32]
    rw [gl64 _ (by omega) (fun c d1 d2 => by unfold Unt; omega)]; exact hd.cnt
  have size : m7.read64 (A 0x1010f90) = A 0xe0 := by
    subst hm7
    simp (disch := omega) only [r64_64, r64_64_same]
  have algn : m7.read64 (A 0x1010f98) = A 8 := by
    subst hm7
    exact r64_64_same _ _ _
  have lr7 : m7.read64 (A (C - 8)) = P 0x9c68 := by
    subst hm7
    simp (disch := omega) only [r64_64, r64_32, r64_64_same]
  have fp7 : m7.read64 (A (C - 16)) = r 29 := by
    subst hm7
    simp (disch := omega) only [r64_64, r64_32, r64_64_same]
  have sc : (A (C - 96)).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  have g1 := f7.s64 hb (C - 96) (A (C - 16)) (by omega) (by omega) hC2
  have g2 := g1.s64 hb (C - 88) (P 0xa0d4) (by omega) (by omega) hC2
  refine sxR 0x9e94 _ hrun c7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp_pre 29 30 (-80) (A (C - 96)) (A (C - 88)) (A (C - 16)) (P 0xa0d4) sb
      ((A_neg' (C - 16) 80 _ rfl (by omega)).trans
        (by rw [show C - 16 - 80 = C - 96 by omega]))
      (by rw [show C - 88 = C - 96 + 8 by omega]; exact A_add (C - 96) 8 (by omega))
      (f7.canWrite hb _ 8 (by omega)) (f7.canWrite hb _ 8 (by omega)) q29 rfl rfl rfl rfl) ?_
  have d2 := g2.code hb
  refine sxR 0x9e98 _ hrun d2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 29 .sp 0 (A (C - 96)) 0 (A (C - 96)) rfl rfl rfl (BitVec.add_zero _) rfl) ?_
  have stp2 : ∀ (o : Nat) (mm : Memory), J B C m0 m mm → o + 16 ≤ 80 →
      ∀ x y, J B C m0 m ((mm.write64 (A (C - 96 + o)) x).write64 (A (C - 96 + o + 8)) y) := by
    intro o mm h ho x y
    exact (h.s64 hb (C - 96 + o) x (by omega) (by omega) hC2).s64 hb (C - 96 + o + 8) y
      (by omega) (by omega) hC2
  have g3 := stp2 64 _ g2 (by omega) (r6 25) (r6 26)
  refine sxR 0x9e9c _ hrun d2 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 25 26 (.Offset .sp 0x40) (A (C - 96 + 64)) (A (C - 96 + 64 + 8)) (r6 25) (r6 26) sc
      (am_off _ _ (A (C - 96)) _ rfl (A_add (C - 96) 64 (by omega)))
      (A_add (C - 96 + 64) 8 (by omega)) (g2.canWrite hb _ 8 (by omega))
      (g2.canWrite hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  have d3 := g3.code hb
  refine sxR 0x9ea0 _ hrun d3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 25 0x6000 0x1010000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9ea4 _ hrun d3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 1 (.gpr 25) 0xf78 (A 0x1010000) 0xf78 (A 0x1010f78) rfl rfl rfl rfl rfl) ?_
  have g4 := stp2 16 _ g3 (by omega) (r6 19) (r6 20)
  refine sxR 0x9ea8 _ hrun d3 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 19 20 (.Offset .sp 0x10) (A (C - 96 + 16)) (A (C - 96 + 16 + 8)) (r6 19)
      (r6 20) sc (am_off _ _ (A (C - 96)) _ rfl (A_add (C - 96) 16 (by omega)))
      (A_add (C - 96 + 16) 8 (by omega)) (g3.canWrite hb _ 8 (by omega))
      (g3.canWrite hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  have d4 := g4.code hb
  obtain ⟨v21, h21⟩ : ∃ v, r6 21 = v := ⟨_, rfl⟩
  obtain ⟨v22, h22⟩ : ∃ v, A 8 = v := ⟨_, rfl⟩
  have g5 := stp2 32 _ g4 (by omega) (r6 21) (r6 22)
  refine sxR 0x9eac _ hrun d4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 21 22 (.Offset .sp 0x20) (A (C - 96 + 32)) (A (C - 96 + 32 + 8)) (r6 21)
      (r6 22) sc (am_off _ _ (A (C - 96)) _ rfl (A_add (C - 96) 32 (by omega)))
      (A_add (C - 96 + 32) 8 (by omega)) (g4.canWrite hb _ 8 (by omega))
      (g4.canWrite hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  have d5 := g5.code hb
  refine sxR 0x9eb0 _ hrun d5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_movn 22 0xc7 0 0xffffffffffffff38#64 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9eb4 _ hrun d5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_sub 2 22 0 0 0xfffffffffefeeeb0#64 rfl rfl rfl (by omega)
      (by show 0xffffffffffffff38#64 - A 0x1011088 <<< 0 = 0xfffffffffefeeeb0#64
          decide +kernel) rfl) ?_
  have g6 := stp2 48 _ g5 (by omega) (r6 23) (r6 24)
  refine sxR 0x9eb8 _ hrun d5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 23 24 (.Offset .sp 0x30) (A (C - 96 + 48)) (A (C - 96 + 48 + 8)) (r6 23)
      (r6 24) sc (am_off _ _ (A (C - 96)) _ rfl (A_add (C - 96) 48 (by omega)))
      (A_add (C - 96 + 48) 8 (by omega)) (g5.canWrite hb _ 8 (by omega))
      (g5.canWrite hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  have d6 := g6.code hb
  refine sxR 0x9ebc _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 23 0 (A 0x1011088) rfl rfl rfl rfl) ?_
  -- the frame of `__copy_tls`
  generalize hm9 : ((((((((((m7.write64 (A (C - 96)) (A (C - 16))).write64 (A (C - 88))
      (P 0xa0d4)).write64 (A (C - 96 + 64)) (r6 25)).write64 (A (C - 96 + 64 + 8))
      (r6 26)).write64 (A (C - 96 + 16)) (r6 19)).write64 (A (C - 96 + 16 + 8))
      (r6 20)).write64 (A (C - 96 + 32)) (r6 21)).write64 (A (C - 96 + 32 + 8))
      (r6 22)).write64 (A (C - 96 + 48)) (r6 23)).write64 (A (C - 96 + 48 + 8)) (r6 24)) = m9
    at g6 d6 ⊢
  have rg : ∀ a, 0x100f000 ≤ a → a + 8 ≤ 0x1012000 → m9.read64 (A a) = m7.read64 (A a) := by
    intro a h1 h2
    subst hm9
    simp (disch := omega) only [r64_64]
  have lr9 : m9.read64 (A (C - 88)) = P 0xa0d4 := by
    subst hm9
    simp (disch := omega) only [r64_64, r64_64_same]
  have fp9 : m9.read64 (A (C - 96)) = A (C - 16) := by
    subst hm9
    simp (disch := omega) only [r64_64, r64_64_same]
  have lr9' : m9.read64 (A (C - 8)) = P 0x9c68 := by
    subst hm9
    simp (disch := omega) only [r64_64]; exact lr7
  have fp9' : m9.read64 (A (C - 16)) = r 29 := by
    subst hm9
    simp (disch := omega) only [r64_64]; exact fp7
  refine sxR 0x9ec0 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 19 24 (.Offset (.gpr 1) 0x10) (A 0x1010f88) (A 0x1010f90) (A 0) (A 0xe0) sc
      (am_off _ _ (A 0x1010f78) _ rfl rfl) rfl (g6.canRead hb _ 8 (by omega))
      (g6.canRead hb _ 8 (by omega)) (by rw [rg _ (by omega) (by omega)]; exact head)
      (by rw [rg _ (by omega) (by omega)]; exact size) rfl rfl rfl) ?_
  refine sxR 0x9ec4 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 22 (.Offset (.gpr 1) 0x20) (A 0x1010f98) (A 8) (A 8) sc
      (am_off _ _ (A 0x1010f78) _ rfl rfl) (g6.canRead hb _ 8 (by omega))
      (by show Mem.read64 _ (A 0x1010f98) = _
          rw [rg _ (by omega) (by omega)]; exact algn) rfl rfl rfl) ?_
  refine sxR 0x9ec8 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_subi 22 22 1 1 (A 7) rfl rfl rfl
      (by show A 8 - 1#64 = A 7; decide +kernel) rfl) ?_
  refine sxR 0x9ecc _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_subi 0 24 8 8 (A 0xd8) rfl rfl rfl
      (by show A 0xe0 - 8#64 = A 0xd8; decide +kernel) rfl) ?_
  refine sxR 0x9ed0 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_and 22 22 2 (A 0) rfl rfl rfl
      (by show A 7 &&& 0xfffffffffefeeeb0#64 = A 0; decide +kernel) rfl) ?_
  refine sxR 0x9ed4 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 24 (.Offset (.gpr 1) 0x28) (A 0x1010fa0) (A 0) (A 0) sc
      (am_off _ _ (A 0x1010f78) _ rfl rfl) (g6.canRead hb _ 8 (by omega))
      (by show Mem.read64 _ (A 0x1010fa0) = _
          rw [rg _ (by omega) (by omega)]; exact cnt) rfl rfl rfl) ?_
  refine sxR 0x9ed8 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 22 23 22 0 (A 0x1011088) rfl rfl rfl (by omega)
      (by show A 0x1011088 + A 0 <<< 0 = A 0x1011088; decide +kernel) rfl) ?_
  refine sxR 0x9edc _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 21 (.gpr 22) 0xc8 (A 0x1011088) 0xc8 (A 0x1011150) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9ee0 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_sub 24 0 24 3 (A 0xd8) rfl rfl rfl (by omega)
      (by show A 0xd8 - A 0 <<< 3 = A 0xd8; decide +kernel) rfl) ?_
  refine sxR 0x9ee4 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_add 26 23 24 0 (A 0x1011160) rfl rfl rfl (by omega)
      (by show A 0x1011088 + A 0xd8 <<< 0 = A 0x1011160; decide +kernel) rfl) ?_
  refine sxR 0x9ee8 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 20 (.gpr 26) 8 (A 0x1011160) 8 (A 0x1011168) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9eec _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cbz_t (npc := P 0x9f14) false 19 0x28 rfl
      (by show (A 0 == 0#64) = true; decide +kernel) (by decide +kernel)) ?_
  refine sxR 0x9f14 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 25 (.gpr 25) 0xf78 (A 0x1010000) 0xf78 (A 0x1010f78) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9f18 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 0 22 (A 0x1011088) rfl rfl rfl rfl) ?_
  refine sxR 0x9f1c _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 1 (.Offset (.gpr 25) 0x28) (A 0x1010fa0) (A 0) (A 0) sc
      (am_off _ _ (A 0x1010f78) _ rfl rfl) (g6.canRead hb _ 8 (by omega))
      (by show Mem.read64 _ (A 0x1010fa0) = _
          rw [rg _ (by omega) (by omega)]; exact cnt) rfl rfl rfl) ?_
  have g7 := g6.w64 hb 0x1011160 (A 0) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega) (by unfold Low; omega) hC2
  refine sxR 0x9f20 _ hrun d6 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 1 (.RegOffset (.gpr 23) (.gpr 24) .UXTX 0) (A 0x1011160) (A 0) sc
      (am_reg 23 24 0 (A 0x1011088) (A 0xd8) _ rfl rfl rfl (by
        show extendVal .W64 (A 0xd8) .UXTX 0 = A 0xd8
        decide +kernel) (by decide +kernel))
      (g6.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have d7 := g7.code hb
  have g8 := g7.w64 hb 0x1011148 (A 0x1011160) (by unfold Wr; omega) (by omega)
    (fun c h1 h2 p => by unfold Unt2 at p; omega) (by unfold Low; omega) hC2
  refine sxR 0x9f24 _ hrun d7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_str .X64 26 (.Offset (.gpr 22) 0xc0) (A 0x1011148) (A 0x1011160) sc
      (am_off _ _ (A 0x1011088) _ rfl rfl) (g7.canWrite hb _ 8 (by omega)) rfl rfl rfl) ?_
  simp only [wsX]
  have d8 := g8.code hb
  have rs : ∀ a, B ≤ a → a + 8 ≤ B + 4096 →
      ((m9.write64 (A 0x1011160) (A 0)).write64 (A 0x1011148) (A 0x1011160)).read64 (A a)
        = m9.read64 (A a) := fun a h1 h2 => by
    simp (disch := omega) only [r64_64]
  refine sxR 0x9f28 _ hrun d8 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 19 20 (.Offset .sp 0x10) (A (C - 80)) (A (C - 72)) _ _ sc
      (am_off _ _ (A (C - 96)) _ rfl (by
        rw [show C - 80 = C - 96 + 16 by omega]; exact A_add (C - 96) 16 (by omega)))
      (by rw [show C - 72 = C - 80 + 8 by omega]; exact A_add (C - 80) 8 (by omega))
      (g8.canRead hb _ 8 (by omega)) (g8.canRead hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9f2c _ hrun d8 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 21 22 (.Offset .sp 0x20) (A (C - 64)) (A (C - 56)) _ _ sc
      (am_off _ _ (A (C - 96)) _ rfl (by
        rw [show C - 64 = C - 96 + 32 by omega]; exact A_add (C - 96) 32 (by omega)))
      (by rw [show C - 56 = C - 64 + 8 by omega]; exact A_add (C - 64) 8 (by omega))
      (g8.canRead hb _ 8 (by omega)) (g8.canRead hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9f30 _ hrun d8 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 23 24 (.Offset .sp 0x30) (A (C - 48)) (A (C - 40)) _ _ sc
      (am_off _ _ (A (C - 96)) _ rfl (by
        rw [show C - 48 = C - 96 + 48 by omega]; exact A_add (C - 96) 48 (by omega)))
      (by rw [show C - 40 = C - 48 + 8 by omega]; exact A_add (C - 48) 8 (by omega))
      (g8.canRead hb _ 8 (by omega)) (g8.canRead hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9f34 _ hrun d8 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 25 26 (.Offset .sp 0x40) (A (C - 32)) (A (C - 24)) _ _ sc
      (am_off _ _ (A (C - 96)) _ rfl (by
        rw [show C - 32 = C - 96 + 64 by omega]; exact A_add (C - 96) 64 (by omega)))
      (by rw [show C - 24 = C - 32 + 8 by omega]; exact A_add (C - 32) 8 (by omega))
      (g8.canRead hb _ 8 (by omega)) (g8.canRead hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9f38 _ hrun d8 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp_post 29 30 80 (A (C - 88)) (A (C - 16)) (A (C - 16)) (P 0xa0d4) sc
      (by rw [show A (C - 16) = A (C - 96 + 80) by rw [show C - 96 + 80 = C - 16 by omega]]
          exact A_add (C - 96) 80 (by omega))
      (by rw [show C - 88 = C - 96 + 8 by omega]; exact A_add (C - 96) 8 (by omega))
      (g8.canRead hb _ 8 (by omega)) (g8.canRead hb _ 8 (by omega))
      (by rw [rs _ (by omega) (by omega)]; exact fp9)
      (by rw [rs _ (by omega) (by omega)]; exact lr9) rfl rfl rfl) ?_
  refine sxR 0x9f3c _ hrun d8 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ret (npc := P 0xa0d4) 30 rfl rfl) ?_
  refine sxR 0xa0d4 _ hrun d8 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bl (npc := P 0x9e04) 0xfffffffffffffd30#64 (P 0xa0d8) (by decide +kernel)
      (by decide +kernel)) ?_
  refine init_tp hk hrun hb g8 (C - 16) (by omega) (by omega) (by omega) hC2 _ _ rfl 0xa0d8 rfl
    (fun r9 ps9 m10 g9 keep9 z0 => ?_)
  have hrun' : ({ e with tpidrEl0 := A 0x1011150 } : St).status = .Running := hrun
  have d9 := g9.code hb
  refine sxR 0xa0d8 _ hrun' d9 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_tbz_f (npc := P 0xa0dc) .W32 true 0 31 0xc rfl
      (by show (r9 0).getLsbD 31 = !true; rw [z0]; decide +kernel) (by decide +kernel)) ?_
  have lrA : m10.read64 (A (C - 8)) = P 0x9c68 := by
    rw [keep9 _ (by omega) (by omega), rs _ (by omega) (by omega)]; exact lr9'
  have fpA : m10.read64 (A (C - 16)) = r 29 := by
    rw [keep9 _ (by omega) (by omega), rs _ (by omega) (by omega)]; exact fp9'
  refine sxR 0xa0dc _ hrun' d9 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp_post 29 30 16 (A (C - 8)) (A C) (r 29) (P 0x9c68) sb
      (by rw [show A C = A (C - 16 + 16) by rw [show C - 16 + 16 = C by omega]]
          exact A_add (C - 16) 16 (by omega))
      (by rw [show C - 8 = C - 16 + 8 by omega]; exact A_add (C - 16) 8 (by omega))
      (g9.canRead hb _ 8 (by omega)) (g9.canRead hb _ 8 (by omega)) fpA lrA rfl rfl rfl) ?_
  refine sxR 0xa0e0 _ hrun' d9 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ret (npc := P 0x9c68) 30 rfl rfl) ?_
  exact hQ _ _ _ g9

end Q770
end

section
-- module Solutions.Q807S.Q770.Start12
/-!
# Startup (q770): from `_start` to `main`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

theorem startup_q807s_oai {k : St → St} (hk : KernelOk k) {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    (hev : e.vregs = VRegFile.empty) {B T : Nat} {m0 : Memory} (hb : Base B T m0) (hl : Loaded m0)
    (S n a0 ne len : Nat) (hS : S = B + 4096) (hS16 : S % 16 = 0) (hn : n < 2 ^ 31)
    (hargc : m0.read64 (A S) = A n) (hargv0 : m0.read64 (A (S + 8)) = A a0)
    (ev : Nat → Nat) (henv : ∀ j, j < ne → m0.read64 (A (S + 16 + 8 * n + 8 * j)) = A (ev j) ∧
      ev j ≠ 0 ∧ ev j < 2 ^ 64)
    (hend : m0.read64 (A (S + 16 + 8 * n + 8 * ne)) = A 0)
    (l : List (Nat × Nat)) (AV : Nat) (hAV : AV = S + 16 + 8 * n + 8 * ne + 8)
    (hlT : AV + 16 * l.length + 8 ≤ T)
    (haux : ∀ t (h : t < l.length), m0.read64 (A (AV + 16 * t)) = A (l[t]).1 ∧
      m0.read64 (A (AV + 16 * t + 8)) = A (l[t]).2 ∧ (l[t]).1 ≠ 0 ∧ (l[t]).1 < 2 ^ 64)
    (hauxe : m0.read64 (A (AV + 16 * l.length)) = A 0)
    (ha0 : B + 4096 ≤ a0) (haT : a0 + len + 1 ≤ T) (hz : m0.read8 (A (a0 + len)) = 0#8)
    (F : Nat → Nat) (hF : auxF (fun _ => 0) l = F)
    (f3 : F 3 = 0x1000040) (f4 : F 4 = 56) (f5 : F 5 = 8) (f6 : F 6 = 4096)
    (f12 : F 11 = F 12) (f14 : F 13 = F 14) (f23 : F 23 = 0)
    (r : BitVec 5 → BitVec 64) (ps : PState)
    (hQ : ∀ r' ps' m', Final B S AV m0 m' → r' 0 = A n → r' 1 = A (S + 8) → r' 30 = P 0x9dac →
      Q (mk { e with tpidrEl0 := A 0x1011150 } r' (A (S - 48)) (P 0x704) ps' m')) :
    Reach k (mk e r (A S) (P 0x6c0) ps m0) Q := by
  have hT : T ≤ 2 ^ 48 := hb.hi
  have hlo : 2 ^ 38 ≤ B := hb.lo
  have hfr : B + 4096 ≤ T := hb.fr
  have hST : S + 16 ≤ T := by omega
  refine s1 hrun hb S n a0 hS hST hS16 hn hl.g18 hl.g20 hl.g28 hargc hargv0 r ps
    (fun r1 ps1 m1 st1 q19 q20 q21 q0 q1 q30 => ?_)
  refine s2 hrun hev hb st1 S n a0 ne hS hS16 hn hl.got.environ ev henv hend l AV hAV hlT haux
    hauxe r1 ps1 q0 q1 q19 q20 q21 q30 (fun r2 ps2 m2 aa q20' q21' q4' => ?_)
  rw [hF] at aa
  refine s4 hrun hb hl.got S n a0 len AV F hS hS16 f6 ha0 haT hz aa r2 ps2 q20' q21' q4'
    (fun r3 ps3 m3 aa3 page r30 r330 => ?_)
  have hC : S - 448 = B + 3648 := by omega
  refine static_tls hk hrun hb hl.hdr hl.dat (S - 448) (S - 352) hC (by omega) (by omega) aa3.ok
    aa3.keep ?_ ?_ ?_ r3 ps3 r30 r330 (fun r4 ps4 m4 j4 => ?_)
  · rw [show S - 352 + 24 = S - 448 + 96 + 8 * 3 by omega, aa3.aux 3 (by omega), f3]
  · rw [show S - 352 + 32 = S - 448 + 96 + 8 * 4 by omega, aa3.aux 4 (by omega), f4]
  · rw [show S - 352 + 40 = S - 448 + 96 + 8 * 5 by omega, aa3.aux 5 (by omega), f5]
  -- the rest of `__init_libc`
  generalize hC' : S - 448 = C at *
  have sc : (A C).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  have hrun' : ({ e with tpidrEl0 := A 0x1011150 } : St).status = .Running := hrun
  have h4 := j4.code hb
  have rd : ∀ o a j, j < 38 → a = C + o → o = 96 + 8 * j → m4.read64 (A a) = A (F j) :=
    fun o a j hj ha ho => by
      rw [j4.up a (Or.inl (by omega)) (by omega), ha, ho,
        show C + (96 + 8 * j) = C + 96 + 8 * j by omega]
      exact aa3.aux j hj
  refine sxR 0x9c68 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 0 (.Offset .sp 0x128) (A (C + 296)) (A (F 25)) (A (F 25)) sc
      (am_off _ _ (A C) _ rfl (A_add C 296 (by omega))) (j4.canRead hb _ 8 (by omega))
      (rd 296 _ 25 (by omega) rfl rfl) rfl rfl rfl) ?_
  refine sxR 0x9c6c _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bl (npc := P 0x9b58) 0xfffffffffffffeec#64 (P 0x9c70) (by decide +kernel)
      (by decide +kernel)) ?_
  refine sxR 0x9b58 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ret (npc := P 0x9c70) 30 rfl rfl) ?_
  refine sxR 0x9c70 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 1 0 (.Offset .sp 0xb8) (A (C + 184)) (A (C + 192)) (A (F 11)) (A (F 12)) sc
      (am_off _ _ (A C) _ rfl (A_add C 184 (by omega))) (A_add (C + 184) 8 (by omega))
      (j4.canRead hb _ 8 (by omega)) (j4.canRead hb _ 8 (by omega))
      (rd 184 _ 11 (by omega) rfl rfl) (rd 192 _ 12 (by omega) rfl rfl) rfl rfl rfl) ?_
  refine sxR 0x9c74 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmp 1 0 (A (F 11)) (A (F 12)) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9c78 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0x9cc8) .EQ 0x50
      ((cond_eq _ _).trans (decide_eq_true (by rw [f12]))) (by decide +kernel)) ?_
  refine sxR 0x9cc8 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 1 0 (.Offset .sp 0xc8) (A (C + 200)) (A (C + 208)) (A (F 13)) (A (F 14)) sc
      (am_off _ _ (A C) _ rfl (A_add C 200 (by omega))) (A_add (C + 200) 8 (by omega))
      (j4.canRead hb _ 8 (by omega)) (j4.canRead hb _ 8 (by omega))
      (rd 200 _ 13 (by omega) rfl rfl) (rd 208 _ 14 (by omega) rfl rfl) rfl rfl rfl) ?_
  refine sxR 0x9ccc _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmp 1 0 (A (F 13)) (A (F 14)) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9cd0 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_f (npc := P 0x9cd4) .NE 0xffffffffffffffac#64
      ((cond_ne _ _).trans (by rw [f14]; simp)) (by decide +kernel)) ?_
  refine sxR 0x9cd4 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 0 (.Offset .sp 0x118) (A (C + 280)) (A (F 23)) (A (F 23)) sc
      (am_off _ _ (A C) _ rfl (A_add C 280 (by omega))) (j4.canRead hb _ 8 (by omega))
      (rd 280 _ 23 (by omega) rfl rfl) rfl rfl rfl) ?_
  refine sxR 0x9cd8 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cbz_f (npc := P 0x9cdc) true 0 0xffffffffffffffa4#64 rfl
      (by show (A (F 23) == 0#64) = true; rw [f23]; decide +kernel) (by decide +kernel)) ?_
  refine sxR 0x9cdc _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_b (npc := P 0x9d24) 0x48 (by decide +kernel)) ?_
  have sv : ∀ o v, o + 8 ≤ 40 → m3.read64 (A (C + o)) = v → m4.read64 (A (C + o)) = v :=
    fun o v ho h => by rw [j4.up _ (Or.inl (by omega)) (by omega)]; exact h
  refine sxR 0x9d24 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 19 20 (.Offset .sp 0x10) (A (C + 16)) (A (C + 24)) (A (S + 8)) (A n) sc
      (am_off _ _ (A C) _ rfl (A_add C 16 (by omega))) (A_add (C + 16) 8 (by omega))
      (j4.canRead hb _ 8 (by omega)) (j4.canRead hb _ 8 (by omega))
      (sv 16 _ (by omega) aa3.saved.x19) (sv 24 _ (by omega) aa3.saved.x20) rfl rfl rfl) ?_
  refine sxR 0x9d28 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 21 (.Offset .sp 0x20) (A (C + 32)) (P 0x704) (P 0x704) sc
      (am_off _ _ (A C) _ rfl (A_add C 32 (by omega))) (j4.canRead hb _ 8 (by omega))
      (sv 32 _ (by omega) aa3.saved.x21) rfl rfl rfl) ?_
  refine sxR 0x9d2c _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp_post 29 30 0x190 (A (C + 8)) (A (S - 48)) _ (P 0x9ddc) sc
      (by rw [show S - 48 = C + 400 by omega]; exact A_add C 400 (by omega))
      (A_add C 8 (by omega)) (j4.canRead hb _ 8 (by omega)) (j4.canRead hb _ 8 (by omega))
      rfl (sv 8 _ (by omega) aa3.saved.lr) rfl rfl rfl) ?_
  refine sxR 0x9d30 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ret (npc := P 0x9ddc) 30 rfl rfl) ?_
  -- `__libc_start_main`
  have sa : (A (S - 48)).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  refine sxR 0x9ddc _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 2 19 (A (S + 8)) rfl rfl rfl rfl) ?_
  refine sxR 0x9de0 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov32 1 20 (A n) rfl rfl (w32_A n (by omega)) rfl) ?_
  refine sxR 0x9de4 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 0 21 (P 0x704) rfl rfl rfl rfl) ?_
  refine sxR 0x9de8 _ hrun' h4 (by omega) (by decide +kernel) (by rfl) (fun os => ex_nop rfl) ?_
  refine sxR 0x9dec _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr false 3 0xffffffffffffff88#64 0x100ad74 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9df0 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 19 20 (.Offset .sp 0x10) (A (S - 32)) (A (S - 24)) _ _ sa
      (am_off _ _ (A (S - 48)) _ rfl (by
        rw [show S - 32 = S - 48 + 16 by omega]; exact A_add (S - 48) 16 (by omega)))
      (by rw [show S - 24 = S - 32 + 8 by omega]; exact A_add (S - 32) 8 (by omega))
      (j4.canRead hb _ 8 (by omega)) (j4.canRead hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9df4 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 16 3 (A 0x100ad74) rfl rfl rfl rfl) ?_
  refine sxR 0x9df8 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 21 (.Offset .sp 0x20) (A (S - 16)) _ _ sa
      (am_off _ _ (A (S - 48)) _ rfl (by
        rw [show S - 16 = S - 48 + 32 by omega]; exact A_add (S - 48) 32 (by omega)))
      (j4.canRead hb _ 8 (by omega)) rfl rfl rfl rfl) ?_
  refine sxR 0x9dfc _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp_post 29 30 0x30 (A (S - 40)) (A S) _ _ sa
      (by rw [show A S = A (S - 48 + 48) by rw [show S - 48 + 48 = S by omega]]
          exact A_add (S - 48) 48 (by omega))
      (by rw [show S - 40 = S - 48 + 8 by omega]; exact A_add (S - 48) 8 (by omega))
      (j4.canRead hb _ 8 (by omega)) (j4.canRead hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9e00 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_br (npc := P 0x9d74) 16 rfl (by show A 0x100ad74 = P 0x9d74; decide +kernel)) ?_
  -- `libc_start_main_stage2`
  have s0 : (A S).toNat % 16 = 0 := sp16 _ (by omega) hS16
  refine sxR 0x9d74 _ hrun' h4 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp_pre 29 30 (-48) (A (S - 48)) (A (S - 40)) _ _ s0
      ((A_neg' S 48 _ rfl (by omega)).trans rfl)
      (by rw [show S - 40 = S - 48 + 8 by omega]; exact A_add (S - 48) 8 (by omega))
      (j4.canWrite hb _ 8 (by omega)) (j4.canWrite hb _ 8 (by omega)) rfl rfl rfl rfl rfl) ?_
  -- from here on only the stack below `S` is written
  have W : ∀ (mm : Memory) (a : Nat) (v : BitVec 64), Final B S AV m0 mm → B ≤ a →
      a + 8 ≤ S → Final B S AV m0 (mm.write64 (A a) v) := by
    intro mm a v h h1 h2
    refine ⟨h.ok.w64 hb a v (Or.inl ⟨h1, by omega⟩), ?_, fun c c1 c2 => ?_, ?_, ?_⟩
    · exact h.keep.out (out64 mm a v (by omega)) (fun c d1 d2 p => by unfold Unt2 Unt at p; omega)
    · rw [r64_64 _ _ _ _ (by omega) c2 (by omega)]; exact h.stack c c1 c2
    · rw [r64_64 _ _ _ _ (by omega) (by omega) (by omega)]; exact h.auxv
    · rw [r64_64 _ _ _ _ (by omega) (by omega) (by omega)]; exact h.page
  have fin4 : Final B S AV m0 m4 := by
    refine ⟨j4.ok, j4.keep, fun c c1 c2 => ?_, ?_, ?_⟩
    · rw [j4.up c (Or.inl (by omega)) c2]
      refine aa3.keep.r64 c c2 (fun d d1 d2 => by unfold Unt; omega)
    · rw [j4.up _ (Or.inr (Or.inl rfl)) (by omega)]; exact aa3.auxv
    · rw [j4.up _ (Or.inr (Or.inr rfl)) (by omega)]; exact page
  have F1 : ∀ v1 v2, Final B S AV m0 ((m4.write64 (A (S - 48)) v1).write64 (A (S - 40)) v2) :=
    fun v1 v2 => W _ _ _ (W _ _ _ fin4 (by omega) (by omega)) (by omega) (by omega)
  have sa' := sa
  generalize hm5 : (m4.write64 (A (S - 48)) _).write64 (A (S - 40)) _ = m5
  have fin5 : Final B S AV m0 m5 := by rw [← hm5]; exact F1 _ _
  clear hm5
  have h5 := fin5.ok.code hb
  refine sxR 0x9d78 _ hrun' h5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 29 .sp 0 (A (S - 48)) 0 (A (S - 48)) rfl rfl rfl (BitVec.add_zero _) rfl) ?_
  have fin6 : ∀ v1 v2, Final B S AV m0
      ((m5.write64 (A (S - 16)) v1).write64 (A (S - 8)) v2) :=
    fun v1 v2 => W _ _ _ (W _ _ _ fin5 (by omega) (by omega)) (by omega) (by omega)
  refine sxR 0x9d7c _ hrun' h5 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 21 22 (.Offset .sp 0x20) (A (S - 16)) (A (S - 8)) _ _ sa
      (am_off _ _ (A (S - 48)) _ rfl (by
        rw [show S - 16 = S - 48 + 32 by omega]; exact A_add (S - 48) 32 (by omega)))
      (by rw [show S - 8 = S - 16 + 8 by omega]; exact A_add (S - 16) 8 (by omega))
      (fin5.ok.canWrite hb _ 8 (by omega)) (fin5.ok.canWrite hb _ 8 (by omega))
      rfl rfl rfl rfl rfl) ?_
  generalize hm7 : (m5.write64 (A (S - 16)) _).write64 (A (S - 8)) _ = m7
  have fin7 : Final B S AV m0 m7 := by rw [← hm7]; exact fin6 _ _
  clear hm7
  have h7 := fin7.ok.code hb
  refine sxR 0x9d80 _ hrun' h7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addx 22 2 1 (A (8 * n)) (A (S + 8 + 8 * n)) rfl rfl rfl (extend_sxtw3 n hn)
      (A_add_A _ _) rfl) ?_
  refine sxR 0x9d84 _ hrun' h7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 21 0 (P 0x704) rfl rfl rfl rfl) ?_
  refine sxR 0x9d88 _ hrun' h7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 22 (.gpr 22) 8 (A (S + 8 + 8 * n)) 8 (A (S + 16 + 8 * n)) rfl rfl rfl
      (by rw [show S + 16 + 8 * n = S + 8 + 8 * n + 8 by omega]
          exact A_add (S + 8 + 8 * n) 8 (by omega)) rfl) ?_
  have fin8 : ∀ v1 v2, Final B S AV m0
      ((m7.write64 (A (S - 32)) v1).write64 (A (S - 24)) v2) :=
    fun v1 v2 => W _ _ _ (W _ _ _ fin7 (by omega) (by omega)) (by omega) (by omega)
  refine sxR 0x9d8c _ hrun' h7 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 19 20 (.Offset .sp 0x10) (A (S - 32)) (A (S - 24)) _ _ sa
      (am_off _ _ (A (S - 48)) _ rfl (by
        rw [show S - 32 = S - 48 + 16 by omega]; exact A_add (S - 48) 16 (by omega)))
      (by rw [show S - 24 = S - 32 + 8 by omega]; exact A_add (S - 32) 8 (by omega))
      (fin7.ok.canWrite hb _ 8 (by omega)) (fin7.ok.canWrite hb _ 8 (by omega))
      rfl rfl rfl rfl rfl) ?_
  generalize hm9 : (m7.write64 (A (S - 32)) _).write64 (A (S - 24)) _ = m9
  have fin9 : Final B S AV m0 m9 := by rw [← hm9]; exact fin8 _ _
  clear hm9
  have h9 := fin9.ok.code hb
  refine sxR 0x9d90 _ hrun' h9 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov32 19 1 (A n) rfl rfl (w32_A n (by omega)) rfl) ?_
  refine sxR 0x9d94 _ hrun' h9 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 20 2 (A (S + 8)) rfl rfl rfl rfl) ?_
  refine sxR 0x9d98 _ hrun' h9 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bl (npc := P 0x9d34) 0xffffffffffffff9c#64 (P 0x9d9c) (by decide +kernel)
      (by decide +kernel)) ?_
  -- `libc_start_init`
  have sb : (A (S - 80)).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  have sc' : (A (S - 96)).toNat % 16 = 0 := sp16 _ (by omega) (by omega)
  have fin10 := W _ (S - 72) (P 0x9d9c) (W _ (S - 80) (A (S - 48)) fin9 (by omega) (by omega))
    (by omega) (by omega)
  refine sxR 0x9d34 _ hrun' h9 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp_pre 29 30 (-32) (A (S - 80)) (A (S - 72)) (A (S - 48)) (P 0x9d9c) sa
      ((A_neg' (S - 48) 32 _ rfl (by omega)).trans (by rw [show S - 48 - 32 = S - 80 by omega]))
      (by rw [show S - 72 = S - 80 + 8 by omega]; exact A_add (S - 80) 8 (by omega))
      (fin9.ok.canWrite hb _ 8 (by omega)) (fin9.ok.canWrite hb _ 8 (by omega))
      rfl rfl rfl rfl rfl) ?_
  have h10 := fin10.ok.code hb
  refine sxR 0x9d38 _ hrun' h10 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 29 .sp 0 (A (S - 80)) 0 (A (S - 80)) rfl rfl rfl (BitVec.add_zero _) rfl) ?_
  have fin11 := W _ (S - 56) (A (S + 8)) (W _ (S - 64) (A n) fin10 (by omega) (by omega))
    (by omega) (by omega)
  refine sxR 0x9d3c _ hrun' h10 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp 19 20 (.Offset .sp 0x10) (A (S - 64)) (A (S - 56)) (A n) (A (S + 8)) sb
      (am_off _ _ (A (S - 80)) _ rfl (by
        rw [show S - 64 = S - 80 + 16 by omega]; exact A_add (S - 80) 16 (by omega)))
      (by rw [show S - 56 = S - 64 + 8 by omega]; exact A_add (S - 64) 8 (by omega))
      (fin10.ok.canWrite hb _ 8 (by omega)) (fin10.ok.canWrite hb _ 8 (by omega))
      rfl rfl rfl rfl rfl) ?_
  have h11 := fin11.ok.code hb
  refine sxR 0x9d40 _ hrun' h11 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 19 0x5000 0x100f000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9d44 _ hrun' h11 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_adr true 20 0x5000 0x100f000 rfl (by decide +kernel) rfl) ?_
  refine sxR 0x9d48 _ hrun' h11 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bl (npc := P 0xddf0) 0x40a8 (P 0x9d4c) (by decide +kernel) (by decide +kernel))
    ?_
  -- `_init`
  have fin12 := W _ (S - 88) (P 0x9d4c) (W _ (S - 96) (A (S - 80)) fin11 (by omega) (by omega))
    (by omega) (by omega)
  refine sxR 0xddf0 _ hrun' h11 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_stp_pre 29 30 (-16) (A (S - 96)) (A (S - 88)) (A (S - 80)) (P 0x9d4c) sb
      ((A_neg' (S - 80) 16 _ rfl (by omega)).trans (by rw [show S - 80 - 16 = S - 96 by omega]))
      (by rw [show S - 88 = S - 96 + 8 by omega]; exact A_add (S - 96) 8 (by omega))
      (fin11.ok.canWrite hb _ 8 (by omega)) (fin11.ok.canWrite hb _ 8 (by omega))
      rfl rfl rfl rfl rfl) ?_
  have h12 := fin12.ok.code hb
  refine sxR 0xddf4 _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_addi 29 .sp 0 (A (S - 96)) 0 (A (S - 96)) rfl rfl rfl (BitVec.add_zero _) rfl) ?_
  refine sxR 0xddf8 _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp_post 29 30 16 (A (S - 88)) (A (S - 80)) (A (S - 80)) (P 0x9d4c) sc'
      (by rw [show A (S - 80) = A (S - 96 + 16) by rw [show S - 96 + 16 = S - 80 by omega]]
          exact A_add (S - 96) 16 (by omega))
      (by rw [show S - 88 = S - 96 + 8 by omega]; exact A_add (S - 96) 8 (by omega))
      (fin12.ok.canRead hb _ 8 (by omega)) (fin12.ok.canRead hb _ 8 (by omega))
      (by simp (disch := omega) only [r64_64, r64_64_same])
      (by simp (disch := omega) only [r64_64_same]) rfl rfl rfl) ?_
  refine sxR 0xddfc _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ret (npc := P 0x9d4c) 30 rfl rfl) ?_
  -- the empty `init_array`
  have gg : ∀ a, 0x100f000 ≤ a → a + 8 ≤ 0x1010000 → ∀ mm, Final B S AV m0 mm →
      mm.read64 (A a) = m0.read64 (A a) := fun a h1 h2 mm h =>
    h.keep.r64 a (by omega) (fun c d1 d2 => by unfold Unt2 Unt; omega)
  refine sxR 0x9d4c _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 19 (.Offset (.gpr 19) 0xe58) (A 0x100fe58) (A 0x1000000)
      (A 0x1000000) sb (am_off _ _ (A 0x100f000) _ rfl rfl)
      (fin12.ok.canRead hb _ 8 (by omega))
      (by show Mem.read64 _ (A 0x100fe58) = _
          rw [gg _ (by omega) (by omega) _ fin12]; exact hl.g58) rfl rfl rfl) ?_
  refine sxR 0x9d50 _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldr .W64 .X64 20 (.Offset (.gpr 20) 0xe60) (A 0x100fe60) (A 0x1000000)
      (A 0x1000000) sb (am_off _ _ (A 0x100f000) _ rfl rfl)
      (fin12.ok.canRead hb _ 8 (by omega))
      (by show Mem.read64 _ (A 0x100fe60) = _
          rw [gg _ (by omega) (by omega) _ fin12]; exact hl.g60) rfl rfl rfl) ?_
  refine sxR 0x9d54 _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_cmp 19 20 (A 0x1000000) (A 0x1000000) rfl rfl rfl rfl rfl) ?_
  refine sxR 0x9d58 _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_bcond_t (npc := P 0x9d68) .CS 0x10 (by decide +kernel) (by decide +kernel)) ?_
  refine sxR 0x9d68 _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp 19 20 (.Offset .sp 0x10) (A (S - 64)) (A (S - 56)) (A n) (A (S + 8)) sb
      (am_off _ _ (A (S - 80)) _ rfl (by
        rw [show S - 64 = S - 80 + 16 by omega]; exact A_add (S - 80) 16 (by omega)))
      (by rw [show S - 56 = S - 64 + 8 by omega]; exact A_add (S - 64) 8 (by omega))
      (fin12.ok.canRead hb _ 8 (by omega)) (fin12.ok.canRead hb _ 8 (by omega))
      (by simp (disch := omega) only [r64_64, r64_64_same])
      (by simp (disch := omega) only [r64_64, r64_64_same]) rfl rfl rfl) ?_
  refine sxR 0x9d6c _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ldp_post 29 30 32 (A (S - 72)) (A (S - 48)) (A (S - 48)) (P 0x9d9c) sb
      (by rw [show A (S - 48) = A (S - 80 + 32) by rw [show S - 80 + 32 = S - 48 by omega]]
          exact A_add (S - 80) 32 (by omega))
      (by rw [show S - 72 = S - 80 + 8 by omega]; exact A_add (S - 80) 8 (by omega))
      (fin12.ok.canRead hb _ 8 (by omega)) (fin12.ok.canRead hb _ 8 (by omega))
      (by simp (disch := omega) only [r64_64, r64_64_same])
      (by simp (disch := omega) only [r64_64, r64_64_same]) rfl rfl rfl) ?_
  refine sxR 0x9d70 _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_ret (npc := P 0x9d9c) 30 rfl rfl) ?_
  refine sxR 0x9d9c _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 2 22 (A (S + 16 + 8 * n)) rfl rfl rfl rfl) ?_
  refine sxR 0x9da0 _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov 1 20 (A (S + 8)) rfl rfl rfl rfl) ?_
  refine sxR 0x9da4 _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_mov32 0 19 (A n) rfl rfl (w32_A n (by omega)) rfl) ?_
  refine sxR 0x9da8 _ hrun' h12 (by omega) (by decide +kernel) (by rfl)
    (fun os => ex_blr (npc := P 0x704) 21 (P 0x9dac) rfl rfl (by decide +kernel)) ?_
  exact Reach.done (hQ _ _ _ fin12 rfl rfl rfl)

end Q770
end

theorem solution : type_of% @Q770.startup_q807s_oai := @Q770.startup_q807s_oai
