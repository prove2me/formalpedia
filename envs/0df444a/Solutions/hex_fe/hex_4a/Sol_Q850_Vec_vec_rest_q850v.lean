-- Prove2me | solution 1 for Q850.Vec.vec_rest_q850v
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T21:39:35.439472+00:00
-- url     : https://prove2.me/submissions/e3bb27ce-7dfd-4138-8c22-31f4591ce94d

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_54.hex_0b.Def_Q850V000
import Theorems.hex_e7.hex_15.Thm_ChachaPolyCt_ioOk
import Theorems.hex_bb.hex_58.Thm_ChachaPolyCt_startOk_and_exitOk_v2
import Theorems.hex_29.hex_0d.Thm_Q850_Vec_vr_frees_q850v
import Theorems.hex_3a.hex_da.Thm_Q850_Vec_vr_list1_q850v
import Theorems.hex_9d.hex_99.Thm_Q850_Vec_vr_list2_pf_q850v
import Theorems.hex_20.hex_a1.Thm_Q850_Vec_vr_sec_pf2_q850v

section
-- module Solutions.Q850V3.Q810D.Q786.Common
/-!
# q786 (copied from q771): determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

set_option maxRecDepth 100000

namespace Q786

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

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

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Mem
/-!
# q786 (copied from q771): reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write32_off (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Off x a 4) :
    (m.write32 a v).read8 x = m.read8 x := by
  unfold Mem.write32
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 7) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 6) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 5) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 4) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h4 : i < 32
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h5 : i < 40
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h6 : i < 48
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h7 : i < 56
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  unfold Mem.read64 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes64 v

theorem bytes32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read32_write32_same (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  unfold Mem.read32 Mem.write32
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes32 v

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

theorem read64_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 8 a 4) :
    (m.write32 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.TExec
/-!
# q786: lockstep execution of two runs to an arbitrary stop (the driver's token)

`TReach k St S Q`: the two states `S false`, `S true` run, each to the first state where its stop
`St b` holds, with constant-time equivalent effect traces, to states satisfying `Q`. This is
q771's `Reach` (calls, stop `NStop`) with the stop a parameter, so that `main`'s token code, which
stops at `TokStop` and runs inside `main`, can be executed the same way.

- `TReach.done`, `tstep` (one instruction, the same in both runs, same clean effects), `tstepA`
  (no effects of its own), `tstepLdr`, `tstepStr`;
- `treach_call`: an inner call under its `CtCallOut` contract (its `StaysNested` keeps its states
  off any stop whose running states are in `main`);
- `ctRun_of_treach`: the `CtRun` of the code from `entry` to `stop`, from `TReach` of every
  admissible pair.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

theorem ctTraceEquiv_append {a b c d : List Effect} (h1 : ctTraceEquiv a b)
    (h2 : ctTraceEquiv c d) : ctTraceEquiv (a ++ c) (b ++ d) := by
  obtain ⟨t, ha, hb⟩ := h1
  obtain ⟨u, hc, hd⟩ := h2
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ha hc, app _ _ _ _ hb hd⟩

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) :=
  ctTraceEquiv_append (ctTraceEquiv_of_clean hc) h

variable {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
  {Q : (Bool → State) → Prop}

theorem _root_.ChachaPolyCt.DrvTok.TReach.done (hs : ∀ b, St b (S b)) (h : Q S) : TReach k St S Q :=
  ⟨fun _ => [], S, fun b => .here (hs b), ⟨[], rfl, rfl⟩, h⟩

/-- One instruction, the same in both runs, with the same clean effects. -/
theorem tstep (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, ctTraceEquiv_prefix hcl' hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
    rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
  have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [he b, hpc b]
  rw [← e]
  exact .step (hns b) hstep (hr b)

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

/-- A DIT-covered instruction without effects of its own. -/
theorem tstepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  refine tstep pcv o i [] f hdec ha ho h4 hi hg hpc hns hx (fun b => ?_) clean_nil h
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

/-- A load from readable memory, the same address in both runs. -/
theorem tstepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : TReach k St (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read _ _) h
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-- A store to writable memory, the same address in both runs. -/
theorem tstepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : TReach k St (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_write _ _) h
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

/-! ## Inner calls -/

theorem step_running' {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running' hs)) hs (ih h2)

theorem runTo_of_reaches {prog : Program} {stop : State → Prop} {s : State} {tr : List Effect}
    (h : StepReachesTrace prog (fun s _ => stop s) s tr) :
    ∃ t a, RunTo prog stop s t a := by
  induction h with
  | here h => exact ⟨_, _, .here h⟩
  | @step s _ _ hp _ ih =>
    by_cases c : stop s
    · exact ⟨_, _, .here c⟩
    obtain ⟨s', hs⟩ := hp
    obtain ⟨t, a, r⟩ := ih s' hs
    exact ⟨t, _, .step c hs r⟩

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A run to `CallStop` that stays nested is a run to `NStop`. -/
theorem nrun_of_staysNested {prog : Program} {t v : State} {tr : List Effect}
    (hn : StaysNested prog t) (h : RunTo prog (CallStop t) t v tr) :
    RunTo prog (NStop t) t v tr := by
  have := hn v tr h
  -- `StaysNested`'s stop is literally `NStop t`
  exact this

/-- An inner call made by both runs at `T` under the contract `hc`, its admissible pair: the
callee runs to its return (or the end of the process) without meeting the outer stop, and the
outer runs continue from there. -/
theorem treach_call {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {T : Bool → State}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, ImageLoaded (T b)) (hns : ∀ b, ¬ CallStop (T b) (T b))
    (hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites entry ∧ Pre p (T b))
    (hlow : LowEq (secIn p) (T false) (T true))
    (hst : ∀ b, MainStop (St b) (T b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨hrun1, hnest⟩ := hc
  obtain ⟨-, hall⟩ := hrun1 p (T false) (T true) (hpc false) (hrun false) (hil false)
    (hil true) (hns false) (hns true) (hpre false) (hpre true) hlow
  -- each run exists (the contract's reachability, at the pair `(T b, T b)`)
  have hex : ∀ b, ∃ U tr, RunTo (kernelProgram k) (CallStop (T b)) (T b) U tr := fun b =>
    runTo_of_reaches (hrun1 p (T b) (T b) (hpc b) (hrun b) (hil b) (hil b) (hns b) (hns b)
      (hpre b) (hpre b) (lowEq_refl _ _)).1
  obtain ⟨U0, tr0, r0⟩ := hex false
  obtain ⟨U1, tr1, r1⟩ := hex true
  obtain ⟨heq, hil0, hil1, w, hlowU, hp0, hp1⟩ := hall U0 U1 tr0 tr1 r0 r1
  let U : Bool → State := fun b => if b then U1 else U0
  let trs : Bool → List Effect := fun b => if b then tr1 else tr0
  have rU : ∀ b, RunTo (kernelProgram k) (CallStop (T b)) (T b) (U b) (trs b) := by
    intro b; cases b
    · exact r0
    · exact r1
  obtain ⟨tr', S', hr', hcl', hq'⟩ := h w U (fun b => runTo_stop (rU b))
    (fun b => by cases b <;> assumption) hlowU (fun b => by cases b <;> assumption)
  refine ⟨fun b => trs b ++ tr' b, S', fun b => ?_, ctTraceEquiv_append heq hcl', hq'⟩
  have hn := hnest p (T b) (hpc b) (hrun b) (hil b) (hns b) (hpre b)
  refine runTo_compose (nrun_of_staysNested hn (rU b)) (fun u hu hr hs => ?_) (hr' b)
  rcases hst b u hs hr with hm | hsp
  · exact hu (Or.inr (Or.inr hm))
  · exact hu (Or.inr (Or.inl hsp))

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Dispatch
/-!
# q786: leaf calls from `main` inside a token (the dispatch chain's `strncmp`/`strcmp`)

`CallInv env p s₀ S R`: both runs at `main`'s stack pointer, the image loaded, the shared
environment, memory changed since the token's entry `s₀` only in the scratch stack and the extra
bytes `R` (permissions and VM metadata not at all), the operating-system state and the thread
pointer unchanged, and the two runs low-equivalent for the token's secrets.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem metaReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) : m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p, v⟩, c⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, c'⟩ <;>
    rw [h1] at hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  rw [hv]

theorem isRw_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp.trans h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem isReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) : IsReadable m' a :=
  ⟨by rw [hp]; exact h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem lowEq_mono {S T : Secrets} {s₁ s₂ : State} (hs : S.Sub T) (h : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hl, hh, hf, hp, hv, hm, rest⟩ := h
  obtain ⟨sr, sl, sh, sf, sm⟩ := hs
  exact ⟨fun i hi => hr i (fun h => hi (sr i h)), fun i hi => hl i (fun h => hi (sl i h)),
    fun i hi => hh i (fun h => hi (sh i h)), fun hi => hf (fun h => hi (sf h)), hp, hv,
    fun a ha => hm a (fun h => ha (sm a h)), rest⟩

/-- Registers outside `S`'s secret ones that hold equal values may be made public. -/
theorem lowEq_pubRegs {S : Secrets} {s₁ s₂ : State} (P : BitVec 5 → Prop)
    (hP : ∀ i, P i → s₁.regs.read i = s₂.regs.read i) (h : LowEq S s₁ s₂) :
    LowEq { S with regs := fun i => S.regs i ∧ ¬ P i } s₁ s₂ := by
  obtain ⟨hr, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases hp : P i
  · exact hP i hp
  · exact hr i (fun h => hi ⟨h, hp⟩)

theorem inWritableImage_inImage {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h
  unfold InImage InRange
  have e1 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e2 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  have e3 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1, e2] at h; rw [e3]
  omega

/-- `EnvOk` survives a call that keeps the environment. -/
theorem envOk_of_kept {s₀ s : State} (h : EnvOk s₀) (hk : EnvKept s₀ s) : EnvOk s :=
  ⟨hk.1.trans h.1, fun a ha =>
    isRw_of_pv (hk.2.1 a (inWritableImage_inImage ha)).1 (hk.2.1 a (inWritableImage_inImage ha)).2
      (h.2.1 a ha),
   fun a ha => (hk.2.2 a (Or.inr (Or.inr (Or.inl ha)))).trans (h.2.2 a ha)⟩

theorem memFrame_trans {A B : BitVec 64 → Prop} {s₁ s₂ s₃ : State} (h1 : MemFrame A s₁ s₂)
    (h2 : MemFrame B s₂ s₃) : MemFrame (fun a => A a ∨ B a) s₁ s₃ := by
  intro a ha
  have a1 := h1 a (fun h => ha (Or.inl h))
  have a2 := h2 a (fun h => ha (Or.inr h))
  exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.trans a1.2.2⟩

theorem memFrame_mono {A B : BitVec 64 → Prop} {s₁ s₂ : State} (h : MemFrame A s₁ s₂)
    (hab : ∀ a, A a → B a) : MemFrame B s₁ s₂ :=
  fun a ha => h a (fun h' => ha (hab a h'))

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Frame
/-!
# q786: `DrvMem` survives code that writes only `main`'s frame and the scratch stack

`drvMem_of_frame`: from `DrvMem` at `s₀`, a later state with the same permissions, VM metadata,
operating-system state, thread pointer and stack pointer, whose bytes differ only in `main`'s frame
and the scratch stack below it, satisfies `DrvMem` for the same parameter. (The representations
`HInv` and `EInv` are carried by the families' `frame` clauses.) This covers every stretch of a
token between calls that change other memory: `main`'s own stores to its locals, and leaf calls
that write only their own stack.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem toNat_add_ofNat (a : BitVec 64) (j : Nat) (h : a.toNat + j < 2 ^ 64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem readLe_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readLe m' a n = readLe m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos _)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h0
    show (m'.read8 a).toNat + 256 * readLe m' (a + 1#64) n =
      (m.read8 a).toNat + 256 * readLe m (a + 1#64) n
    rw [h0, ih (fun j hj => ?_)]
    rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]]
    exact h (j + 1) (by omega)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

theorem hooks_image {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [OsslHookBytes, InRange, InImage, osslHooksAddr, BitVec.toNat_ofNat] at *
  omega

theorem exitBytes_image {a : BitVec 64} (h : ExitBytes a) : InImage a := by
  simp only [ExitBytes, ExitStatics, InRange, InImage, finiBoundsAddr, oflHeadAddr, oflLockAddr,
    stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr, libcAddr, BitVec.reduceAdd,
    BitVec.toNat_ofNat] at *
  omega

/-- A byte at offset `j < n` of a range `[x, x + n)` that does not wrap. -/
theorem inRange_off (x : BitVec 64) (n j : Nat) (hj : j < n) (hx : x.toNat + n ≤ 2 ^ 64) :
    InRange x n (x + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [toNat_add_ofNat x j (by omega)]
  omega

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Steps
/-!
# q786: the effects of the register and branch instructions `main`'s dispatch uses
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem exec_movx (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, shift64]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn]
  rw [addWC_add]

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_cbz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 false (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, Bool.false_eq_true]; rfl

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Probe
/-!
# q786: one probe of `main`'s dispatch chain

`mov x0, x27; adrp x1, 0x1000000; add x1, x1, #lit; mov w2, #n; bl strncmp; cbz w0, target`:
both runs call `strncmp(tok, lit, n)` and branch the same way on its public result.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

theorem tokLike_tokStop (s : Bool → State) : TokLike (fun b => TokStop (s b)) := by
  intro b u h hr
  rcases h with ⟨-, -, (⟨h, -⟩ | h)⟩ | ⟨c, h⟩ | ⟨c, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h

theorem mainStop_of_tokLike {St : Bool → State → Prop} (h : TokLike St) (sp : BitVec 64) :
    ∀ b, MainStop (St b) sp := by
  intro b u hs hr
  left
  rcases h b u hs hr with e | e <;> rw [e] <;> unfold InMain <;> decide

theorem not_stop {St : Bool → State → Prop} (h : TokLike St) {u : State} {b : Bool}
    (hr : u.status = .Running) (h1 : u.pc ≠ loopHead) (h2 : u.pc ≠ mainEpilogue) : ¬ St b u :=
  fun hs => (h b u hs hr).elim h1 h2

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Lits
/-!
# Strings the dispatch compares: literals in read-only data, the token on the command line

`CStrAt` facts for the dispatch's `strncmp`/`strcmp` arguments, their transport along a
`MemFrame`, and the secrecy facts (`drvSec` memory is off the image and off the command line).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- `CStrAt` along a memory frame that misses the string. -/
theorem cstrAt_frame {fp : BitVec 64 → Prop} {s₀ s : State} {a : BitVec 64} {u : Bytes}
    (hf : MemFrame fp s₀ s) (h : CStrAt s₀.mem a u)
    (hd : ∀ j, j ≤ u.length → ¬ fp (a + BitVec.ofNat 64 j)) : CStrAt s.mem a u := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [← h.2.2.1]; unfold readBytes
    refine List.map_congr_left (fun j hj => ?_)
    have hj := List.mem_range.mp hj
    exact (hf _ (hd j (by omega))).2.2
  · intro j hj
    obtain ⟨hp, hv, -⟩ := hf _ (hd j hj)
    obtain ⟨⟨q, hq, hr⟩, hm⟩ := h.2.2.2 j hj
    refine ⟨⟨q, by rw [hp]; exact hq, hr⟩, ?_⟩
    rw [metaReadable_of_pv hp hv]; exact hm

theorem cstr_tok (p : DrvArgs) : cstr (p.args.getD (p.i - 1) []) = tokStr p ++ [0#8] := by
  unfold cstr tokStr DrvArgs.tok; rw [List.getD_eq_getElem?_getD]

theorem tokStr_nz (p : DrvArgs) : ∀ b ∈ tokStr p, b ≠ 0#8 := by
  intro b hb
  unfold tokStr at hb
  have := List.all_takeWhile (p := fun x : BitVec 8 => decide (x ≠ 0#8)) (l := p.tok)
  rw [List.all_eq_true] at this
  simpa using this b hb

/-- The token is a C string on the command line, and every byte of it is command line. -/
theorem tok_cstrAt {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : DrvArgs}
    {s : State} (hd : DrvMem H E env p s) (hi1 : 1 ≤ p.i) (hi2 : p.i ≤ p.args.length) :
    CStrAt s.mem (tokAddr p) (tokStr p) ∧
      readLe s.mem (p.argv + BitVec.ofNat 64 (8 * p.i)) 8 = (tokAddr p).toNat ∧
      ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hav, -, hb48, -⟩ := hd
  obtain ⟨hlen, hj, hrd⟩ := hav
  have hlt : p.i - 1 < p.argp.length := by omega
  have ht : tokAddr p = p.argp[p.i - 1]'hlt := by
    unfold tokAddr; rw [List.getElem?_eq_getElem hlt]; rfl
  obtain ⟨hle, hbytes⟩ := hj (p.i - 1) hlt
  have hcl := cstr_tok p
  have hlen' : (cstr (p.args.getD (p.i - 1) [])).length = (tokStr p).length + 1 := by
    rw [hcl, List.length_append, List.length_singleton]
  have hmem : ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
    intro a ha
    refine Or.inr ⟨p.i - 1, hlt, ?_⟩
    rw [hlen', ← ht]; exact ha
  have h48 := hb48 (p.i - 1) hlt
  rw [hlen', ← ht] at h48
  refine ⟨⟨by omega, tokStr_nz p, ?_, ?_⟩, ?_, hmem⟩
  · rw [← hlen', ht, hbytes, hcl]
  · intro j hj
    apply hrd; apply hmem
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [ht, ← hle]; congr 2; congr 1; omega

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.BlCall
/-! # q786: `bl strncmp` / `bl strcmp` from `main`, through the call to its return site -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem bl_step {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (offbl tgt : BitVec 64)
    (hdec : decode (word o) = some (.bl offbl)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hbl : BitVec.ofNat 64 (0x1001000 + o) + offbl = tgt)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (h : TReach k St (fun b => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt (S b)) Q) :
    TReach k St S Q := by
  refine tstepA _ o _ (fun _ s => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt s)
    hdec rfl ho h4 (by simp) rfl (fun _ _ => rfl) hg hpc
    (fun b => not_stop htl (hg b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun b => ?_) h
  have e1 : (S b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4) := by
    rw [hpc b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have e2 : (S b).pc + offbl = tgt := by rw [hpc b, hbl]
  rw [exec_bl]
  simp only [e1, e2, blS]

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Entry
/-!
# q786: the token's entry and the dispatch invariant `DAt`

From an admissible entry pair (`TokEntry`) at the loop head: the stack facts every call needs,
`CallInv` at the start, and `DAt` (the dispatch invariant: `CallInv`, the `pc`, the callee-saved
registers as at entry except `x27`, which holds the token's address).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tokEntry_drvMem {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvMem H E env p (s b) := (h.2.2.2.2.1 b).1.1

theorem tokEntry_drvAt {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvAt H E env p (s b) := (h.2.2.2.2.1 b).1

/-- The stack facts from the driver's state. -/
theorem stack_facts {s : State} (hd : DrvMem H E env p s) :
    (∀ a, DrvScratch p a → IsRw s.mem a ∧ ¬ InImage a) ∧
    p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat ≤ 2 ^ 48 ∧ p.sp.toNat % 16 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, hal, hlo, h48⟩ := hd
  refine ⟨fun a ha => ⟨(hreg a (Or.inr ha)).2, env.others_offImage a (hreg a (Or.inr ha)).1⟩,
    hlo, by simp only [mainFrameSize] at h48; omega, hal⟩

/-- The token's string, at any point of the dispatch. -/
theorem tok_at {s : Bool → State} (h : TokEntry H E C env p s) {R : BitVec 64 → Prop}
    (hR : ROk p R) {U : Bool → State} (hU : CallInv p s U R) (b : Bool) :
    CStrAt (U b).mem (tokAddr p) (tokStr p) := by
  have hd := tokEntry_drvMem h b
  have hi := tokEntry_drvAt h b
  obtain ⟨ht, -, hm⟩ := tok_cstrAt hd hi.2.2.2.2.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.2.2.2
  refine cstrAt_frame (hU.fr b) ht (fun j hj => ?_)
  have ha : ArgvMem p (tokAddr p + BitVec.ofNat 64 j) := by
    apply hm; unfold InRange
    rw [toNat_add_ofNat _ _ (by have := ht.1; omega)]; omega
  rintro (hs | hr)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdisj, -⟩ := hd
    exact hdisj _ (Or.inr hs) ha
  · exact (hR _ hr).1 ha

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Head
/-!
# q786: the loop head: `ldr x27, [x25, x24, lsl #3]` and the first probe (`strncmp(tok, "new:", 4)`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Store
/-! # q786: an 8-byte store of a public value inside the frame `R` keeps `CallInv` -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem vmMeta_write8_of {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : m.metaReadable a = true)
    (x : BitVec 64) : (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    unfold Mem.vmMeta Mem.write8
    unfold Mem.metaReadable at h
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩
    · rfl
    · rfl
    · rw [hc] at h
      simp only [VmMeta.readable, VmMeta.onWrite, Bool.not_eq_true'] at h ⊢
      cases w; simp only at h ⊢; rw [h]
  · exact vmMeta_write8_ne m a x v e

theorem write64_pv {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : RwN m a 8) (x : BitVec 64) :
    (m.write64 a v).perm x = m.perm x ∧ (m.write64 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 8 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 8 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write64
  refine step _ 7 _ (by omega) (step _ 6 _ (by omega) (step _ 5 _ (by omega) (step _ 4 _ (by omega)
    (step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))))))) x

theorem read8_write64_congr {m m' : Memory} (a v x : BitVec 64) (h : m.read8 x = m'.read8 x) :
    (m.write64 a v).read8 x = (m'.write64 a v).read8 x := by
  unfold Mem.write64
  simp only [read8_write8, h]

theorem off_of_ne {x a : BitVec 64} (h : ∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) : Off x a 8 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 8 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Tail
/-!
# q786: generic dispatch steps (`dstep`, `pstep`) and the frame slot `main` writes

`dstep`: one pure instruction writing a low register (`x0`–`x18`) in both runs, in terms of
`DAt`. `pstep`: one pure instruction changing only `pc`. `slot p`: the local at `sp + 0x70`
(`stur x24, [x29, #-0x30]`), the only memory the dispatch writes outside the calls.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop}

theorem slot_mainLocals {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainLocals p a := by
  unfold slot InRange at h
  unfold MainLocals InRange mainLocalsSize
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem slot_mainFrame {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainFrame p a := by
  have := slot_mainLocals h48 h
  unfold MainLocals InRange mainLocalsSize at this
  unfold MainFrame InRange mainFrameSize
  omega

theorem rOk_slot {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {u : State}
    (hd : DrvMem H E env p u) : ROk p (slot p) := by
  intro a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -, -, -, h48⟩ := hd
  have hf := slot_mainFrame h48 ha
  exact ⟨hdisj a (Or.inl hf), env.others_offImage a (hreg a (Or.inl hf)).1⟩

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Kept
/-!
# q786: the driver's state across a heap or queue call (`drvMem_gen`)

`drvMem_of_frame` generalised: the next parameter may change the live blocks, the credits and
the queue, and the frame is the one a heap or queue call gives (bytes kept in `others` outside
main's frame and scratch, in the image outside the allocator's, queue's and `errno`'s statics,
and in the live blocks the queue does not own).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem live_disj {L : Live}
    (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {e f : BitVec 64 × Nat} (he : e ∈ L) (hf : f ∈ L) (hne : e ≠ f) :
    ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a := by
  induction L with
  | nil => cases he
  | cons h t ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp he with rfl | he'
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact absurd rfl hne
      · exact hp.1 f hf'
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact fun a ha hb => hp.1 e he' a hb ha
      · exact ih hp.2 he' hf'

/-- A live block outside the queue's: its bytes are not the queue's. -/
theorem notInO {p : DrvArgs} (hB : DrvBlocks p)
    (hp : p.L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {e : BitVec 64 × Nat} (he : e ∈ p.L) (hno : e ∉ p.O) {a : BitVec 64} (ha : InRange e.1 e.2 a) :
    ¬ InLive p.O a := by
  rintro ⟨f, hf, hfa⟩
  exact live_disj hp he (hB.2.2.1 f hf) (fun h => hno (h ▸ hf)) a ha hfa

/-- A static range is kept. -/
theorem kept_range (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat)) :
    ∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j) := by
  intro j hj
  have e := toNat_add_ofNat x j (by omega)
  unfold KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr mallocLockAddr
    mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
  simp only [e, BitVec.toNat_ofNat]
  omega

/-- Every byte of a kept static range. -/
theorem kept_in (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat)) :
    ∀ a, InRange x n a → KeptImg a := by
  intro a ha
  unfold InRange at ha
  unfold KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr mallocLockAddr
    mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
  simp only [BitVec.toNat_ofNat]
  omega

theorem kept_le {m m' : Memory} (x : BitVec 64) (n : Nat)
    (hk : ∀ a, KeptImg a → m'.read8 a = m.read8 a) (hr : ∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j)) :
    readLe m' x n = readLe m x n :=
  readLe_congr fun j hj => hk _ (hr j hj)

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.TailExec
/-! # q786: exec lemmas for the next-token tail (`ldp`, `mov w0, wzr`, `cmp`, `b.ne`, `b`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp64_z (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, awc_sub]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem exec_cmpx (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := cmp64 (s.regs.read n) (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, hm, shift64, cmp64,
    CpuState.setPState]

theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]
  rfl

theorem exec_b (s : State) (off : BitVec 64) : execInstPure (.b off) s = { s with pc := s.pc + off } :=
  rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-- `ldp x_d1, x_d2` of two doublewords without write-back, the same address in both runs. -/
theorem tstepLdp {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : TReach k St (fun b => ldpS d1 d2 (v1 b) (v2 b) (pcv + 4#64) (S b)) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => ldpS d1 d2 (v1 b) (v2 b) (pcv + 4#64) s)
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b, ldpS]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.NextTok
/-!
# q786: the next-token tail at `0x1001c24`

`ldp x24, x8, [x29, #-0x30]; mov w0, wzr; add x24, x24, #1; cmp x24, x8; b.ne loop; b epilogue`.
`next_tail`: from a state at `0x1001c24` meeting `TokPost` without its loop-head clause
(`TokPostM`), with the interpreter's step, the token stops at the loop head (index `i + 1`) or,
after the last token, at `main`'s epilogue, and `Q810D.TokGoalX` holds.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- A slot representation depends only on memory. -/
theorem slotRep_mem {prog : Program} {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop} (hC : CtxOk prog H E C) {env : HeapEnv}
    {s s' : State} (hm : s'.mem = s.mem) (x : Option SlotPub) (c : Option Ctx)
    (h : SlotRep C env s x c) : SlotRep C env s' x c := by
  cases x <;> cases c <;> simp only [SlotRep] at h ⊢
  exact ⟨hC.frame env _ _ s s' h.1 (fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩), h.2⟩

theorem drvRep_mem {prog : Program} {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop} (hC : CtxOk prog H E C) {env : HeapEnv}
    {p : DrvArgs} {s s' : State} (hm : s'.mem = s.mem) {st : St} (h : DrvRep C env p s st) :
    DrvRep C env p s' st :=
  ⟨h.1, h.2.1, fun x hx => slotRep_mem hC hm x.1 x.2 (h.2.2 x hx)⟩

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q788.Exec
/-!
# q788: exec lemmas for `write_u64`, `aead_of` and the `query:` command
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

theorem exec_addsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp imm false) s
      = { s with sp := s.sp + imm.setWidth 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add]

theorem exec_cbz64 (s : State) (off : BitVec 64) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.cbz .W64 false (.gpr d) off) s
      = { s with pc := if s.regs.read d = 0#64 then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : s.regs.read d = 0#64
  · simp only [if_pos hz]
    rw [if_pos (by simp [CpuState.readReg, CpuState.readReg64, hd, hz])]; rfl
  · simp only [if_neg hz]
    rw [if_neg (by simp [CpuState.readReg, CpuState.readReg64, hd, hz])]; rfl

theorem exec_cmpi0 (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) 0#12 false) s
      = { s with pstate := cmp64 (s.regs.read n) 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, cmp64, CpuState.setPState]

theorem exec_addr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n + s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [addWC_add]

theorem exec_subr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n - s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [awc_sub]

theorem exec_bcond (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  simp only [execInstPure]
  split <;> rfl

theorem exec_ret (s : State) : execInstPure (.ret (.gpr 30#5)) s = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem exec_movxzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, shift64]

theorem exec_stp (s : State) (a c : BitVec 5) (off ea : BitVec 64)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp off)) s
      = { s with mem := (s.mem.write64 ea (s.regs.read a)).write64 (ea + 8#64) (s.regs.read c), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, hea, MemWidth.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, ha, hc, Mem.writeSized,
    CpuState.setMem, CpuState.advancePC]

theorem eff_stp (s s' : State) (a c : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp off))
      = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  have h2 : s.mem.canWrite (ea + BitVec.ofNat 64 8) 8 = true := canWrite_rw hw2
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode,
    CpuState.readReg64, hea, pairMemWidth, MemWidth.bytes, canWrite_rw hw1, h2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, if_false]

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.Inv
/-!
# q788: `CallInv` for states off `main`'s stack pointer (the shadow `WInv`)

Inside a function `main` calls, the stack pointer is below `p.sp`, so `CallInv` (which fixes
`sp = p.sp`) does not hold. `WInv p s₀ R Y` asks `CallInv` of the shadow states `Y b` with `sp`
reset to `p.sp` and `pc` to `0`: all of `CallInv` except the stack pointer and `pc`, which are
tracked by hand.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

/-- Two 8-byte ranges at offsets `a`, `c` from one base are apart. -/
theorem apart_q (q : BitVec 64) (a c : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (h : a + 8 ≤ c ∨ c + 8 ≤ a) :
    Apart (q + BitVec.ofNat 64 a) 8 (q + BitVec.ofNat 64 c) 8 := by
  intro i hi
  unfold Off
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.WriteU64
/-!
# q788: `write_u64` (`0x1003718`) called from `main` inside a token

```
1003718 sub sp, sp, #0x30          1003748 cmp x0, #0
100371c stp x20, x19, [sp, #32]    100374c add x19, x19, x0
1003720 add x19, sp, #0x8          1003750 sub x20, x20, x0
1003724 mov w20, #0x8              1003754 b.gt 0x1003734
1003728 stp x29, x30, [sp, #16]    1003758 mov w0, wzr
100372c add x29, sp, #0x10         100375c ldp x20, x19, [sp, #32]
1003730 str x0, [sp, #8]           1003760 ldp x29, x30, [sp, #16]
1003734 mov w0, #0x1               1003764 add sp, sp, #0x30
1003738 cbz x20, 0x100375c         1003768 ret
100373c mov x1, x19
1003740 mov x2, x20
1003744 bl write
```
`write(1, buf, 8)` returns 8 (`IoOk.write`), so the loop runs once and `write_u64` returns 1.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem spAligned_of {x : BitVec 64} (h : x.toNat % 16 = 0) :
    ((x &&& 0b1111#64) == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem q_add8 (q : BitVec 64) (o : Nat) : q + BitVec.ofNat 64 o + 8#64 = q + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]


end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.TokSupp
/-!
# q788: the driver's state across a change of the output trace, its interpreter representation
across a frame, and the token's bytes
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem mem_ctxs {x : SlotPub} (hx : some x ∈ p.slots) : x ∈ p.ctxs := by
  unfold DrvArgs.ctxs
  exact List.mem_filterMap.2 ⟨some x, hx, rfl⟩

/-- A byte of a C string. -/
theorem cstr_byte {m : Memory} {a : BitVec 64} {bs : Bytes} (h : CStrAt m a bs) (j : Nat)
    (hj : j ≤ bs.length) : (bs ++ [0#8])[j]? = some (m.read8 (a + BitVec.ofNat 64 j)) := by
  rw [← h.2.2.1]
  unfold readBytes
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q796.ErrCall
/-!
# q796: an error-queue call from `main` (`ERR_clear_error`, `ERR_get_error`)

`errArgs p`: the queue call's public parameter at the token's parameter `p` (the token's secrets,
its blocks, credits and queue). `errNext p N Q'`: the token's parameter after the call, with the
first-use blocks `N` (now nonempty by `FreshBlock`'s `0 < n`) added to the live blocks and the
queue's, the credits of a first use spent, and the queue `Q'`.

- `errPre_of`: the queue call's precondition from the driver's state and the token's credits;
- `drvBlocks_errNext`: `DrvBlocks` after the call (the first-use blocks are fresh and nonempty);
- `errPost_facts`: what the token's postcondition needs after the call (frame, credits, `DrvMem`
  at the next parameter, the interpreter view, `main`'s frame kept).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InRange, InImage, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  simp only [InErrno, InRange, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega

/-- A context object lies in a live block outside the queue's. -/
theorem ctxObj_live {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {x : SlotPub} (hx : x ∈ p.ctxs) {a : BitVec 64} (ha : CtxObj x.q a) :
    InLive p.L a ∧ ¬ InLive p.O a := by
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 x hx
  have hl := hH.live env p.L p.R p.b p.n p.t s dH
  have hlive := hl.2 _ hL
  have hin : InRange (ctxBlock x).1 (ctxBlock x).2 a := by
    obtain ⟨hq, a1, a2⟩ := ha
    have hb := hlive.1
    unfold ctxBlock at hb ⊢
    unfold InRange
    simp only at hb ⊢
    have hq8 : 8 ≤ x.q.toNat := by
      rcases Nat.lt_or_ge x.q.toNat 8 with hlt | hge
      · exfalso
        rw [BitVec.toNat_sub] at hb
        simp only [BitVec.toNat_ofNat] at hb
        have := x.q.isLt
        rw [Nat.mod_eq_of_lt (by omega)] at hb
        simp only [ctxSize] at hb
        omega
      · exact hge
    have he : (x.q - 8#64).toNat = x.q.toNat - 8 := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := x.q.isLt
      omega
    rw [he]
    constructor <;> omega
  exact ⟨⟨_, hL, hin⟩, notInO dB hl.1 hL hnO hin⟩

theorem inRange_self {x : BitVec 64} {n : Nat} (h : 0 < n) : InRange x n x := by
  unfold InRange; omega

/-- `main`'s frame is apart from the scratch stack. -/
theorem mainFrame_not_scratch {a : BitVec 64} (h : MainFrame p a) : ¬ DrvScratch p a := by
  unfold MainFrame InRange at h
  unfold DrvScratch stackBelow
  omega

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Store32
/-!
# q796: 32-bit and 8-bit stores under `CallInv`

`callInv_mem`: any memory update that keeps the code, every permission and VM metadata, the bytes
outside a frame `R` (off the image), and makes the two runs agree on public bytes, keeps `CallInv`.
`callInv_store32` / `callInv_store8`: a `str w` / `strb w` of the same value in both runs.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q796

theorem write8_pv {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : IsRw m a) (x : BitVec 64) :
    (m.write8 a v).perm x = m.perm x ∧ (m.write8 a v).vmMeta x = m.vmMeta x :=
  ⟨perm_write8 _ _ _ _, vmMeta_write8_of v h.2 x⟩

theorem write32_pv {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : RwN m a 4) (x : BitVec 64) :
    (m.write32 a v).perm x = m.perm x ∧ (m.write32 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 4 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 4 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write32
  exact step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))) x

theorem read8_write32_congr {m m' : Memory} (a : BitVec 64) (v : BitVec 32) (x : BitVec 64)
    (h : m.read8 x = m'.read8 x) : (m.write32 a v).read8 x = (m'.write32 a v).read8 x := by
  unfold Mem.write32
  simp only [read8_write8, h]

theorem read8_write8_congr {m m' : Memory} (a : BitVec 64) (v : BitVec 8) (x : BitVec 64)
    (h : m.read8 x = m'.read8 x) : (m.write8 a v).read8 x = (m'.write8 a v).read8 x := by
  simp only [read8_write8, h]

theorem off_of_ne4 {x a : BitVec 64} (h : ∀ i, i < 4 → x ≠ a + BitVec.ofNat 64 i) : Off x a 4 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 4 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.WriteMain
/-!
# q796: `write(1, sp + 0x98, n)` from `main`'s own frame (`n ≤ 8`)

The `err` command and the shared status block write their bytes from `main`'s local at
`x29 - 8 = sp + 0x98`. `wm_call` crosses the call under `CallInv` (adapted from q788's `wu_call`,
whose buffer is in `write_u64`'s frame).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem pc_add4 (x : BitVec 64) (o : Nat) (h : x = BitVec.ofNat 64 (0x1001000 + o)) :
    x + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
  rw [h, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.ErrTail
/-!
# q796: the `err` command after `ERR_get_error` (`0x1002618` to the next-token tail)

```
1002618 sub  x24, x29, #8
100261c mov  w25, #4
1002620 stur w0, [x29, #-8]
1002624 cbz  x25, 1002684        ; write_all(sp + 0x98, 4): one write of 4 bytes
...     (the loop of `wloop`)
1002684 mov  x25, x19
1002688 b    1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem addWC_sub96 (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem exec_subi96 (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub96]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Parse0
/-!
# q796: instruction lemmas for the driver's parsers (`slot_field`, `field`)
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem exec_cmpwI (s : State) (op : AddSubOp) (hop : op = .SUBS ∨ op = .ADDS) (n : BitVec 5)
    (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 op .xzr (.gpr n) imm false) s
      = { s with pstate := flagsWI op (s.regs.read n) imm, pc := s.pc + 4#64 } := by
  rcases hop with rfl | rfl <;>
  simp only [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn,
    Bool.false_eq_true, if_false, flagsWI, evalAddSub] <;> try rfl

theorem exec_movw (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (((s.regs.read m).truncate 32).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, evalLogical, shiftVal, shift32]

theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, evalLogical, shiftVal, shift32]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Parse1
/-!
# q796: flags and byte facts for the parsers
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem cmp64_c' (x y : BitVec 64) : (cmp64 x y).c = decide (y.toNat ≤ x.toNat) := by
  have : (cmp64 x y).c
      = ((1#65 : BitVec 65) + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb := rfl
  rw [this, BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp64_z' (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, addWC_sub96]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cond_hi' (x y : BitVec 64) : ConditionHolds .HI (cmp64 x y) = decide (y.toNat < x.toNat) := by
  show ((cmp64 x y).c && !(cmp64 x y).z) = _
  rw [cmp64_c', cmp64_z', Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.lt_of_le_of_ne h1 (fun e => h2 (BitVec.eq_of_toNat_eq e.symm))
  · intro h
    exact ⟨by omega, fun e => by rw [e] at h; omega⟩

/-- Every byte. -/
theorem byte_all {P : BitVec 8 → Prop} (h : ∀ n, n < 256 → P (BitVec.ofNat 8 n)) : ∀ c, P c := by
  intro c
  have := h c.toNat c.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.SfLoop
/-!
# q796: the digit loop of `slot_field` (`0x1003624`-`0x1003648`)

```
1003624 and   w14, w11, #0xf
1003628 sub   x11, x8, x14          ; x8 = 2^40 (MAXLEN)
100362c umulh x11, x11, x12         ; x12 = 0x199999999999999a: (2^40 - d) / 10
1003630 cmp   x9, x11
1003634 b.hi  1003608               ; overflow: return -1
1003638 madd  x9, x9, x13, x14      ; x13 = 10
100363c ldrb  w11, [x10, #1]!
1003640 sub   w14, w11, #0x30
1003644 cmp   w14, #0xa
1003648 b.lo  1003624
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem tok_drop_cons {p : DrvArgs} {i : Nat} (hi : i < (tokStr p).length) :
    (tokStr p).drop i = tb p i :: (tokStr p).drop (i + 1) := by
  unfold tb
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  exact List.drop_eq_getElem_cons hi

theorem tb_len (p : DrvArgs) : tb p (tokStr p).length = 0#8 := by
  unfold tb; simp

theorem tb_nz {p : DrvArgs} {i : Nat} (hi : i < (tokStr p).length) : tb p i ≠ 0#8 := by
  have h := tok_drop_cons hi
  exact tokStr_nz p _ (List.mem_of_mem_drop (by rw [h]; exact List.mem_cons_self))

theorem tb_lt_of_nz {p : DrvArgs} {i : Nat} (hi : i ≤ (tokStr p).length) (h : tb p i ≠ 0#8) :
    i < (tokStr p).length := by
  rcases Nat.lt_or_ge i (tokStr p).length with h' | h'
  · exact h'
  · exfalso; apply h; rw [show i = (tokStr p).length by omega, tb_len]

theorem rws (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

theorem rwn (r : RegFile) {d i : BitVec 5} (v : BitVec 64) (h : i ≠ d) : (r.write d v).read i = r.read i := by
  rw [rd_write, if_neg h]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.SfCall
/-!
# q796: `slot_field` (`0x10035e8`), its exits and its whole contract
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem zx_ldb : ∀ e : BitVec 8,
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if false = true then BitVec.signExtend 64 e else BitVec.zeroExtend 64 e))
      = zb8 e := byte_all (by decide +kernel)

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagBase
/-!
# q796: the exits a parsing command needs

`epi_goal_R` / `malformed_R`: q786's malformed-token exit for a frame `R` inside `main`'s locals
(the parsers' cursor and outputs), not only the loop index's slot. `tag_fail`: `0x1001bb0` with
`w0 = 0`. `next_tail19`: q786's next-token tail without `x19` (the next token's `DrvAt` does not
constrain it; a command may keep its slot index there).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem locals_frame (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64} (h : MainLocals p a) :
    MainFrame p a := by
  unfold MainLocals InRange mainLocalsSize at h; unfold MainFrame InRange mainFrameSize; omega


end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagFacts
/-!
# q796: the slot table as `slot_field` reads it, from `DrvMem`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem wimg_slots (j : Nat) (hj : j < 24) : InWritableImage (0x1011008#64 + BitVec.ofNat 64 j) := by
  unfold InWritableImage InRange
  right
  rw [toNat_add_ofNat _ _ (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagSpec
/-!
# q796: the specification side of `taglen:`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

/-- After `Pre p n lit` (a literal without `0` of length `n`), the token starts with `lit`. -/
theorem tokStr_pre {p : DrvArgs} {n : Nat} {lit : Bytes} (hl : lit.length = n) (h0 : (0#8 : BitVec 8) ∉ lit)
    (hpre : (tokStr p ++ [0#8]).take n = (lit ++ [0#8]).take n) : ∃ r, tokStr p = lit ++ r := by
  have en : (lit ++ [0#8]).take n = lit := by rw [List.take_append_of_le_length (by omega), ← hl, List.take_length]
  rw [en] at hpre
  rcases Nat.lt_or_ge (tokStr p).length n with hlt | hge
  · exfalso
    rw [List.take_append, List.take_of_length_le (by omega)] at hpre
    obtain ⟨m, hm⟩ : ∃ m, n - (tokStr p).length = m + 1 := ⟨n - (tokStr p).length - 1, by omega⟩
    rw [hm] at hpre
    apply h0
    rw [← hpre]; simp
  · rw [List.take_append_of_le_length hge] at hpre
    exact ⟨(tokStr p).drop n, by rw [← hpre, List.take_append_drop]⟩

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.ApiCall
/-!
# q796: crossing a context-API call (`CtxOk`) from `main`

`secA p na`: the token's secrets with the first `na` argument registers public. `apiOf p na x`: a
context call's parameter on slot object `x` (callers override the shape fields with `{ · with … }`).
`apiPre_of`: `ApiPre` from `DrvMem`, the token's credits and the shape's own obligations.
`apiPost_facts`: after the call, as `errPost_facts` for the error queue: the token's frame, the
credits, `DrvMem` and the interpreter view at `errNext p w.1 w.2`, and `main`'s frame off `R`.
`apiSecOut_sub`: the call's secrets out are among the token's at the next parameter.
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- A context object lies in its block, past the block's 8-byte size prefix. -/
theorem ctxObj_block {y : SlotPub} (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {a : BitVec 64} (ha : CtxObj y.q a) :
    InRange (ctxBlock y).1 (ctxBlock y).2 a ∧ y.q.toNat ≤ a.toNat ∧
      (y.q - 8#64).toNat + 8 = y.q.toNat := by
  obtain ⟨hq, a1, a2⟩ := ha
  unfold ctxBlock at hb ⊢
  unfold InRange
  simp only at hb ⊢
  have hq8 : 8 ≤ y.q.toNat := by
    rcases Nat.lt_or_ge y.q.toNat 8 with hlt | hge
    · exfalso
      rw [BitVec.toNat_sub] at hb
      simp only [BitVec.toNat_ofNat] at hb
      have := y.q.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hb
      simp only [ctxSize] at hb
      omega
    · exact hge
  have he : (y.q - 8#64).toNat = y.q.toNat - 8 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := y.q.isLt
    omega
  rw [he]
  refine ⟨⟨by omega, ?_⟩, a1, by omega⟩
  simp only [ctxSize] at a2 ⊢
  omega

/-- The size prefix of a context's block is not the context object. -/
theorem ctxBlock_pre {y : SlotPub} (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {a : BitVec 64} (ha : InRange (y.q - 8#64) 8 a) : ¬ CtxObj y.q a := fun h => by
  obtain ⟨-, h1, h2⟩ := ctxObj_block hb h
  unfold InRange at ha
  omega

/-- Another live block's bytes are not the context object. -/
theorem ctxObj_other {L : Live}
    (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {y : SlotPub} (hy : ctxBlock y ∈ L) (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {e : BitVec 64 × Nat} (he : e ∈ L) (hne : e ≠ ctxBlock y) {a : BitVec 64}
    (ha : InRange e.1 e.2 a) : ¬ CtxObj y.q a := fun h =>
  live_disj hp he hy hne a ha (ctxObj_block hb h).1

/-- `drvMem_gen` when the call may also change the context object at `y.q`. -/
theorem drvMem_genCtx {prog : Program} (hH : HeapOk_v2 prog H) {s₀ s : State}
    (hd : DrvMem H E env p s₀) {y : SlotPub} (hy : y ∈ p.ctxs)
    (L' O' : Live) (b' n' t' : Nat) (Q' : List (BitVec 32))
    (hH' : H env L' p.R b' n' t' s) (hE' : E env O' Q' s)
    (hB' : DrvBlocks { p with L := L', b := b', n := n', t := t', O := O', Q := Q' })
    (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpk : ∀ a, env.others a ∨ InImage a ∨ (InLive p.L a ∧ ¬ InLive p.O a) →
      s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hbo : ∀ a, env.others a → ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hbi : ∀ a, KeptImg a → s.mem.read8 a = s₀.mem.read8 a)
    (hbl : ∀ a, InLive p.L a → ¬ InLive p.O a → ¬ CtxObj y.q a → s.mem.read8 a = s₀.mem.read8 a)
    (hfs : s.os.fs = s₀.os.fs) (htp : s.tpidrEl0 = s₀.tpidrEl0) :
    DrvMem H E env { p with L := L', b := b', n := n', t := t', O := O', Q := Q' } s := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t s₀ dH
  have hlive := hl.2
  have hyL := (dB.2.2.2.2.1 y hy).1
  have hyO := (dB.2.2.2.2.1 y hy).2
  have hyb := (hlive _ hyL).1
  have nLive : ∀ e ∈ p.L, e ∉ p.O → e ≠ ctxBlock y → ∀ a, InRange e.1 e.2 a →
      s.mem.read8 a = s₀.mem.read8 a :=
    fun e he hno hne a ha => hbl a ⟨e, he, ha⟩ (notInO dB hl.1 he hno ha)
      (ctxObj_other hl.1 hyL hyb he hne ha)
  have nPre : ∀ a, InRange (y.q - 8#64) 8 a → s.mem.read8 a = s₀.mem.read8 a := fun a ha => by
    have hin : InRange (ctxBlock y).1 (ctxBlock y).2 a := by
      unfold ctxBlock InRange at *; simp only at hyb ⊢; omega
    exact hbl a ⟨_, hyL, hin⟩ (notInO dB hl.1 hyL hyO hin) (ctxBlock_pre hyb ha)
  have rdI : ∀ a, InImage a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inr (Or.inl hi))).1 (hpk a (Or.inr (Or.inl hi))).2 h
  have rdO : ∀ a, env.others a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have rwI : ∀ a, InImage a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inr (Or.inl hi))).1 (hpk a (Or.inr (Or.inl hi))).2 h
  have rwO : ∀ a, env.others a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hbo a (dAo a ha) (fun h => dDis a h ha)
  refine ⟨hst, hsp.trans d2, hH', hE', hB', ?_, ?_, ?_, ?_, ?_, ?_, dLe, dC0, ?_, ?_, dAb, dPb,
    hfs ▸ dIn, hfs ▸ dOut, fun a ha => ⟨(dReg a ha).1, rwO a (dReg a ha).1 (dReg a ha).2⟩, dAo,
    dDis, ?_, dAl, dLo, dHi⟩
  · -- the contexts' size prefixes
    intro x hx
    rw [← dPre x hx]
    obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 x hx
    have hb := (hlive _ hL).1
    by_cases hxy : ctxBlock x = ctxBlock y
    · have e : x.q - 8#64 = y.q - 8#64 := congrArg Prod.fst hxy
      rw [e]
      exact readLe_congr fun j hj => nPre _ (inRange_off _ _ _ hj
        (by simp only [ctxBlock] at hyb; omega))
    · exact readLe_congr fun j hj => nLive _ hL hnO hxy _ (inRange_off _ _ _
        (by simp [ctxBlock]; omega) (by simp only [ctxBlock] at hb ⊢; omega))
  · intro a ha
    exact ⟨rdI a (hooks_image ha) (dHk a ha).1, (hbi a (kept_in _ _ (by decide) a ha)).trans (dHk a ha).2⟩
  · exact ⟨htp.trans dEnv.1, fun a ha => rwI a (inWritableImage_inImage ha) (dEnv.2.1 a ha),
      fun a ha => (hbi a (kept_in vmlockAddr 8 (by decide) a ha)).trans (dEnv.2.2 a ha)⟩
  · rw [← dSl]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · rw [← dNs]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · rw [← dCap]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · -- the table's entries
    intro j hj
    have hcap : p.cap ≠ 0 := by simp only at hj dLe ⊢; omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := (dB.2.2.2.1 (p.tab, 16 * p.cap)
      (by simp [DrvArgs.tableBlock, hcap])).1
    have hTO : (p.tab, 16 * p.cap) ∉ p.O := (dB.2.2.2.1 (p.tab, 16 * p.cap)
      (by simp [DrvArgs.tableBlock, hcap])).2
    have hTy : (p.tab, 16 * p.cap) ≠ ctxBlock y := fun h => by
      have := congrArg Prod.snd h
      simp only [ctxBlock, ctxSize] at this
      omega
    have hb := (hlive _ hT).1
    have tb : ∀ o, o < 16 → s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) =
        s₀.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) := fun o ho =>
      nLive _ hT hTO hTy _ (inRange_off _ _ _ (by simp only at hb hj ⊢; omega)
        (by simp only at hb ⊢; omega))
    have h0 := dEnt j hj
    revert h0
    cases p.slots[j]'hj with
    | none => intro h0; show s.mem.read8 _ = _; rw [tb 9 (by omega)]; exact h0
    | some x =>
      rintro ⟨e1, e2, e3⟩
      refine ⟨?_, by rw [tb 8 (by omega)]; exact e2, by rw [tb 9 (by omega)]; exact e3⟩
      rw [← e1]
      refine readLe_congr fun i hi => ?_
      have := tb i (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · -- the command line
    obtain ⟨a1, a2, a3⟩ := dArgv
    refine ⟨a1, fun j hj => ⟨?_, ?_⟩, fun a ha => rdO a (dAo a ha) (a3 a ha)⟩
    · dsimp only at hj ⊢
      rw [← (a2 j hj).1]
      refine readLe_congr fun i hi => hDis _ (Or.inl ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ _ _ (by omega) (by omega)
    · dsimp only at hj ⊢
      refine (readBytes_congr fun i hi => hDis _ (Or.inr ⟨j, hj, ?_⟩)).trans (a2 j hj).2
      exact inRange_off _ _ _ hi (by have := dPb j hj; omega)
  · -- the exit path's view
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := dExit
    have il : ∀ (x : BitVec 64) (n : Nat), (∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j)) →
        readLe s.mem x n = readLe s₀.mem x n := fun x n h => kept_le x n hbi h
    refine ⟨fun a ha => rdI a (exitBytes_image ha) (x1 a ha), fun a ha => rwI a ?_ (x2 a ha), ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · revert ha; unfold InImage InRange oflLockAddr; simp only [BitVec.toNat_ofNat]; omega
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x3
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x4
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x5
    · rw [hbi _ ?_]
      · exact x6
      · exact kept_in (libcAddr + 3#64) 1 (by decide) _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x7
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x8
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x9
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x10
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x11
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x12

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagTail
/-!
# q796: `taglen:`'s success path from `0x1002908`

```
1002908 adrp x8, 0x1011000          100291c ldr  x0, [x8, x9]
100290c lsl  x9, x19, #4            1002920 bl   EVP_AEAD_CTX_tag_len
1002910 sub  x1, x29, #0x20         1002924 bl   status
1002914 ldr  x8, [x8, #0x8]         1002928 cbz  w0, 0x100296c
1002918 ldp  x3, x2, [x29, #-0x18]  100292c ldur x0, [x29, #-0x20]
                                    1002930 bl   write_u64
                                    1002934 cbz  w0, 0x100296c
                                    1002938 mov  w0, #0x1
                                    100293c b    0x1001bb0   (cbnz w0 → 0x1001c24)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem exec_lsl4 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 60 59) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 4), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem shl4' (v : Nat) (h : v < 2 ^ 59) : BitVec.ofNat 64 v <<< 4 = BitVec.ofNat 64 (16 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  omega

/-- A live slot's object: non-null, in its live block outside the queue's. -/
theorem slot_obj {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {y : SlotPub} (hy : y ∈ p.ctxs) :
    y.q ≠ 0#64 ∧ ctxBlock y ∈ p.L ∧ ctxBlock y ∉ p.O ∧
      (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48 ∧
      ∀ a, CtxObj y.q a → InRange (ctxBlock y).1 (ctxBlock y).2 a ∧ ¬ env.others a := by
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 y hy
  have hl := hH.live env p.L p.R p.b p.n p.t s dH
  have hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48 := (hl.2 _ hL).1
  refine ⟨fun h0 => ?_, hL, hnO, hb, fun a ha => ?_⟩
  · unfold ctxBlock at hb
    rw [h0] at hb
    simp only [ctxSize] at hb
    have : ((0#64 : BitVec 64) - 8#64).toNat = 2 ^ 64 - 8 := by decide
    rw [this] at hb
    omega
  · have hin := (ctxObj_block hb ha).1
    exact ⟨hin, ((hl.2 _ hL).2 a hin).2.1⟩

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewX
/-!
# q804 `new:`: lockstep execution with an arbitrary secret set (`XI`)

`CallInv` fixes the secrets to the token's (`drvSec p false`). Once `secret` has read a key into
a fresh heap block, that block is secret too, and `CallInv` no longer holds. `XI S U` is the part
of `CallInv` that execution needs, for any secret set `S`: both runs good, image loaded, in the
shared environment, low-equivalent for `S`. Memory and operating-system facts are tracked by hand.

- `xi_regs`, `xstepR`: an effect-free instruction (registers, `sp`, `pc`, flags);
- `xi_mem`: any memory update keeping permissions, the protected image bytes, and public bytes;
- `xi_store64`, `xi_store8`, `xi_store32`: stores;
- `xstepLdr`: a load.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem afterClosed_drvSec (p : DrvArgs) : AfterClosed (drvSec p false) :=
  ⟨fun i h => by simp [drvSec]; omega, fun i h => h, fun _ => trivial, trivial⟩

theorem afterClosed_addMem {S : Secrets} (h : AfterClosed S) (M : BitVec 64 → Prop) :
    AfterClosed (addMem S M) := ⟨h.regs, h.vlo, h.vhi, h.flags⟩

theorem xi_mono {S S' : Secrets} {U : Bool → State} (h : XI S U) (hs : S.Sub S') : XI S' U :=
  ⟨h.good, h.il, h.envok, lowEq_mono hs h.low⟩

/-! ## Registers -/

theorem xi_regs {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile)
    (spv pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true) :
    XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, hfl, l5, l6, l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩⟩

/-- One effect-free instruction under `XI` (registers, stack pointer, `pc`, flags). -/
theorem xstepR {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (spv pc' : BitVec 64)
    (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h : XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) →
      TReach k St (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q :=
  tstepA _ o i (fun b _ => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) hdec rfl
    ho h4 hi hcov hbase hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hx (h (xi_regs hX Rf spv pc' ps hpub hfl))

/-- `xstepR` when the instruction keeps `sp` and the flags. -/
theorem xstepR' {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc' })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (h : XI S (fun b => { T b with regs := Rf b, pc := pc' }) →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc' }) Q) :
    TReach k St T Q := by
  have hsp : ∀ b, (T b).sp = (T false).sp := fun b => by
    cases b
    · rfl
    · exact hX.low.2.2.2.2.2.2.2.1.symm
  have e : ∀ b, ({ T b with regs := Rf b, pc := pc' } : State) =
      { T b with regs := Rf b, sp := (T false).sp, pc := pc', pstate := (T b).pstate } := fun b => by
    rw [← hsp b]
  refine xstepR htl o i Rf (T false).sp pc' (fun b => (T b).pstate) hdec ho h4 hi hcov hbase hnl hX
    hpc (fun b => by rw [hx b, e b]) hpub (fun hf => hX.low.2.2.2.1 hf) ?_
  intro hX'
  have ee : (fun b => ({ T b with regs := Rf b, sp := (T false).sp, pc := pc', pstate := (T b).pstate } : State))
      = (fun b => ({ T b with regs := Rf b, pc := pc' } : State)) := funext fun b => (e b).symm
  rw [ee] at hX' ⊢
  exact h hX'

/-! ## Memory -/

theorem xi_mem {S : Secrets} {T : Bool → State} (h : XI S T) (m' : Bool → Memory) (pc' : BitVec 64)
    (hpv : ∀ b x, (m' b).perm x = (T b).mem.perm x ∧ (m' b).vmMeta x = (T b).mem.vmMeta x)
    (hprot : ∀ b x, Prot (T b).mem x → (m' b).read8 x = (T b).mem.read8 x)
    (hlow : ∀ a, ¬ S.mem a → (m' false).read8 a = (m' true).read8 a) :
    XI S (fun b => { T b with mem := m' b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  have notRw : ∀ b x (pm : Perm), (T b).mem.perm x = some pm → pm ≠ Perm.rw → ¬ IsRw (T b).mem x :=
    fun b x pm hp hne hrw => hne (Option.some.inj (hp.symm.trans hrw.1))
  refine ⟨fun b => ⟨fun i hi => ?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, fun b => ?_, ?_⟩
  · obtain ⟨c1, c2⟩ := (g b).1 i hi
    refine ⟨(hpv b _).1.trans c1, ?_⟩
    rw [hprot b _ (Or.inl (notRw b _ _ c1 (by decide)))]
    exact c2
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hne : r.perm ≠ Perm.rw := fun e => by rw [e] at hf; revert hf; decide
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hprot b _ (Or.inl (notRw b _ _ a1 hne))]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InGot (gotAddr + BitVec.ofNat 64 i) := by
        unfold InGot gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi ⊢
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hprot b _ (Or.inr (Or.inl hin))]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    exact ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha),
      fun a ha => (hprot b a (Or.inr (Or.inr ha))).trans (e3 a ha)⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, _, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a, hlow, l8, rfl, l10, l11, l12,
      l13, l14, l15⟩

theorem storeOk_of_off {m : Memory} {ea : BitVec 64} {n : Nat} (hw : RwN m ea n)
    (hni : ∀ i, i < n → ¬ InImage (ea + BitVec.ofNat 64 i)) : StoreOk m ea n := by
  refine ⟨hw, fun i hi => ⟨fun h => hni i hi ?_, fun h => hni i hi ?_⟩⟩
  · unfold InGot gotAddr at h; unfold InImage InRange
    simp only [BitVec.toNat_ofNat, gotLen] at h ⊢; omega
  · unfold InVmlock InRange vmlockAddr at h; unfold InImage InRange
    simp only [BitVec.toNat_ofNat] at h ⊢; omega

/-- A protected byte is not one of the stored bytes. -/
theorem prot_ne {m : Memory} {ea : BitVec 64} {n : Nat} (h : StoreOk m ea n) {x : BitVec 64}
    (hx : Prot m x) : ∀ i, i < n → x ≠ ea + BitVec.ofNat 64 i := by
  intro i hi e
  subst e
  rcases hx with h1 | h1 | h1
  · exact h1 (h.1 i hi)
  · exact (h.2 i hi).1 h1
  · exact (h.2 i hi).2 h1

theorem xi_store64 {S : Secrets} {T : Bool → State} (h : XI S T) (ea : BitVec 64) (v : Bool → BitVec 64)
    (pc' : BitVec 64) (hw : ∀ b, StoreOk (T b).mem ea 8)
    (hv : v false = v true ∨ ∀ i, i < 8 → S.mem (ea + BitVec.ofNat 64 i)) :
    XI S (fun b => { T b with mem := (T b).mem.write64 ea (v b), pc := pc' }) := by
  refine xi_mem h _ pc' (fun b x => write64_pv (v b) (hw b).1 x) (fun b x hx => ?_) (fun a ha => ?_)
  · exact read8_write64_off _ _ _ _ (off_of_ne (prot_ne (hw b) hx))
  · rcases hv with hv | hs
    · rw [hv]; exact read8_write64_congr _ _ _ (h.low.2.2.2.2.2.2.1 a ha)
    · have hoff : Off a ea 8 := off_of_ne fun i hi e => ha (e ▸ hs i hi)
      rw [read8_write64_off _ _ _ _ hoff, read8_write64_off _ _ _ _ hoff]
      exact h.low.2.2.2.2.2.2.1 a ha

theorem xi_store8 {S : Secrets} {T : Bool → State} (h : XI S T) (ea : BitVec 64) (v : Bool → BitVec 8)
    (pc' : BitVec 64) (hw : ∀ b, StoreOk (T b).mem ea 1)
    (hv : v false = v true ∨ S.mem ea) :
    XI S (fun b => { T b with mem := (T b).mem.write8 ea (v b), pc := pc' }) := by
  have hw1 : ∀ b, IsRw (T b).mem ea := fun b => by
    have := (hw b).1 0 (by omega); simpa using this
  refine xi_mem h _ pc' (fun b x => write8_pv (v b) (hw1 b) x) (fun b x hx => ?_) (fun a ha => ?_)
  · have hne : x ≠ ea := by
      have := prot_ne (hw b) hx 0 (by omega); simpa using this
    rw [read8_write8, if_neg hne]
  · rcases hv with hv | hs
    · rw [hv]; exact read8_write8_congr _ _ _ (h.low.2.2.2.2.2.2.1 a ha)
    · have hne : a ≠ ea := fun e => ha (e ▸ hs)
      rw [read8_write8, if_neg hne, read8_write8, if_neg hne]
      exact h.low.2.2.2.2.2.2.1 a ha

theorem xi_store32 {S : Secrets} {T : Bool → State} (h : XI S T) (ea : BitVec 64) (v : Bool → BitVec 32)
    (pc' : BitVec 64) (hw : ∀ b, StoreOk (T b).mem ea 4)
    (hv : v false = v true ∨ ∀ i, i < 4 → S.mem (ea + BitVec.ofNat 64 i)) :
    XI S (fun b => { T b with mem := (T b).mem.write32 ea (v b), pc := pc' }) := by
  refine xi_mem h _ pc' (fun b x => write32_pv (v b) (hw b).1 x) (fun b x hx => ?_) (fun a ha => ?_)
  · exact read8_write32_off _ _ _ _ (off_of_ne4 (prot_ne (hw b) hx))
  · rcases hv with hv | hs
    · rw [hv]; exact read8_write32_congr _ _ _ (h.low.2.2.2.2.2.2.1 a ha)
    · have hoff : Off a ea 4 := off_of_ne4 fun i hi e => ha (e ▸ hs i hi)
      rw [read8_write32_off _ _ _ _ hoff, read8_write32_off _ _ _ _ hoff]
      exact h.low.2.2.2.2.2.2.1 a ha

end Q804.New

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A doubleword store under `XI`. -/
theorem xstepStr {S : Secrets} {T : Bool → State} (htl : TokLike St) (o : Nat) (sz : MemWidth)
    (rt : Reg) (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hw : ∀ b, RwN (T b).mem ea sz.bytes)
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (h : TReach k St (fun b => { T b with mem := (T b).mem.writeSized sz ea (v b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St T Q :=
  tstepStr _ o sz rt addr ea v hdec rfl ho h4 hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hal hea hw hv h

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewExec
/-!
# q804 `new:`: instruction lemmas (`stp`/`ldp` with write-back, `csel`, `csinc`, `cmp` immediate)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

/-- `csel xd, xn, xm, c`. -/
theorem exec_csel (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m),
                 pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, hc]

/-- `csinc xd, xn, xzr, c`. -/
theorem exec_csincz (s : State) (d n : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSINC (.gpr d) (.gpr n) .xzr c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else 1#64),
                 pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hc]

/-- `cmp xn, #imm`. -/
theorem exec_cmpi (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := cmp64 (s.regs.read n) (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, cmp64, CpuState.setPState]

/-- `GT` after `cmp x, #0` for `x < 2^63`: `x > 0`. -/
theorem cond_gt0 (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    ConditionHolds .GT (cmp64 x 0#64) = decide (0 < x.toNat) := by
  have hz : (cmp64 x 0#64).z = decide (x = 0#64) := cmp64_z x 0#64
  have hn : (cmp64 x 0#64).n = false := by
    simp only [cmp64, AddWithCarry64, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_setWidth, if_true]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  have hv : (cmp64 x 0#64).v = false := by
    simp only [cmp64, AddWithCarry64, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_setWidth, if_true, BitVec.toNat_signExtend]
    have h1 : (~~~0#64 : BitVec 64).msb = true := by decide
    have h2 : x.msb = false := by
      rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; omega
    rw [h1, h2]
    simp only [if_true, Bool.false_eq_true, if_false, Nat.add_zero]
    rw [bne_eq_false_iff_eq]
    congr 1
    simp only [eq_iff_iff]
    omega
  show (!(cmp64 x 0#64).z && ((cmp64 x 0#64).n == (cmp64 x 0#64).v)) = _
  rw [hz, hn, hv]
  by_cases h : x = 0#64
  · subst h; decide
  · have : 0 < x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) h
      · exact h0
    simp [h, this]

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewCall
/-!
# q804 `new:`: crossing a `CtCall` contract under `XI`, and `OPENSSL_malloc`

`xcall` crosses any callee contract from a pair under `XI S` (the caller's secrets `S`), giving
the callee's postcondition and the low-equivalence for its output secrets. `xi_after` rebuilds
`XI` after the call. `xcall_malloc` is `OPENSSL_malloc` (`OsslOk.malloc`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A call under `XI` (any `CtCall` contract). -/
theorem xcall {entry : BitVec 64} {P : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post : P → State → State → Prop}
    (hc : CtCall (kernelProgram k) entry Pre secIn secOut Post) (pp : P)
    (htl : TokLike St) {S : Secrets} {T : Bool → State} (hX : XI S T)
    (hpc : ∀ b, (T b).pc = entry) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites entry) (hne : r ≠ entry)
    (hpre : ∀ b, Pre pp (T b)) (hlow : LowEq (secIn pp) (T false) (T true))
    (h : ∀ U : Bool → State, (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut pp (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post pp (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  refine treach_call (Q := Q) hc pp hpc (fun b => (hX.good b).2.1) hX.il (fun b hc => ?_)
    (fun b => ⟨hX.envok b, (hX.good b).2.2, hal b,
      by show (T b).regs.read 30#5 ∈ _; rw [hr30 b]; exact hrs, hpre b⟩)
    hlow (fun b => mainStop_of_tokLike htl _ b) (fun _ U h1 h2 h3 h4 => h U h1 h2 h3 h4)
  rcases hc with ⟨-, hc, -⟩ | ht
  · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, hr30 b] at hc
    exact hne hc.symm
  · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hX.good b).2.1] at hc <;> cases hc

/-- `XI` after a call that returned (`AbiReturn`), for output secrets inside `S`. -/
theorem xi_after {S S' : Secrets} {T U : Bool → State} (hX : XI S T)
    (hil : ∀ b, ImageLoaded (U b)) (hlow : LowEq S' (U false) (U true)) (hs : S'.Sub S)
    (hk : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) (hrun : ∀ b, (U b).status = .Running) :
    XI S U :=
  ⟨fun b => ⟨code_of_loaded (hil b), hrun b, by rw [(hk b).2]; exact (hX.good b).2.2⟩, hil,
    fun b => envOk_of_kept (hX.envok b) (hk b).1, lowEq_mono hs hlow⟩

theorem lowEq_pub030 {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂)
    (h0 : s₁.regs.read 0#5 = s₂.regs.read 0#5) (h30 : s₁.regs.read 30#5 = s₂.regs.read 30#5) :
    LowEq (pub030 S) s₁ s₂ :=
  lowEq_pubRegs (fun i => i = 0#5 ∨ i = 30#5)
    (fun i hi => by rcases hi with rfl | rfl <;> assumption) h

/-- The allocator's output secrets lie in `S` when `S` is `AfterClosed` and holds the stack. -/
theorem heapSecOut_sub {S : Secrets} (hcl : AfterClosed S) (p : HeapArgs) (s₀ : State)
    (hp : p.sec = pub030 S) (hstk : ∀ a, stackBelow p.stackLo s₀.sp a → S.mem a) :
    (heapSecOut p s₀).Sub S := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
  · rcases hi with h | ⟨h, -⟩
    · rw [hp] at h; exact h.1
    · exact hcl.regs i h
  · rcases hi with h | h
    · rw [hp] at h; exact h
    · exact hcl.vlo i h
  · rcases ha with h | h
    · rw [hp] at h; exact h
    · exact hstk a h

/-- `OPENSSL_malloc(req)` under `XI`. -/
theorem xcall_malloc {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} {T : Bool → State}
    (env : HeapEnv) (L : Live) (R bb nn tt req : Nat) (lo : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = osslMallocAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites osslMallocAddr)
    (hne : r ≠ osslMallocAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo osslStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : req + 8 < 2 ^ 64 ∧ req + 8 ≤ R ∧ mallocPhysCost (req + 8) ≤ bb ∧
      mapCountCost (req + 8) ≤ nn ∧ mapByteCost (req + 8) ≤ tt)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (fun _ => False) (fun _ => False) (T b) (U b) ∧
        FreshBlock env.others L (U b).mem ((U b).regs.read 0 - 8#64) (req + 8) ∧
        readLe (U b).mem ((U b).regs.read 0 - 8#64) 8 = req ∧
        HInv env (L ++ [((U b).regs.read 0 - 8#64, req + 8)]) R (bb - mallocPhysCost (req + 8))
          (nn - mapCountCost (req + 8)) (tt - mapByteCost (req + 8)) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := mArgs S L R bb nn tt req lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hO.malloc env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · refine ⟨⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), ?_, hstko b⟩,
      hhooks b, hhs, hstk b⟩, h0 b, hreq⟩
    obtain ⟨s1, s2, s3⟩ := hstk b
    exact ⟨by simp only [pp, mArgs, osslStackNeed, heapStackNeed] at s1 ⊢; omega, s2, s3⟩
  intro U hcs hil hlowU hpost
  have hsp0 : (T false).sp = (T true).sp := hX.low.2.2.2.2.2.2.2.1
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => (hpost b).2.2.1.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  have hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (h | ⟨-, h⟩)
      · exact h.2 (Or.inl rfl)
      · exact h rfl)
  exact h U hX' (fun b => (hpost b).2.2) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hx0

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecret
/-!
# q804: `secret(n, room)` (`0x100382c`), its prologue

```
100382c stp  x29, x30, [sp, #-48]!     1003844 mov  x29, sp
1003830 cmp  x0, x1                    1003848 cmp  x8, #1
1003834 stp  x20, x19, [sp, #32]       100384c csinc x0, x8, xzr, hi
1003838 mov  x19, x0                   1003850 bl   OPENSSL_malloc
100383c csel x8, x0, x1, hi
1003840 str  x21, [sp, #16]
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}


/-! ## Small helpers -/

theorem treach_congr {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : TReach k St U' Q) :
    TReach k St U Q := by
  have : U = U' := funext e
  subst this; exact h

theorem xi_congr {S : Secrets} {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : XI S U) : XI S U' := by
  have : U = U' := funext e
  subst this; exact h

/-- Writing a register keeps the public registers equal when the value is public or the register
secret. -/
theorem pubw {S : Secrets} {R : Bool → RegFile}
    (hR : ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i) (d : BitVec 5)
    (v : Bool → BitVec 64) (hv : ¬ S.regs d → v false = v true) :
    ∀ i : BitVec 5, ¬ S.regs i → ((R false).write d (v false)).read i = ((R true).write d (v true)).read i := by
  intro i hi
  rw [rd_write, rd_write]
  by_cases e : i = d
  · subst e; simp only [if_true]; exact hv hi
  · simp only [e, if_false]; exact hR i hi

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecLoop
/-!
# q804: `secret(n, room)`'s read loop: the invariant `SecL` at `0x1003860`

`SecL … T0 u m n off d W`: run state `W` at the loop head of the `secret` call entered at `T0`,
having read `d` of `n` bytes into the `OPENSSL_malloc` block `u` of `m` bytes.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InVmlock, InThreadDesc, InRange, InImage, gotAddr, gotLen,
    libcAddr, vmlockAddr, threadDescAddr, BitVec.toNat_ofNat] at *; omega

theorem envKept_trans {s₁ s₂ s₃ : State} (h1 : EnvKept s₁ s₂) (h2 : EnvKept s₂ s₃) : EnvKept s₁ s₃ :=
  ⟨h2.1.trans h1.1, fun a ha => ⟨(h2.2.1 a ha).1.trans (h1.2.1 a ha).1,
    (h2.2.1 a ha).2.trans (h1.2.1 a ha).2⟩, fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩

/-! ## `secret`'s request -/

/-! ## The prologue's memory -/

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewExitV
/-!
# q804: the exit path's view (`ExitView`) survives a memory frame that misses its bytes
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

theorem exitBytes_facts {a : BitVec 64} (h : ExitBytes a) :
    InImage a ∧ ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [ExitBytes, ExitStatics, InRange, InImage, HeapStatic, InErrno, finiBoundsAddr,
    oflHeadAddr, oflLockAddr, stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr,
    libcAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, errnoAddr, BitVec.toNat_ofNat,
    BitVec.toNat_add] at *
  omega

theorem readLe_keep {fp : BitVec 64 → Prop} {s s' : State} (hf : MemFrame fp s s')
    (hfp : ∀ a, ExitBytes a → ¬ fp a) (A : BitVec 64) (l : Nat)
    (hsub : ∀ j, j < l → ExitBytes (A + BitVec.ofNat 64 j)) :
    readLe s'.mem A l = readLe s.mem A l :=
  readLe_congr fun j hj => (hf _ (hfp _ (hsub j hj))).2.2

theorem exitView_frame {fp : BitVec 64 → Prop} {s s' : State} (hv : ExitView s) (hk : EnvKept s s')
    (hf : MemFrame fp s s') (hfp : ∀ a, ExitBytes a → ¬ fp a) : ExitView s' := by
  have hpv : ∀ a, ExitBytes a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a :=
    fun a ha => hk.2.1 a (exitBytes_facts ha).1
  have rng : ∀ (A : BitVec 64) (l off len : Nat), A.toNat + off + len ≤ 2 ^ 64 → off + l ≤ len →
      (∀ a, InRange A len a → ExitBytes a) →
      ∀ j, j < l → ExitBytes (A + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro A l off len h1 h2 h3 j hj
    apply h3
    unfold InRange
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : off < 2 ^ 64 := by omega
    have : j < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have e0 : ∀ A : BitVec 64, A = A + BitVec.ofNat 64 0 := fun A => by simp
  have keep : ∀ (A : BitVec 64) (l off len : Nat), A.toNat + off + len ≤ 2 ^ 64 → off + l ≤ len →
      (∀ a, InRange A len a → ExitBytes a) →
      readLe s'.mem (A + BitVec.ofNat 64 off) l = readLe s.mem (A + BitVec.ofNat 64 off) l :=
    fun A l off len h1 h2 h3 => readLe_keep hf hfp _ l (rng A l off len h1 h2 h3)
  have fb : ∀ a, InRange finiBoundsAddr 16 a → ExitBytes a := fun a h => Or.inl (Or.inl h)
  have oh : ∀ a, InRange oflHeadAddr 8 a → ExitBytes a := fun a h => Or.inl (Or.inr (Or.inl h))
  have ol : ∀ a, InRange oflLockAddr 4 a → ExitBytes a := fun a h => Or.inl (Or.inr (Or.inr (Or.inl h)))
  have su : ∀ a, InRange stdinUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have so : ∀ a, InRange stdoutUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have se : ∀ a, InRange stderrUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have sf : ∀ a, InRange stderrFileAddr 0xe8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := hv
  refine ⟨fun a ha => isReadable_of_pv (hpv a ha).1 (hpv a ha).2 (v1 a ha),
    fun a ha => isRw_of_pv (hpv a (ol a ha)).1 (hpv a (ol a ha)).2 (v2 a ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have a1 := keep finiBoundsAddr 8 0 16 (by decide) (by decide) fb
    have a2 := keep finiBoundsAddr 8 8 16 (by decide) (by decide) fb
    rw [← e0] at a1
    rw [a1, show finiBoundsAddr + 8#64 = finiBoundsAddr + BitVec.ofNat 64 8 from rfl, a2]; exact v3
  · have a1 := keep oflHeadAddr 8 0 8 (by decide) (by decide) oh
    rw [← e0] at a1; rw [a1]; exact v4
  · have a1 := keep oflLockAddr 4 0 4 (by decide) (by decide) ol
    rw [← e0] at a1; rw [a1]; exact v5
  · have hb : ExitBytes (libcAddr + 3#64) := Or.inr (by
      unfold InRange libcAddr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [(hf _ (hfp _ hb)).2.2]; exact v6
  · have a1 := keep stdinUsedAddr 8 0 8 (by decide) (by decide) su
    rw [← e0] at a1; rw [a1]; exact v7
  · have a1 := keep stdoutUsedAddr 8 0 8 (by decide) (by decide) so
    rw [← e0] at a1; rw [a1]; exact v8
  · have a1 := keep stderrUsedAddr 8 0 8 (by decide) (by decide) se
    rw [← e0] at a1; rw [a1]; exact v9
  · have a1 := keep stderrFileAddr 4 0x8c 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x8c#64 = stderrFileAddr + BitVec.ofNat 64 0x8c from rfl, a1]; exact v10
  · have a1 := keep stderrFileAddr 8 8 0xe8 (by decide) (by decide) sf
    have a2 := keep stderrFileAddr 8 0x10 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x8#64 = stderrFileAddr + BitVec.ofNat 64 8 from rfl,
      show stderrFileAddr + 0x10#64 = stderrFileAddr + BitVec.ofNat 64 0x10 from rfl, a1, a2]; exact v11
  · have a1 := keep stderrFileAddr 8 0x28 0xe8 (by decide) (by decide) sf
    have a2 := keep stderrFileAddr 8 0x38 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x28#64 = stderrFileAddr + BitVec.ofNat 64 0x28 from rfl,
      show stderrFileAddr + 0x38#64 = stderrFileAddr + BitVec.ofNat 64 0x38 from rfl, a1, a2]; exact v12

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecRead
/-!
# q804: one `read` of `secret`'s loop (`0x1003860`–`0x1003870`, then `read(0, u + d, n - d)`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem u_ge8 {u : BitVec 64} {m : Nat} (hne : u - 8#64 ≠ 0#64) (hu : (u - 8#64).toNat + (m + 8) ≤ 2 ^ 48) :
    8 ≤ u.toNat := by
  rcases Nat.lt_or_ge u.toNat 8 with h | h
  · exfalso
    rw [BitVec.toNat_sub] at hu; simp only [BitVec.toNat_ofNat] at hu
    rw [Nat.mod_eq_of_lt (by omega)] at hu; omega
  · exact h

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecStep
/-!
# q804: the rest of an iteration of `secret`'s loop (`0x1003874`–`0x1003880`), or `exit(2)`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem readBytes_split (m : Memory) (a : BitVec 64) (d r : Nat) :
    readBytes m a (d + r) = readBytes m a d ++ readBytes m (a + BitVec.ofNat 64 d) r := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp]
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem take_drop_split (l : List (BitVec 8)) (off d r : Nat) :
    (l.drop off).take (d + r) = (l.drop off).take d ++ (l.drop (off + d)).take r := by
  rw [List.take_add, List.drop_drop]

theorem ofNat_sub_ofNat (a b : Nat) (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := a) ha, Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := a - b) (by omega)]
  omega

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecEnd
/-!
# q804: `secret(n, room)` as a call lemma (`treach_secret`)

The loop (`sec_loop`, by induction on the bytes left), the epilogue (`sec_epi`) and the whole call.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem xi_regs' {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i) :
    XI S (fun b => { T b with regs := Rf b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, l4, l5, l6, l7, l8, rfl, l10, l11, l12, l13, l14, l15⟩⟩

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewGrow
/-!
# q804 `new:`: the table's growth (`0x1001afc`-`0x1001b24`), to `GAt`

```
1001afc lsl  x8, x24, #1            ; ubfm x8, x24, #63, #62
1001b00 cmp  x24, #0
1001b04 mov  w9, #4
1001b08 csel x23, x9, x8, eq        ; nc = cap ? 2 * cap : 4
1001b0c lsl  x1, x23, #4            ; 16 * nc
1001b10 bl   realloc
1001b14 cbz  x0, 0x1002974          ; dead (a fresh block is not null)
1001b18 adrp x8, 0x1011000
1001b1c str  x0, [x8, #8]           ; slots
1001b20 adrp x8, 0x1011000
1001b24 str  x23, [x8, #0x18]       ; cap
```
`realloc` is `HeapOk_v2.realloc` of the table block (capacity `≠ 0`) or `HeapOk_v2.realloc_null`
(capacity `0`, table `NULL`). The allocator contract is used for the program actually run, so
`grow_path'` takes `HeapOk_v2 (kernelProgram k) H`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

/-! ## `realloc` under `XI` -/

/-! ## Facts for the post-call part -/

theorem gr_post_mono {L : Live} {lo : BitVec 64} {X Y : BitVec 64 → Prop} {s₀ s : State}
    (h : HeapCallPost env L lo X X s₀ s) (hXY : ∀ a, X a → Y a) :
    HeapCallPost env L lo Y Y s₀ s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, memFrame_mono h2 fun a ha => ?_, fun a ha => h3 a ?_, h4⟩
  · rcases ha with ha | ha | ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hXY a ha))))
  · rcases ha with ha | ⟨ha, hn⟩
    · exact Or.inl ha
    · exact Or.inr ⟨ha, fun hx => hn (hXY a hx)⟩

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewFree
/-!
# q804 `new:`: `OPENSSL_free(u)` of an `OPENSSL_malloc` block under `XI` (`xcall_free`), and
`xcallOut` (a `CtCallOut` contract under `XI`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A call with a public output under `XI` (any `CtCallOut` contract). -/
theorem xcallOut {entry : BitVec 64} {P Wt : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → Wt → State → State → Secrets} {Post : P → Wt → State → State → Prop}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (pp : P)
    (htl : TokLike St) {S : Secrets} {T : Bool → State} (hX : XI S T)
    (hpc : ∀ b, (T b).pc = entry) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites entry) (hne : r ≠ entry)
    (hpre : ∀ b, Pre pp (T b)) (hlow : LowEq (secIn pp) (T false) (T true))
    (h : ∀ (w : Wt) (U : Bool → State), (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut pp w (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post pp w (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  refine treach_call (Q := Q) hc pp hpc (fun b => (hX.good b).2.1) hX.il (fun b hc => ?_)
    (fun b => ⟨hX.envok b, (hX.good b).2.2, hal b,
      by show (T b).regs.read 30#5 ∈ _; rw [hr30 b]; exact hrs, hpre b⟩)
    hlow (fun b => mainStop_of_tokLike htl _ b) h
  rcases hc with ⟨-, hc, -⟩ | ht
  · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, hr30 b] at hc
    exact hne hc.symm
  · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hX.good b).2.1] at hc <;> cases hc

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewFinA
/-!
# q804 `new:`: `0x1001bf8`-`0x1001c0c`, from `FAt` to `FinAt` (`OPENSSL_free` of the key, the
`live` byte)

```
1001bf8 mov  x0, x24
1001bfc bl   OPENSSL_free
1001c00 cmp  w25, #0
1001c04 mov  w0, w25
1001c08 cset w8, ne                ; csinc w8, wzr, wzr, eq
1001c0c strb w8, [x23, #9]
1001c10 bl   status                ; (stat_part)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem eraseIdx_mid {α : Type} (A B : List α) (k : α) : (A ++ [k] ++ B).eraseIdx A.length = A ++ B := by
  rw [List.append_assoc, List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewCtxF
/-!
# q804 `new:`: facts at `CAt` (hooks, stack, secrets, the key block)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.SlotopRep
/-!
# q804 `slotop`: the interpreter view and the secrets when one slot changes
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `DrvRep` slot by slot. -/
theorem drvRep_get {s : State} {st : St} (hr : DrvRep C env p s st) (j : Nat) (h1 : j < p.slots.length)
    (h2 : j < st.slots.length) : SlotRep C env s (p.slots[j]'h1) (st.slots[j]'h2) :=
  hr.2.2 (p.slots[j], st.slots[j]) (by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp⟩)

end Q804.Slotop
end

section
-- module Solutions.Q850V3.Q810D.Q804.SlotopZero
/-!
# q804 `slotop`: the `zero:` branch (`0x1002240`)

```
1002240 ldr  x0, [x19]              ; the slot's context
1002244 bl   EVP_AEAD_CTX_zero
1002248 mov  w8, #2
100224c strb w8, [x19, #9]          ; live := ZEROED
1002250 b    0x1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem slot_lt {v : Nat} {y : SlotPub} (hy : p.slots[v]? = some (some y)) : v < p.slots.length := by
  rcases Nat.lt_or_ge v p.slots.length with h | h
  · exact h
  · rw [List.getElem?_eq_none h] at hy; cases hy

/-- The interpreter's slot `v` from `DrvRep`. -/
theorem drvRep_slot' {s : State} {st : St} (hr : DrvRep C env p s st) {v : Nat} {y : SlotPub}
    (hy : p.slots[v]? = some (some y)) :
    ∃ c, st.slots[v]? = some (some c) ∧
      C env y.q c s ∧ c.aead = y.aead ∧ c.tagLen = y.tagLen ∧ c.zeroed = y.zeroed := by
  have hvl := slot_lt hy
  have hv2 : v < st.slots.length := by rw [hr.2.1]; exact hvl
  have h := drvRep_get hr v hvl hv2
  have e1 : p.slots[v]'hvl = some y := by
    rw [List.getElem?_eq_getElem hvl] at hy; exact Option.some.inj hy
  rw [e1] at h
  rw [List.getElem?_eq_getElem hv2]
  revert h
  cases st.slots[v]'hv2 with
  | none => simp [SlotRep]
  | some c => intro h; exact ⟨c, rfl, h⟩

end Q804.Slotop
end

section
-- module Solutions.Q850V3.SealDefs
/-!
# q850 `seal:`/`open:` (`do_seal_open`, `0x100297c`): definitions and small helpers

`SIn p s T sealing`: the pair `T` at `do_seal_open`'s first instruction, called from `main`
(`0x1001bac`, return address `0x1001bb0`) with the token in `x0` and `sealing` in `w1`; `main`'s
frame as at the token's entry except the loop index's slot (written with `p.i`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

theorem rd_w (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealEpi
/-!
# q850 `do_seal_open`'s epilogue (`0x10029bc`-`0x10029d8`) and its failure exit

```
10029b8 mov  w0, wzr                 ; failure (from the parse)
10029bc ldp  x20, x19, [sp, #0x90]
10029c0 ldp  x22, x21, [sp, #0x80]
10029c4 ldp  x24, x23, [sp, #0x70]
10029c8 ldp  x26, x25, [sp, #0x60]
10029cc ldp  x28, x27, [sp, #0x50]
10029d0 ldp  x29, x30, [sp, #0x40]
10029d4 add  sp, sp, #0xa0
10029d8 ret                          ; to 0x1001bb0
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop} {p : DrvArgs}

theorem nl_29 (o : Nat) (h1 : 0x1950 ≤ o) (h2 : o < 0x3000) :
    BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue := by
  constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
    simp [loopHead, mainEpilogue] at this <;> omega

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealRdCall
/-!
# q850: a generic `read(0, buf, len)` call under `XI` (`rd_call`)

From any pair at `read`'s entry (`x0 = 0`, `x1 = buf`, `x2 = len`, return address `ra`, the same
`sp0` in both runs) to its return: the count `r = readCount`, the effect `RdEff` per run, and `XI`
with the bytes read secret. No frame of the caller is assumed: the stack below `sp0` and the buffer
are the call's only footprint. Reused by every inlined `secret` loop (`rd_loop`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem rd_call (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} {X : Bool → State}
    (hcl : AfterClosed S) (hX : XI S X) (lo sp0 buf : BitVec 64) (len off : Nat) (ra : BitVec 64)
    (hra : ra ∈ returnSites readAddr) (hne : ra ≠ readAddr)
    (hpc : ∀ b, (X b).pc = readAddr) (hsp : ∀ b, (X b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hx0 : ∀ b, (X b).regs.read 0#5 = 0#64) (hx1 : ∀ b, (X b).regs.read 1#5 = buf)
    (hx2 : ∀ b, (X b).regs.read 2#5 = BitVec.ofNat 64 len) (hx30 : ∀ b, (X b).regs.read 30#5 = ra)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (X b).mem a ∧ ¬ InImage a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hbuf : ∀ b a, InRange buf len a → IsRw (X b).mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a)
    (hb48 : buf.toNat + len ≤ 2 ^ 48) (hin : ∀ b, StdinAt (X b) off)
    (h : ∀ (r : Nat) (U : Bool → State), r = readCount (X false).os.fs.stdin off len → r ≤ len →
      XI (addMem S (InRange buf r)) U → (∀ b, RdEff lo sp0 buf off r (X b) (U b)) →
      (∀ b, (U b).pc = ra) → TReach k St U Q) :
    TReach k St X Q := by
  let pp : PlainArgs IoArgs := { sec := pubIo S, stackLo := lo, arg := { buf := buf, n := len, off := off } }
  have hlowX : LowEq pp.sec (X false) (X true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hx0 false).trans (hx0 true).symm
      · exact (hx1 false).trans (hx1 true).symm
      · exact (hx2 false).trans (hx2 true).symm
      · exact (hx30 false).trans (hx30 true).symm) hX.low
  have hlen64 : len < 2 ^ 64 := by omega
  refine xcall hio.read pp htl hX hpc (fun b => by rw [hsp b]; exact hal) ra hx30 hra hne
    (fun b => ?_) hlowX ?_
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [readShape]; omega)⟩, by simp [readShape],
      by simp [readShape], by simp [readShape], fun i hi h => ?_,
      fun h => h.2 (Or.inr (Or.inr (Or.inr rfl))), fun x hx => ?_,
      fun x hx => by simp [readShape] at hx, fun x hx a ha => ?_, fun x hx a ha hs => ?_,
      fun x hx a ha hf => ?_, ⟨?_, ?_, fun a ha => ?_⟩⟩, hin b, ?_⟩
    · rcases i with _ | _ | _ | i
      · exact hx0 b
      · exact hx1 b
      · exact hx2 b
      · exact absurd hi (by simp [readShape])
    · have hi' : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by simp [readShape] at hi; omega
      apply h.2
      rcases hi' with e | e | e
      · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))))
    · simp [readShape, pp] at hx; subst hx
      exact ⟨hlen64, show buf.toNat + len ≤ 2 ^ 64 by omega⟩
    · simp [readShape, pp] at hx; subst hx; exact (hbuf b a ha).1
    · simp [readShape, pp] at hx; subst hx
      rw [hsp b] at hs
      exact (hbuf b a ha).2.2 hs
    · simp [readShape, pp] at hx; subst hx
      exact (hbuf b a ha).2.1 (frozen_image hf)
    · show lo.toNat + 256 ≤ (X b).sp.toNat
      rw [hsp b]; exact hlo
    · show (X b).sp.toNat ≤ 2 ^ 48
      rw [hsp b]; exact h48
    · rw [hsp b] at ha; exact hstk b a ha
    · show buf.toNat + len ≤ 2 ^ 48; exact hb48
  intro U hcs hil hlowU hpost
  let r := readCount (X false).os.fs.stdin off len
  have hlen : (X false).os.fs.stdin.length = (X true).os.fs.stdin.length :=
    hX.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrb : ∀ b, readCount (X b).os.fs.stdin off len = r := fun b => by
    cases b; rfl; simp only [r, readCount, hlen]
  have hr : r ≤ len := by simp only [r, readCount]; omega
  have hP : ∀ b, SysPost lo (InBuf (buf, readCount (X b).os.fs.stdin off len)) (X b) (U b) ∧
      (U b).regs.read 0 = len64 (readCount (X b).os.fs.stdin off len) ∧
      readBytes (U b).mem buf (readCount (X b).os.fs.stdin off len) =
        ((X b).os.fs.stdin.drop off).take (readCount (X b).os.fs.stdin off len) ∧
      ∃ e, (X b).os.fs.fds 0#64 = some e ∧ (U b).os = { (X b).os with fs := (X b).os.fs.setFd 0#64 (some { e with offset := off + readCount (X b).os.fs.stdin off len }) } :=
    fun b => (hpost b).2.2
  simp only [hrb] at hP
  have hsp' : ∀ b, SysPost lo (InBuf (buf, r)) (X b) (U b) := fun b => (hP b).1
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5)
      (fun a => InBuf (pp.arg.buf, readCount (X false).os.fs.stdin pp.arg.off pp.arg.n) a ∨
        stackBelow pp.stackLo (X false).sp a)).Sub (addMem S (InRange buf r)) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact hcl.regs i h
    · rcases hi with h | h
      · exact h
      · exact hcl.vlo i h
    · rcases ha with h | h | h
      · exact Or.inl h
      · right; exact h
      · left; apply hstkS
        simp only [pp] at h; rw [hsp false] at h; exact h
  have hXU : XI (addMem S (InRange buf r)) U :=
    xi_after (xi_mono hX ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => Or.inl ha⟩) hil hlowU hsub
      (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hsp' b).1.1)
  refine h r U rfl hr hXU (fun b => ⟨?_, fun i h1 h2 => ?_, fun i h1 h2 => (hsp' b).1.2.2.2.2 i h1 h2,
    (hP b).2.1, ?_, fun a _ => (hsp' b).2.2.1 a trivial, ⟨(hsp' b).2.2.2.1,
      fun a _ => (hsp' b).2.2.1 a trivial, fun a ha => ?_⟩, (hsp' b).2.2.2.2.1, (hP b).2.2.1,
      (hP b).2.2.2⟩) (fun b => ?_)
  · rw [(hsp' b).1.2.2.1]; exact hsp b
  · exact (hsp' b).1.2.2.2.1 i h1 h2
  · have := (hsp' b).2.1
    refine memFrame_mono this fun a ha => ?_
    rcases ha with ha | ha
    · exact Or.inl ha
    · right; rw [hsp b] at ha; exact ha
  · have hni : InImage a := frozen_image ha
    refine ((hsp' b).2.1 a ?_).2.2
    rintro (h' | h')
    · exact (hbuf b a (by unfold InBuf InRange at h'; unfold InRange; simp only at h'; omega)).2.1 hni
    · rw [hsp b] at h'; exact (hstk b a h').2 hni
  · rw [(hsp' b).1.2.1]; exact hx30 b

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealRdLoop
/-!
# q850: a generic inlined `read_all` loop (`rd_loop`), with explicit pc and registers

The loop `script.c`'s `secret` compiles to when inlined (`do_seal_open`, `do_scatter`,
`do_gather`, `do_vec`), at offset `o` (address `0x1001000 + o`), cursor `rC`, bytes left `rR`:

```
o+0x00 cbz  xR, o+0x28            ; all read
o+0x04 mov  w0, wzr
o+0x08 mov  x1, xC
o+0x0c mov  x2, xR
o+0x10 bl   read
o+0x14 cmp  x0, #0
o+0x18 add  xC, xC, x0
o+0x1c sub  xR, xR, x0
o+0x20 b.gt o
o+0x24 b    E                     ; short input: exit(2)
```

The caller's state is an abstract invariant `J d b w` (`d` bytes read), kept by register changes
outside `rC`, `rR` among `x19`–`x29`, and by `read`'s effect `RdEff`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem pcA (o j : Nat) : BitVec.ofNat 64 (0x1001000 + o) + BitVec.ofNat 64 j =
    BitVec.ofNat 64 (0x1001000 + (o + j)) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]

theorem pc_back (o : Nat) (h : o < 2 ^ 40) :
    BitVec.ofNat 64 (0x1001000 + (o + 0x20)) + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (0x1001000 + o) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem nlA {o j : Nat} (h1 : 0x1950 ≤ o) (h2 : o + j < 0x3000) :
    BitVec.ofNat 64 (0x1001000 + (o + j)) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + (o + j)) ≠ mainEpilogue :=
  nl_29 (o + j) (by omega) h2

theorem addMem_merge {S : Secrets} {u : BitVec 64} {d r n : Nat} (hun : u.toNat + n ≤ 2 ^ 48)
    (hdr : d + r ≤ n) :
    (addMem (addMem S (InRange u d)) (InRange (u + BitVec.ofNat 64 d) r)).Sub
      (addMem S (InRange u (d + r))) := by
  refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ?_⟩
  rcases ha with (h | h) | h
  · exact Or.inl h
  · right; unfold InRange at h ⊢; omega
  · right; unfold InRange at h ⊢
    rw [Q786.toNat_add_ofNat _ _ (by omega)] at h; omega

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBMal
/-!
# q850: a GENERIC inlined `secret` block: `OPENSSL_malloc` then the read loop (`mrd`)

Every inlined `secret(n, room)` of `script.c` (`do_seal_open`, `main`'s `scatter:`/`gather:`,
`do_vec`) compiles to: the request computed into `x0`, `bl OPENSSL_malloc` (offset `obl`), a few
caller-specific instructions (`cbz x0` to `exit(3)`, moves of the pointer into the loop's cursor
register and of `n` into its remaining register, maybe a store of the pointer), then the read loop
`rd_loop` (`RLCode o rC rR …`).

`mal_call`: the call `bl OPENSSL_malloc` at offset `obl` under `XI`, to its return with `MalPost`.
`mrd`: `mal_call`, then the caller's glue `hglue` (from the return to the loop head with the
caller's loop invariant `J u` at `d = 0`), then `rd_loop`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- GENERIC: `bl OPENSSL_malloc` at offset `obl` with `x0 = req`, under `XI S`. -/
theorem mal_call {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {obl : Nat} {offm : BitVec 64} (hm : MalCode obl offm)
    {env : HeapEnv} {L : Live} {R bb nn tt req : Nat} {lo sp0 : BitVec 64}
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + obl))
    (hsp : ∀ b, (T b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + osslStackNeed ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (h0 : ∀ b, (T b).regs.read 0#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (T b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : req + 8 < 2 ^ 64 ∧ req + 8 ≤ R ∧ mallocPhysCost (req + 8) ≤ bb ∧
      mapCountCost (req + 8) ≤ nn ∧ mapByteCost (req + 8) ≤ tt)
    (h : ∀ (u : BitVec 64) (U : Bool → State), XI S U → u ≠ 0#64 →
      (∀ b, MalPost HInv env L R bb nn tt lo req obl (T b) u (U b)) → TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨hdec, htgt, hra, hlo1, hhi1, h4⟩ := hm
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + obl + 4)
  have er : r = BitVec.ofNat 64 (0x1001000 + (obl + 4)) := by simp only [r, Nat.add_assoc]
  refine bl_step htl obl offm osslMallocAddr hdec (by omega) h4 (nl_29 obl hlo1 (by omega)) htgt
    hX.good hpc ?_
  have hX' : XI S (fun b => blS r osslMallocAddr (T b)) :=
    xi_regs' hX (fun b => (T b).regs.write 30#5 r) osslMallocAddr (fun i hi => by
      rw [rd_write, rd_write]; split
      · rfl
      · exact hX.low.1 i hi)
  have hrne : r ≠ osslMallocAddr := by
    rw [er]; intro e
    have := congrArg BitVec.toNat e
    simp only [osslMallocAddr, BitVec.toNat_ofNat] at this
    omega
  refine xcall_malloc hO htl env L R bb nn tt req lo hX' hcl (fun _ => rfl)
    (fun b => by show (T b).sp.toNat % 16 = 0; rw [hsp b]; exact hal) r
    (fun b => by show ((T b).regs.write 30#5 r).read 30#5 = r; rw [rws]) (by rw [er]; exact hra) hrne
    (fun b => by show ((T b).regs.write 30#5 r).read 0#5 = _; rw [rwn _ _ (by decide)]; exact h0 b)
    (fun b => hH.frame env _ _ _ _ _ (T b) _ (hinv b)
      ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)
    hsecL
    (fun b => ⟨by show _ ≤ (T b).sp.toNat; rw [hsp b]; exact hlo,
      by show (T b).sp.toNat ≤ _; rw [hsp b]; exact h48,
      fun a ha => by
        have ha' : stackBelow lo sp0 a := by rw [← hsp b]; exact ha
        exact ⟨(hstk b a ha').1, (hstk b a ha').2.1⟩⟩)
    (fun b a ha => by
      have ha' : stackBelow lo sp0 a := by rw [← hsp b]; exact ha
      exact (hstk b a ha').2.2)
    (fun a ha => hstkS a (by rw [← hsp false]; exact ha)) (fun b => hhooks b) hhs hreq ?_
  intro U hXU hpost hek hx0
  let u := (U false).regs.read 0#5
  have hu : ∀ b, (U b).regs.read 0#5 = u := fun b => by cases b; rfl; exact hx0.symm
  have hfr : ∀ b, FreshBlock env.others L (U b).mem (u - 8#64) (req + 8) := fun b => by
    have := (hpost b).2.1; rw [show (U b).regs.read 0 = u from hu b] at this; exact this
  have hu0 : u ≠ 0#64 := by
    intro e
    have := (hfr false).2.2.2.1
    rw [e, show ((0#64 : BitVec 64) - 8#64).toNat = 2 ^ 64 - 8 by decide] at this
    omega
  refine h u U hXU hu0 fun b => ?_
  obtain ⟨⟨⟨_, hpcU, hspU, hkeep, hvk⟩, hmf, hpk, hbs, hfs, htr, hsa, hsas, hsm, hsg⟩, -, hpre, hinvU⟩ :=
    hpost b
  rw [show (U b).regs.read 0 = u from hu b] at hpre hinvU
  refine ⟨?_, hspU, hu b, fun i h1 h2 => ?_, hvk, hinvU, hfr b, hpre, hmf, fun a ha => ?_, (hek b).1,
    (hek b).2, ⟨hbs, hfs, htr, hsa, hsas, hsm, hsg⟩⟩
  · rw [hpcU]; show ((T b).regs.write 30#5 r).read 30#5 = _; rw [rws, er]
  · rw [hkeep i h1 h2]
    show ((T b).regs.write 30#5 r).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h2)]
  · rcases ha with ha | ha
    · exact hpk a (Or.inl ha)
    · exact hpk a (Or.inr ⟨ha, id⟩)

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBA1
/-!
# q850 `seal:`/`open:`: facts at any body state (`BR`)

`sq_facts` (the slot's context), `bfp_not` (what `BFp` leaves alone), `bfr` (the frame since the
token's entry), `b_scr` (the scratch stack), `b_glob` (the driver's globals), `b_ent` (the slot's
table entry).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- What `BFp` does not hold. -/
theorem bfp_not {prog : Program} (hH : HeapOk_v2 prog H) {w : State} (hd : DrvMem H E env p w)
    {q : BitVec 64} (hq : ∀ a, CtxObj q a → InLive p.L a ∧ ¬ InLive p.O a) :
    (∀ x, env.others x → ¬ DrvScratch p x → ¬ BFp env p q x) ∧
    (∀ x, KeptImg x → ¬ BFp env p q x) ∧
    (∀ x, InLive p.L x → ¬ InLive p.O x → ¬ CtxObj q x → ¬ BFp env p q x) ∧
    (∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x) := by
  have hScr : ∀ x, DrvScratch p x → env.others x := fun x hx =>
    (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx)).1
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t w dH
  have hLo : ∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x := fun x ⟨e, he, hx⟩ =>
    ⟨((hl.2 e he).2 x hx).2.1, ((hl.2 e he).2 x hx).2.2⟩
  have hOL : ∀ x, InLive p.O x → InLive p.L x := fun x ⟨e, he, hx⟩ => ⟨e, dB.2.2.1 e he, hx⟩
  refine ⟨fun x ho hs h => ?_, fun x hk h => ?_, fun x hL hO hE h => ?_, hLo⟩
  · have hi := env.others_offImage x ho
    rcases h with h | h | h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · exact hs h
    · exact hi (errno_image h)
    · exact hi (errStatic_image h)
    · exact (hLo x (hOL x h)).1 ho
    · exact (hLo x (hq x h).1).1 ho
  · obtain ⟨hi, h1, h2, h3⟩ := hk
    rcases h with h | h | h | h | h | h | h
    · exact h.2.2 hi
    · exact h1 h
    · exact env.others_offImage x (hScr x h) hi
    · exact h3 h
    · exact h2 h
    · exact (hLo x (hOL x h)).2 hi
    · exact (hLo x (hq x h).1).2 hi
  · have hlo := hLo x hL
    rcases h with h | h | h | h | h | h | h
    · exact h.1 hL
    · exact hlo.2 (heapStatic_image h)
    · exact hlo.1 (hScr x h)
    · exact hlo.2 (errno_image h)
    · exact hlo.2 (errStatic_image h)
    · exact hO h
    · exact hE h

/-- A context object lies in its block. -/
theorem ctx_inBlock {x : SlotPub} (hb : (x.q - 8#64).toNat + (ctxSize + 8) ≤ 2 ^ 48) {a : BitVec 64}
    (ha : CtxObj x.q a) : InRange (ctxBlock x).1 (ctxBlock x).2 a := by
  obtain ⟨hq, a1, a2⟩ := ha
  unfold ctxBlock InRange
  simp only
  have hq8 : 8 ≤ x.q.toNat := by
    rcases Nat.lt_or_ge x.q.toNat 8 with hlt | hge
    · exfalso
      rw [BitVec.toNat_sub] at hb
      simp only [BitVec.toNat_ofNat] at hb
      have := x.q.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hb
      simp only [ctxSize] at hb
      omega
    · exact hge
  have he : (x.q - 8#64).toNat = x.q.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [he]; simp only [ctxSize] at a2 ⊢; omega

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBA4
/-!
# q850 `seal:`/`open:`: facts at the AEAD call (`BP4` and the callee's entry)

`aeadMem_off`/`aeadMem_pv` (the frame stores touch only `[f, f + 0x40)`), `blk_in` (a buffer in
its block), `bp4f` (the per-run facts at `BP4`: the live blocks, the scratch stack, the frame,
the slot's context and its representation at `Y`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- A buffer lies in its block. -/
theorem blk_in {u : BitVec 64} {n m : Nat} (h : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) (hnm : n ≤ m) :
    (u - 8#64).toNat + 8 = u.toNat ∧ u.toNat + n ≤ 2 ^ 48 ∧
    ∀ a, InRange u n a → InRange (u - 8#64) (max m 1 + 8) a := by
  have h8 : 8 ≤ u.toNat := by
    rcases Nat.lt_or_ge u.toNat 8 with hl | hl
    · exfalso
      rw [BitVec.toNat_sub] at h; simp only [BitVec.toNat_ofNat] at h
      have := u.isLt; omega
    · exact hl
  have e : (u - 8#64).toNat + 8 = u.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := u.isLt; omega
  refine ⟨e, by have := Nat.le_max_left m 1; omega, fun a ha => ?_⟩
  unfold InRange at ha ⊢; have := Nat.le_max_left m 1; omega

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBA7
/-!
# q850 `seal:`/`open:`: the context at the AEAD call and `open`'s verdict (`aead_ctx`)

The slot's context `c` (from the token's `DrvRep`) still represents the object at the callee's
entry; for `open`, its verdict on the bytes in the three buffers is the token's verdict `p.v`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem seg_len {p : DrvArgs} {y : State} {off n : Nat} (h : p.pos + off + n ≤ y.os.fs.stdin.length) :
    (seg p y off n).length = n := by
  unfold seg; simp only [List.length_take, List.length_drop]; omega

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP1
/-!
# q850 `seal:`/`open:` (prover F): the body's state `BR` at `PAt` and under steps

`lf` (facts of the token's entry), `xi_Y` (`XI` at `PAt`), `br0` (`BR` at `PAt`: no blocks, no
input read), `br_step` (GENERIC: a step changing memory only in the scratch stack outside the
frame's cells other than `[fq+0x20, fq+0x28)`, or in the body's blocks off the queue's, keeping
permissions and the OS state except standard input's offset), `br_regs` (registers, `pc`, flags).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem inLive_r {L Lx : Live} {a : BitVec 64} (h : InLive Lx a) : InLive (L ++ Lx) a := by
  obtain ⟨e, he, ha⟩ := h; exact ⟨e, List.mem_append_right _ he, ha⟩

theorem inLive_l {L Lx : Live} {a : BitVec 64} (h : InLive L a) : InLive (L ++ Lx) a := by
  obtain ⟨e, he, ha⟩ := h; exact ⟨e, List.mem_append_left _ he, ha⟩

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP2
/-!
# q850 `seal:`/`open:` (prover F): `b_exit2_pf`, `exit(2)` from `0x1002dec`

```
1dec mov w0, #2
1df0 bl  exit
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem exit_errS {a : BitVec 64} (h : ExitBytes a) : ¬ ErrStatic a := by
  simp only [ExitBytes, ExitStatics, ErrStatic, InRange, finiBoundsAddr, oflHeadAddr, oflLockAddr,
    stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr, libcAddr, bsslThreadLocalAddr,
    muslTsdAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat, BitVec.toNat_add] at *
  omega


end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP3
/-!
# q850 `seal:`/`open:` (prover F): `BR` across `OPENSSL_malloc` (`br_mal`) and standard input

`br_mal` (GENERIC): `BR` at the `bl OPENSSL_malloc` and `MalPost` give `BR` at the return with the
block `blk u m` appended to `Lx` and its credits spent. `br_stdin`: standard input at `p.pos + c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem errS_facts {a : BitVec 64} (h : ErrStatic a) : ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [ErrStatic, HeapStatic, InErrno, InRange, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, errnoAddr,
    BitVec.toNat_ofNat] at *
  omega

theorem readBytes_len (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP4
/-!
# q850 `seal:`/`open:` (prover F): GENERIC inlined `secret` block on `BAt` (`bsec`)

`bsec`: from `BAt` at `bl OPENSSL_malloc` (offset `obl`, `x0 = max m 1`) to the read loop's exit
`o + 0x28` with `n ≤ m` bytes of standard input read into the new block `blk u m`:
`mal_call`, `br_mal`, the caller's glue `hglue` (from the call's return `U` to the loop head `U'`,
keeping `BR`), then `rd_loop` with the invariant `BR` (input `c + d`), the bytes read, the
registers and memory of `U'` outside the buffer and the scratch stack. A short read goes to
`b_exit2_pf`. The caller's continuation (given inside `hglue`, so it may mention `U'`) gets
`BAt` at `o + 0x28` with the bytes secret and `RdDone` (registers, cursor, memory, bytes).
REUSABLE by any inlined `secret` of `do_seal_open` (nonce, ad, in).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem u_bnd {u : BitVec 64} {m : Nat} (hne : u - 8#64 ≠ 0#64)
    (hu : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) : 8 ≤ u.toNat ∧ u.toNat + m ≤ 2 ^ 48 ∧
      (u - 8#64).toNat = u.toNat - 8 := by
  have h8 := u_ge8 hne hu
  have e : (u - 8#64).toNat = u.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨h8, ?_, e⟩
  rw [e] at hu; omega

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP5
/-!
# q850 `seal:`/`open:` (prover F): helpers for the three `secret` blocks and the out block

`br_eq` (`BR` of a state with the same memory, OS, `tpidr`, `sp`), `br_st64` (a store into the
frame's cell `[fq + 0x20, fq + 0x28)`), `xLp` (a load of a value known in both runs into any
register), the credits (`costP_snoc`, `cred_k`), `blk_nf` (the body's blocks are off `others`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

variable {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-! ## Credits -/

theorem costP_snoc (L : Live) (e : BitVec 64 × Nat) : costP (L ++ [e]) = costP L + mallocPhysCost e.2 := by
  simp [costP]
theorem costC_snoc (L : Live) (e : BitVec 64 × Nat) : costC (L ++ [e]) = costC L + mapCountCost e.2 := by
  simp [costC]
theorem costB_snoc (L : Live) (e : BitVec 64 × Nat) : costB (L ++ [e]) = costB L + mapByteCost e.2 := by
  simp [costB]

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP6
/-!
# q850 `seal:`/`open:` (prover F): `b_nonce_pf`, the nonce block `0x1002c0c` to `0x1002c50`

```
1c0c cmp   x20, #1
1c10 csinc x0, x20, xzr, hi        ; max(nl, 1)
1c14 bl    OPENSSL_malloc
1c18 str   x0, [sp, #32]
1c1c cbz   x0, 1e24                ; exit(3): excluded (malloc returns non-null)
1c20 ldr   x22, [sp, #32]
1c24 mov   x24, x20
1c28 … read loop (x22 cursor, x24 left), short read -> b 1dec
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- `max n 1` by `cmp xn, #1; csinc x0, xn, xzr, hi`. -/
theorem csinc_max (n : Nat) (hn : n < 2 ^ 64) :
    (if ConditionHolds .HI (cmp64 (BitVec.ofNat 64 n) ((1#12 : BitVec 12).zeroExtend 64)) = true then
      BitVec.ofNat 64 n else 1#64) = BitVec.ofNat 64 (max n 1) := by
  rw [cond_hi']
  have e1 : ((1#12 : BitVec 12).zeroExtend 64).toNat = 1 := by decide
  have e2 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [e1, e2]
  by_cases h : 1 < n
  · simp only [h, decide_true, if_true]; rw [show max n 1 = n by omega]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; rw [show max n 1 = 1 by omega]


end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP7
/-!
# q850 `seal:`/`open:` (prover F): `b_ad_pf`, the additional data's block `0x1002c50` to `0x1002c94`

```
1c50 cmp   x27, #1
1c54 csinc x0, x27, xzr, hi        ; max(ad, 1)
1c58 bl    OPENSSL_malloc
1c5c cbz   x0, 1e24                ; exit(3): excluded (malloc returns non-null)
1c60 mov   x22, x0
1c64 mov   x24, x0
1c68 mov   x25, x27
1c6c … read loop (x24 cursor, x25 left), short read -> b 1dec
```
Also GENERIC helpers for the later blocks: `blk_bnd0`, `blk_parts0` (no `u - 8 ≠ 0` needed),
`rb_congr`, `blkOk_congr`, `blk_apart`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem blk_bnd0 {u : BitVec 64} {m : Nat} (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) :
    8 ≤ u.toNat ∧ u.toNat + m ≤ 2 ^ 48 ∧ (u - 8#64).toNat = u.toNat - 8 := by
  have hu8 : 8 ≤ u.toNat := by
    rcases Nat.lt_or_ge u.toNat 8 with h | h
    · exfalso
      rw [BitVec.toNat_sub] at hb; simp only [BitVec.toNat_ofNat] at hb
      rw [Nat.mod_eq_of_lt (by omega)] at hb; omega
    · exact h
  have hue : (u - 8#64).toNat = u.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨hu8, ?_, hue⟩
  rw [hue] at hb; omega

theorem blk_parts0 {u : BitVec 64} {m : Nat} (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) :
    (∀ a, InRange u m a → InRange (blk u m).1 (blk u m).2 a) ∧
    (∀ j, j < 8 → InRange (blk u m).1 (blk u m).2 (u - 8#64 + BitVec.ofNat 64 j) ∧
      ¬ InRange u m (u - 8#64 + BitVec.ofNat 64 j)) := by
  obtain ⟨hu8, hun, hue⟩ := blk_bnd0 hb
  refine ⟨fun a ha => ?_, fun j hj => ?_⟩
  · unfold blk InRange at *; simp only at *; rw [hue]; omega
  · have e : (u - 8#64 + BitVec.ofNat 64 j).toNat = u.toNat - 8 + j := by
      rw [toNat_add_ofNat _ _ (by omega), hue]
    unfold blk InRange; simp only; rw [e, hue]; omega

theorem rb_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

/-- `BlkOk` survives when the block's bytes are kept. -/
theorem blkOk_congr {w w' : State} {u : BitVec 64} {m : Nat} {bs : Bytes}
    (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) (hl : bs.length ≤ m)
    (h : ∀ a, InRange (blk u m).1 (blk u m).2 a → w'.mem.read8 a = w.mem.read8 a)
    (hk : BlkOk w u m bs) : BlkOk w' u m bs := by
  obtain ⟨hp1, hp2⟩ := blk_parts0 hb
  obtain ⟨-, hun, -⟩ := blk_bnd0 hb
  refine ⟨?_, ?_⟩
  · rw [← hk.pre]; exact readLe_congr fun j hj => h _ (hp2 j hj).1
  · rw [rb_congr (m := w.mem) fun j hj => h _ (hp1 _ (inRange_off _ _ _ (by omega) (by omega)))]
    exact hk.bytes


end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBQ6
/-!
# q850 `seal:`/`open:` (prover H): `b_fin` facts — the interpreter's step (`rep_fin`), the
contexts kept (`c_at`), `DrvBlocks` at the next parameter (`drvBlocks_next`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- `DrvBlocks` after the token: the queue's first-use blocks `N` (nonempty, off `p.L`) added. -/
theorem drvBlocks_next {N : Live} {Q' : List (BitVec 32)} (hB : DrvBlocks p)
    (hpw : (p.L ++ N).Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    (hne : ∀ e ∈ N, 0 < e.2) (hNL : ∀ e ∈ N, ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a) :
    DrvBlocks (errNext p N Q') := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  have nL : ∀ e ∈ N, e ∉ p.L := fun e he hL =>
    hNL e he e.1 (inRange_self (hne e he)) ⟨e, hL, inRange_self (hne e he)⟩
  have hpN : N.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a) :=
    (List.pairwise_append.1 hpw).2.1
  have nN : N.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hpN
    intro e f he _ h hef
    subst hef
    exact h e.1 (inRange_self (hne e he)) (inRange_self (hne e he))
  show (p.L ++ N).Nodup ∧ (p.ctxs.map SlotPub.q).Nodup ∧ (∀ e ∈ p.O ++ N, e ∈ p.L ++ N) ∧
    (∀ e ∈ p.tableBlock, e ∈ p.L ++ N ∧ e ∉ p.O ++ N) ∧
    (∀ x ∈ p.ctxs, ctxBlock x ∈ p.L ++ N ∧ ctxBlock x ∉ p.O ++ N) ∧
    ∀ e ∈ p.L ++ N, e ∈ p.O ++ N ∨ p.tableBlock = some e ∨ ∃ x ∈ p.ctxs, e = ctxBlock x
  refine ⟨?_, b2, fun e he => ?_, fun e he => ?_, fun x hx => ?_, fun e he => ?_⟩
  · exact List.nodup_append.2 ⟨b1, nN, fun a ha b hb hab => nL b hb (hab ▸ ha)⟩
  · rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ (b3 e h)
    · exact List.mem_append_right _ h
  · obtain ⟨h1, h2⟩ := b4 e he
    refine ⟨List.mem_append_left _ h1, fun h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact h2 h
    · exact nL e h h1
  · obtain ⟨h1, h2⟩ := b5 x hx
    refine ⟨List.mem_append_left _ h1, fun h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact h2 h
    · exact nL _ h h1
  · rcases List.mem_append.1 he with h | h
    · rcases b6 e h with h' | h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · exact Or.inl (List.mem_append_right _ h)

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBW1
/-!
# q850 (prover G): a generic `write(1, buf, len)` call under `XI` (`wr_call`)

The analogue of `rd_call` (SealRdCall) for `IoOk.write`: from any pair at `write`'s entry
(`x0 = 1`, `x1 = buf`, `x2 = len`, return address `ra`, the same `sp0` in both runs) to its return:
`x0 = min len maxRwCount`, the effect `WrEff` per run (memory changed only below `sp0`, the OS state
changed only in its trace), and `XI S` (the bytes written may be secret).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem wr_call (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} {X : Bool → State}
    (hcl : AfterClosed S) (hX : XI S X) (lo sp0 buf : BitVec 64) (len : Nat) (ra : BitVec 64)
    (hra : ra ∈ returnSites writeAddr) (hne : ra ≠ writeAddr)
    (hpc : ∀ b, (X b).pc = writeAddr) (hsp : ∀ b, (X b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hx0 : ∀ b, (X b).regs.read 0#5 = 1#64) (hx1 : ∀ b, (X b).regs.read 1#5 = buf)
    (hx2 : ∀ b, (X b).regs.read 2#5 = BitVec.ofNat 64 len) (hx30 : ∀ b, (X b).regs.read 30#5 = ra)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (X b).mem a ∧ ¬ InImage a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hbuf : ∀ b a, InRange buf len a → IsRw (X b).mem a ∧ ¬ stackBelow lo sp0 a)
    (hb48 : buf.toNat + len ≤ 2 ^ 48) (hout : ∀ b, StdoutOk (X b))
    (h : ∀ U : Bool → State, XI S U → (∀ b, WrEff lo sp0 len (X b) (U b)) →
      (∀ b, (U b).pc = ra) → TReach k St U Q) :
    TReach k St X Q := by
  let pp : PlainArgs IoArgs := { sec := pubIo S, stackLo := lo, arg := { buf := buf, n := len, off := 0 } }
  have hlowX : LowEq pp.sec (X false) (X true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hx0 false).trans (hx0 true).symm
      · exact (hx1 false).trans (hx1 true).symm
      · exact (hx2 false).trans (hx2 true).symm
      · exact (hx30 false).trans (hx30 true).symm) hX.low
  have hlen64 : len < 2 ^ 64 := by omega
  have hrwN : ∀ b, RwN (X b).mem buf (min len maxRwCount) := fun b i hi =>
    (hbuf b _ (by
      unfold InRange
      rw [Q786.toNat_add_ofNat _ _ (by omega)]
      omega)).1
  refine xcall hio.write pp htl hX hpc (fun b => by rw [hsp b]; exact hal) ra hx30 hra hne
    (fun b => ?_) hlowX ?_
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [writeShape]; omega)⟩, by simp [writeShape],
      by simp [writeShape], by simp [writeShape], fun i hi h => ?_,
      fun h => h.2 (Or.inr (Or.inr (Or.inr rfl))), fun x hx => ?_,
      fun x hx a ha => ?_, fun x hx => by simp [writeShape] at hx,
      fun x hx a ha hs => ?_, fun x hx => by simp [writeShape] at hx, ⟨?_, ?_, fun a ha => ?_⟩⟩,
      hout b, ?_, ?_⟩
    · rcases i with _ | _ | _ | i
      · exact hx0 b
      · exact hx1 b
      · exact hx2 b
      · exact absurd hi (by simp [writeShape])
    · have hi' : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by simp [writeShape] at hi; omega
      apply h.2
      rcases hi' with e | e | e
      · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))))
    · simp [writeShape, pp] at hx; subst hx
      exact ⟨hlen64, show buf.toNat + len ≤ 2 ^ 64 by omega⟩
    · simp [writeShape, pp] at hx; subst hx
      have hr := (hbuf b a ha).1
      exact ⟨⟨_, hr.1, rfl⟩, hr.2⟩
    · simp [writeShape, pp] at hx; subst hx
      rw [hsp b] at hs
      exact (hbuf b a ha).2 hs
    · show lo.toNat + 256 ≤ (X b).sp.toNat
      rw [hsp b]; exact hlo
    · show (X b).sp.toNat ≤ 2 ^ 48
      rw [hsp b]; exact h48
    · rw [hsp b] at ha; exact hstk b a ha
    · exact canRead_rw (hrwN b)
    · show buf.toNat + len ≤ 2 ^ 48; exact hb48
  intro U hcs hil hlowU hpost
  have hP : ∀ b, SysPost lo (fun _ => False) (X b) (U b) ∧
      (U b).regs.read 0 = len64 (min len maxRwCount) ∧
      ∃ t, (U b).os = { (X b).os with trace := t } :=
    fun b => ⟨(hpost b).2.2.1, (hpost b).2.2.2.1, _, (hpost b).2.2.2.2⟩
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5)
      (stackBelow pp.stackLo (X false).sp)).Sub S := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact hcl.regs i h
    · rcases hi with h | h
      · exact h
      · exact hcl.vlo i h
    · rcases ha with h | h
      · exact h
      · apply hstkS
        simp only [pp] at h; rw [hsp false] at h; exact h
  have hXU : XI S U :=
    xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hP b).1.1.1)
  refine h U hXU (fun b => ⟨?_, fun i h1 h2 => (hP b).1.1.2.2.2.1 i h1 h2,
    fun i h1 h2 => (hP b).1.1.2.2.2.2 i h1 h2, (hP b).2.1, ?_, fun a => (hP b).1.2.2.1 a trivial,
    (hpost b).1, (hpost b).2.1, (hP b).1.2.2.2.1, (hP b).2.2⟩) (fun b => ?_)
  · rw [(hP b).1.1.2.2.1]; exact hsp b
  · refine memFrame_mono (hP b).1.2.1 fun a ha => ?_
    rcases ha with ha | ha
    · exact ha.elim
    · rw [hsp b] at ha; exact ha
  · rw [(hP b).1.1.2.1]; exact hx30 b

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBW2
/-!
# q850 (prover G): a generic inlined `write_all` loop (`wr_loop`), with explicit pc and registers

The loop `script.c`'s `write_all` compiles to when inlined, at offset `o` (address
`0x1001000 + o`), cursor `rC`, bytes left `rR`, exit `cbz` offset `offZ`:

```
o+0x00 cbz  xR, offZ              ; all written
o+0x04 mov  w0, #1
o+0x08 mov  x1, xC
o+0x0c mov  x2, xR
o+0x10 bl   write
o+0x14 cmp  x0, #0
o+0x18 add  xC, xC, x0
o+0x1c sub  xR, xR, x0
o+0x20 b.gt o
```

`write` always transfers `min left maxRwCount > 0` bytes (`IoOk.write`), so the loop never leaves by
the fall-through after `b.gt` (exit(2)); it ends at `o + offZ` with all `n` bytes written. The
caller's state is an abstract invariant `J d b w` (`d` bytes written), kept by register changes
outside `rC`, `rR` among `x19`–`x29`, and by `write`'s effect `WrEff`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem maxRw_pos : 0 < maxRwCount := by decide

/-- One iteration from the head with `d < n` written: back to the head with
`d + min (n - d) maxRwCount`. -/
theorem wr_iter (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : WLCode o rC rR offZ offbl)
    {u sp0 lo : BitVec 64} {n d : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdoutOk w ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ stackBelow lo sp0 a))
    (hJwr : ∀ d b (w v : State), J d b w → d < n → WrEff lo sp0 (n - d) w v →
      J (d + min (n - d) maxRwCount) b v)
    {W : Bool → State} (hX : XI S W) (hW : WLHead o rC rR u sp0 n d J W)
    (hd : d < n)
    (hnext : ∀ W' : Bool → State, XI S W' →
      WLHead o rC rR u sp0 n (d + min (n - d) maxRwCount) J W' → TReach k St W' Q) :
    TReach k St W Q := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, hbl, hra, hrne, hlo', hhi, h4, c31, r31, hcr,
    ⟨c0, c1, c2, c30⟩, ⟨r0, r1, r2, r30⟩, hcb, hrb⟩ := hc
  have pW : ∀ i : BitVec 5, ¬ S.regs i → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hX.low.1 i hi
  have hnd : n - d ≠ 0 := by omega
  have hR0 : ∀ b, (W b).regs.read rR ≠ 0#64 := fun b => by
    rw [hW.xr b]; intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  -- cbz xR (not taken)
  refine xstepR' htl o (.cbz .W64 false (.gpr rR) offZ) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0) hlo' (by omega); simpa using this) hX hW.pc
    (fun b => by rw [exec_cbz64 _ _ _ r31, if_neg (hR0 b), hW.pc b, pcA]) pW ?_
  intro hX1
  -- mov w0, #1
  let R1 : Bool → RegFile := fun b => (W b).regs.write 0#5 ((1#16).zeroExtend 64)
  have pR1 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => (1#16).zeroExtend 64) (fun _ => rfl)
  refine xstepR' htl (o + 4) (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + (o + 8))) d1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 4) hlo' (by omega); simpa using this) hX1 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl, pcA, Nat.add_assoc]) pR1 ?_
  intro hX2
  -- mov x1, xC
  have hR1c : ∀ b, (R1 b).read rC = u + BitVec.ofNat 64 d := fun b => by
    show ((W b).regs.write 0#5 _).read rC = _
    rw [rd_write, if_neg c0, hW.xc b]
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 ((R1 b).read rC)
  have pR2 := pubw (R := R1) pR1 1#5 (fun b => (R1 b).read rC) (fun _ => by rw [hR1c, hR1c])
  refine xstepR' htl (o + 8) (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (o + 0xc))) d2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 8) hlo' (by omega); simpa using this) hX2 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl c31, pcA, Nat.add_assoc]) pR2 ?_
  intro hX3
  -- mov x2, xR
  have hR2r : ∀ b, (R2 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    show (((W b).regs.write 0#5 _).write 1#5 _).read rR = _
    rw [rd_write, if_neg r1, rd_write, if_neg r0, hW.xr b]
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 ((R2 b).read rR)
  have pR3 := pubw (R := R2) pR2 2#5 (fun b => (R2 b).read rR) (fun _ => by rw [hR2r, hR2r])
  refine xstepR' htl (o + 0xc) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (o + 0x10))) d3 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0xc) hlo' (by omega); simpa using this) hX3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl r31, pcA, Nat.add_assoc]) pR3 ?_
  intro hX4
  -- bl write
  let ra : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (o + 0x14))
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 ra
  have pR4 := pubw (R := R3) pR3 30#5 (fun _ => ra) (fun _ => rfl)
  refine xstepR' htl (o + 0x10) (.bl offbl) R4 writeAddr d4 (by omega) (by omega) (by simp)
    rfl (fun _ _ => rfl) (by have := nlA (o := o) (j := 0x10) hlo' (by omega); simpa using this)
    hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [pcA, Nat.add_assoc, hbl]) pR4 ?_
  intro hX5
  have hx0 : ∀ b, (R4 b).read 0#5 = 1#64 := fun b => by
    simp +decide only [R4, R3, R2, R1, rd_write, if_false, if_true, ↓reduceIte]
  have hx1 : ∀ b, (R4 b).read 1#5 = u + BitVec.ofNat 64 d := fun b => by
    have := hR1c b
    simp +decide only [R4, R3, R2, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hx2 : ∀ b, (R4 b).read 2#5 = BitVec.ofNat 64 (n - d) := fun b => by
    have := hR2r b
    simp +decide only [R4, R3, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hxr : ∀ b (i : BitVec 5), ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) →
      (R4 b).read i = (W b).regs.read i := by
    intro b i hi
    simp only [R4, R3, R2, R1, rd_write]
    simp only [show ¬ i = 30#5 from fun e => hi (Or.inr (Or.inr (Or.inr e))),
      show ¬ i = 2#5 from fun e => hi (Or.inr (Or.inr (Or.inl e))),
      show ¬ i = 1#5 from fun e => hi (Or.inr (Or.inl e)),
      show ¬ i = 0#5 from fun e => hi (Or.inl e), if_false]
  have hJX : ∀ b, J d b { W b with regs := R4 b, pc := writeAddr, pstate := (W b).pstate } :=
    fun b => hJreg d b (W b) (R4 b) writeAddr (W b).pstate (hW.j b) (fun i h1 h2 _ _ => hxr b i (by
      rintro (rfl | rfl | rfl | rfl) <;> simp at h1 h2))
  have hpre := fun b => hJpre d b _ (hJX b) hd
  have hud : (u + BitVec.ofNat 64 d).toNat = u.toNat + d := Q786.toNat_add_ofNat _ _ (by omega)
  refine wr_call hio htl hcl hX5 lo sp0 (u + BitVec.ofNat 64 d) (n - d) ra hra hrne
    (fun _ => rfl) (fun b => hW.sp b) hal hlo h48 hx0 hx1 hx2 (fun b => rws _ _ _)
    (fun b a ha => (hpre b).2.1 a ha) hstkS
    (fun b a ha => (hpre b).2.2 a ha) (by rw [hud]; omega) (fun b => (hpre b).1) ?_
  intro U hXU hU hUpc
  let r := min (n - d) maxRwCount
  have hr0 : 0 < r := by have := maxRw_pos; simp only [r]; omega
  have hrle : r ≤ n - d := Nat.min_le_left _ _
  have hr63 : r < 2 ^ 63 := by simp only [r, maxRwCount]; omega
  have hJU : ∀ b, J (d + r) b (U b) := fun b => hJwr d b _ (U b) (hJX b) hd (hU b)
  have pU : ∀ i : BitVec 5, ¬ S.regs i → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU.low.1 i hi
  have hUx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 r := fun b => (hU b).x0
  have hUc : ∀ b, (U b).regs.read rC = u + BitVec.ofNat 64 d := fun b => by
    rw [(hU b).keep rC hcb.1 hcb.2]
    show (R4 b).read rC = _
    rw [hxr b rC (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xc b
  have hUr : ∀ b, (U b).regs.read rR = BitVec.ofNat 64 (n - d) := fun b => by
    rw [(hU b).keep rR hrb.1 hrb.2]
    show (R4 b).read rR = _
    rw [hxr b rR (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xr b
  -- cmp x0, #0
  let P1 : PState := cmp64 (BitVec.ofNat 64 r) 0#64
  refine xstepR htl (o + 0x14) (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (U b).regs)
    sp0 (BitVec.ofNat 64 (0x1001000 + (o + 0x18))) (fun _ => P1) d5 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by have := nlA (o := o) (j := 0x14) hlo' (by omega); simpa using this) hXU hUpc
    (fun b => by rw [exec_cmpi0 _ _ rfl, hUx0 b, hUpc b, ← (hU b).sp, pcA, Nat.add_assoc]) pU
    (fun _ => rfl) ?_
  intro hY1
  -- add xC, xC, x0
  let R6 : Bool → RegFile := fun b => (U b).regs.write rC ((U b).regs.read rC + (U b).regs.read 0#5)
  have pR6 := pubw (R := fun b => (U b).regs) pU rC
    (fun b => (U b).regs.read rC + (U b).regs.read 0#5) (fun _ => by rw [hUc, hUc, hUx0, hUx0])
  refine xstepR' htl (o + 0x18) (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (o + 0x1c))) d6 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x18) hlo' (by omega); simpa using this) hY1 (fun _ => rfl)
    (fun b => by rw [exec_addr _ _ _ _ c31 c31 rfl, pcA, Nat.add_assoc]) pR6 ?_
  intro hY2
  -- sub xR, xR, x0
  have h6r : ∀ b, (R6 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm hcr)]; exact hUr b
  have h60 : ∀ b, (R6 b).read 0#5 = BitVec.ofNat 64 r := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm c0)]; exact hUx0 b
  let R7 : Bool → RegFile := fun b => (R6 b).write rR ((R6 b).read rR - (R6 b).read 0#5)
  have pR7 := pubw (R := R6) pR6 rR (fun b => (R6 b).read rR - (R6 b).read 0#5)
    (fun _ => by rw [h6r, h6r, h60, h60])
  refine xstepR' htl (o + 0x1c) (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (o + 0x20))) d7 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x1c) hlo' (by omega); simpa using this) hY2 (fun _ => rfl)
    (fun b => by rw [exec_subr _ _ _ _ r31 r31 rfl, pcA, Nat.add_assoc]) pR7 ?_
  intro hY3
  have h7c : ∀ b, (R7 b).read rC = u + BitVec.ofNat 64 (d + r) := fun b => by
    simp only [R7, R6]; rw [rwn _ _ hcr, rws, hUc b, hUx0 b, BitVec.add_assoc, BitVec.ofNat_add]
  have h7r : ∀ b, (R7 b).read rR = BitVec.ofNat 64 (n - (d + r)) := fun b => by
    simp only [R7]; rw [rws, h6r b, h60 b, ofNat_sub_ofNat _ _ hrle (by omega), Nat.sub_sub]
  have h7k : ∀ b (i : BitVec 5), i ≠ rC → i ≠ rR → (R7 b).read i = (U b).regs.read i := fun b i h1 h2 => by
    simp only [R7, R6]; rw [rwn _ _ h2, rwn _ _ h1]
  have hJ7 : ∀ b (pc' : BitVec 64), J (d + r) b { U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } :=
    fun b pc' => by
      have e : ({ U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } : State) =
          { U b with regs := R7 b, pc := pc', pstate := P1 } := by rw [← (hU b).sp]
      rw [e]; exact hJreg (d + r) b (U b) (R7 b) pc' P1 (hJU b) (fun i _ _ h1 h2 => h7k b i h1 h2)
  -- b.gt (taken)
  have hcg : ConditionHolds .GT P1 = true := by
    rw [cond_gt0 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega)]
    exact decide_eq_true hr0
  refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7 (BitVec.ofNat 64 (0x1001000 + o))
    d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x20) hlo' (by omega); simpa using this) hY3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [hcg, if_pos rfl, pc_back o (by omega)]) pR7 ?_
  intro hY4
  exact hnext _ hY4 ⟨fun _ => rfl, fun _ => rfl, h7c, h7r, fun b => hJ7 b _⟩

/-- The whole loop from its head with `d ≤ n` written: to `o + offZ` with all `n` bytes written. -/
theorem wr_loop (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : WLCode o rC rR offZ offbl)
    {u sp0 lo : BitVec 64} {n : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdoutOk w ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ stackBelow lo sp0 a))
    (hJwr : ∀ d b (w v : State), J d b w → d < n → WrEff lo sp0 (n - d) w v →
      J (d + min (n - d) maxRwCount) b v)
    (hdone : ∀ W : Bool → State, XI S W →
      (∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o) + offZ) → (∀ b, (W b).sp = sp0) →
      (∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 n) → (∀ b, J n b (W b)) → TReach k St W Q) :
    ∀ d (W : Bool → State), d ≤ n → XI S W → WLHead o rC rR u sp0 n d J W → TReach k St W Q := by
  suffices H : ∀ m d (W : Bool → State), n - d ≤ m → d ≤ n → XI S W →
      WLHead o rC rR u sp0 n d J W → TReach k St W Q from
    fun d W hd hX hW => H (n - d) d W (Nat.le_refl _) hd hX hW
  intro m
  induction m with
  | zero =>
    intro d W hm hd hX hW
    have e : d = n := by omega
    subst e
    -- cbz xR (taken)
    obtain ⟨d0, -, -, -, -, -, -, -, -, -, -, -, hlo', hhi, h4, -, r31, -, -, -, -, -⟩ := hc
    refine xstepR' htl o (.cbz .W64 false (.gpr rR) offZ) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + o) + offZ) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0) hlo' (by omega); simpa using this) hX hW.pc
      (fun b => by rw [exec_cbz64 _ _ _ r31, if_pos (by rw [hW.xr b]; simp), hW.pc b]) hX.low.1 ?_
    intro hX1
    exact hdone _ hX1 (fun _ => rfl) (fun b => hW.sp b) (fun b => hW.xc b)
      (fun b => hJreg d b (W b) (W b).regs _ (W b).pstate (hW.j b) (fun _ _ _ _ _ => rfl))
  | succ m ih =>
    intro d W hm hd hX hW
    rcases Nat.lt_or_ge d n with hdn | hdn
    · have := maxRw_pos
      exact wr_iter hio htl hcl hc hal hlo h48 hstkS hun hJreg hJpre hJwr hX hW hdn
        (fun W' hX' hW' => ih _ W' (by omega) (by omega) hX' hW')
    · exact ih d W (by omega) hd hX hW

end Q850.Seal
end

section
-- module Solutions.Q850V3.VecFrame
/-!
# q850 Task B: `do_vec`'s frame (`sp = p.sp - 0xf0`) under `WInv`

`do_vec` saves `x29, x30` at `sp + 0x90`, `x28, x27` at `+0xa0`, `x26, x25` at `+0xb0`,
`x24, x23` at `+0xc0`, `x22, x21` at `+0xd0`, `x20, x19` at `+0xe0`; `x29 = sp + 0x90`.
Ports of q788's `scr_q`, `rwN_q`, `wstp` from a `0x30`-byte frame to `0xf0`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem scr_vq {p : DrvArgs} (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (o i : Nat)
    (hoi : o + i < 0xf0) : DrvScratch p (vq p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold DrvScratch stackBelow vq
  have := p.sp.isLt
  simp only [drvStackNeed] at hlo
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem vq_al {p : DrvArgs} (hal : p.sp.toNat % 16 = 0) (hlo : 0xf0 ≤ p.sp.toNat) :
    (vq p).toNat % 16 = 0 := by
  unfold vq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem vq_toNat {p : DrvArgs} (hlo : 0xf0 ≤ p.sp.toNat) : (vq p).toNat = p.sp.toNat - 0xf0 := by
  unfold vq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := p.sp.isLt; omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecEpi
/-!
# q850 Task B: `do_vec`'s epilogue and its `return 0` exits

```
1002e78 mov  w0, wzr
1002e7c ldp  x20, x19, [sp, #0xe0]
1002e80 ldp  x22, x21, [sp, #0xd0]
1002e84 ldp  x24, x23, [sp, #0xc0]
1002e88 ldp  x26, x25, [sp, #0xb0]
1002e8c ldp  x28, x27, [sp, #0xa0]
1002e90 ldp  x29, x30, [sp, #0x90]
1002e94 add  sp, sp, #0xf0
1002e98 ret
```
`vec_epi`: the epilogue under `WInv` with the saved registers (`VSaved`) in the frame.
`vret_fail`: back in `main` with `w0 = 0` and memory changed only in the scratch stack and the
slot: `VRet` with `p' = p`. `vec_fail`: both, from `0x1002e78` or from `0x1002e7c` with `w0 = 0`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem cs_cases : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
    i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨
      i = 28#5 ∨ i = 29#5 := by decide

theorem epiRegs_cs (s : State) (tok : BitVec 64) (r : RegFile) (i : BitVec 5) (h1 : 19 ≤ i.toNat)
    (h2 : i.toNat ≤ 29) (h27 : i ≠ 27#5) : (epiRegs s tok r).read i = s.regs.read i := by
  unfold epiRegs
  rcases cs_cases i h1 h2 h27 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rd_write]

theorem epiRegs_lo (s : State) (tok : BitVec 64) (r : RegFile) (i : BitVec 5) (h : i.toNat ≤ 18) :
    (epiRegs s tok r).read i = r.read i := by
  unfold epiRegs
  have n : ∀ j : Nat, 19 ≤ j → j < 32 → i ≠ BitVec.ofNat 5 j := fun j h1 h2 e => by
    rw [e] at h; simp only [BitVec.toNat_ofNat] at h; omega
  simp only [rd_write, n 19 (by omega) (by omega), n 20 (by omega) (by omega), n 21 (by omega) (by omega),
    n 22 (by omega) (by omega), n 23 (by omega) (by omega), n 24 (by omega) (by omega),
    n 25 (by omega) (by omega), n 26 (by omega) (by omega), n 27 (by omega) (by omega),
    n 28 (by omega) (by omega), n 29 (by omega) (by omega), n 30 (by omega) (by omega)]
  rfl

theorem epiRegs_30 (s : State) (tok : BitVec 64) (r : RegFile) : (epiRegs s tok r).read 30#5 = vRetAddr := by
  unfold epiRegs; simp [rd_write]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecPro
/-!
# q850 Task B: `do_vec`'s prologue (`0x1002e2c`-`0x1002e64`)

```
1002e2c sub  sp, sp, #0xf0            1002e4c stp  x26, x25, [sp, #0xb0]
1002e30 mov  w8, #5                   1002e50 ldrb w10, [x9]           ; t[5] (t[6] for openvd)
1002e34 cmp  w1, #2                   1002e54 stp  x24, x23, [sp, #0xc0]
1002e38 stp  x29, x30, [sp, #0x90]    1002e58 stp  x22, x21, [sp, #0xd0]
1002e3c cinc x8, x8, cs               1002e5c cmp  w10, #':'
1002e40 stp  x28, x27, [sp, #0xa0]    1002e60 stp  x20, x19, [sp, #0xe0]
1002e44 add  x29, sp, #0x90           1002e64 b.ne 0x1002e78           ; return 0
1002e48 add  x9, x0, x8
```
`vec_pro`: to `0x1002e68` (the byte after the keyword is `:`) or `0x1002e78` (`return 0`), with
the saved registers in the frame (`VSaved`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}


/-! ## Flat states -/

theorem vq_ap (a c : Nat) (ha : a < 0x100) (hc : c < 0x100) (h : a + 8 ≤ c ∨ c + 8 ≤ a) :
    Apart (vq p + BitVec.ofNat 64 a) 8 (vq p + BitVec.ofNat 64 c) 8 :=
  apart_q _ a c (by omega) (by omega) h

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecSlot
/-!
# q850 Task B: `do_vec`'s slot digit loop (`0x1002eb8`-`0x1002ee0`)

```
1002eb8 dcore (c = x10, dg = x13, K = x8, M = x11, T = x12, A = x20; b.hi 0x1002e78)
1002ed0 ldurb w10, [x9, #-1]
1002ed4 add   x9, x9, #1
1002ed8 sub   w13, w10, #0x30
1002edc cmp   w13, #0xa
1002ee0 b.lo  1002eb8
```
At the head for the token's digit `i`: `x10` its byte, `x9 = tok + i + 2`, `x20` the value so far.
`vldb`: a byte load without write-back on flat states.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem nlo_ok {o : Nat} (h1 : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead)
    (h2 : BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue) : NLo o := ⟨h1, h2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF0
/-!
# q850 Task B: helpers for `do_vec`'s fields on flat states

`vst_self` (a state as a flat state), `vsaved_frame` (the saved registers after frame stores
below `0x90`), `vstr` (a 64/32-bit store into the frame), `vstpz` (`stp xzr, xzr, [x29, #off]`),
`vldr` (a load of a value known in both runs), frame read/write algebra.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem vsaved_frame {Y Y' : Bool → State} (hY : VSaved p s Y)
    (h : ∀ b c, 0x90 ≤ c → c + 8 ≤ 0xf0 →
      (Y' b).mem.read64 (vq p + BitVec.ofNat 64 c) = (Y b).mem.read64 (vq p + BitVec.ofNat 64 c)) :
    VSaved p s Y' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hY
  exact ⟨fun b => (h b 0x90 (by omega) (by omega)).trans (a1 b),
    fun b => (h b 0x98 (by omega) (by omega)).trans (a2 b),
    fun b => (h b 0xa0 (by omega) (by omega)).trans (a3 b),
    fun b => (h b 0xa8 (by omega) (by omega)).trans (a4 b),
    fun b => (h b 0xb0 (by omega) (by omega)).trans (a5 b),
    fun b => (h b 0xb8 (by omega) (by omega)).trans (a6 b),
    fun b => (h b 0xc0 (by omega) (by omega)).trans (a7 b),
    fun b => (h b 0xc8 (by omega) (by omega)).trans (a8 b),
    fun b => (h b 0xd0 (by omega) (by omega)).trans (a9 b),
    fun b => (h b 0xd8 (by omega) (by omega)).trans (a10 b),
    fun b => (h b 0xe0 (by omega) (by omega)).trans (a11 b),
    fun b => (h b 0xe8 (by omega) (by omega)).trans (a12 b)⟩

theorem vq_apn (a c k n : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hk : k ≤ 8)
    (hn : n ≤ 8) (h : a + k ≤ c ∨ c + n ≤ a) :
    Apart (vq p + BitVec.ofNat 64 a) k (vq p + BitVec.ofNat 64 c) n := by
  intro i hi
  unfold Off
  have := (vq p).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem rd_w64 (m : Memory) (a c : Nat) (v : BitVec 64) (ha : a < 0x100) (hc : c < 0x100)
    (h : a + 8 ≤ c ∨ c + 8 ≤ a) :
    (m.write64 (vq p + BitVec.ofNat 64 a) v).read64 (vq p + BitVec.ofNat 64 c) =
      m.read64 (vq p + BitVec.ofNat 64 c) :=
  read64_write64_apart _ _ _ _ (vq_apn c a 8 8 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem rd_w32 (m : Memory) (a c : Nat) (v : BitVec 32) (ha : a < 0x100) (hc : c < 0x100)
    (h : a + 4 ≤ c ∨ c + 8 ≤ a) :
    (m.write32 (vq p + BitVec.ofNat 64 a) v).read64 (vq p + BitVec.ofNat 64 c) =
      m.read64 (vq p + BitVec.ofNat 64 c) :=
  read64_write32_apart _ _ _ _ (vq_apn c a 8 4 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem x29_off (a : Nat) (off : BitVec 64) (h : (0x90#64 : BitVec 64) + off = BitVec.ofNat 64 a) :
    vq p + 0x90#64 + off = vq p + BitVec.ofNat 64 a := by
  rw [BitVec.add_assoc, h]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF3
/-!
# q850 Task B: the kind dispatch, `openv`'s end and `openvd`'s field `tl`

```
1fb8 cbz  w1, 0x2048          ; sealv: the field mt (VecF4)
1fbc mov  x22, xzr
1fc0 cmp  w1, #2
1fc4 b.ne 0x20cc              ; openv
1fc8 ldrb w9, [x10]           ; openvd: the field tl
1fcc cmp  w9, #0x3a
1fd0 b.ne 0x1e78
1fd4 ldrb w9, [x10, #1]!
1fd8 vdig0 (c = x9, A = x24); 1ff8 tl_loop; 2020 vdelim (c = x9)
203c str  w1, [sp, #68]
2040 stur x10, [x29, #-16]
2044 b    0x20d4
20cc str  w1, [sp, #68]       ; sealv, openv
20d0 mov  x24, xzr
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem cbz_kind (kind : Nat) (hk : kind ≤ 2) :
    (((BitVec.ofNat 64 kind).truncate 32).zeroExtend 64 == (0#64 : BitVec 64)) = decide (kind = 0) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide

theorem ne_kind (kind : Nat) (hk : kind ≤ 2) :
    ConditionHolds .NE (flagsWI .SUBS (BitVec.ofNat 64 kind) 0x002#12) = decide (kind ≠ 2) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide

theorem fields_len : ∀ (n : Nat) (s : Bytes) (vs : List Nat) (r : Bytes),
    fields n s = some (vs, r) → vs.length = n
  | 0, s, vs, r, h => by
    simp only [fields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, s, vs, r, h => by
    rw [fields] at h
    rcases hf : field maxLen s with _ | ⟨v, r1⟩
    · simp only [hf, Option.bind_eq_bind, Option.bind_none] at h; cases h
    · simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
      rcases hk : fields n r1 with _ | ⟨vs1, r2⟩
      · simp only [hk, Option.bind_none] at h; cases h
      · simp only [hk, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [fields_len n r1 vs1 r2 hk]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLBlue
/-!
# q850 Task B: the pieces of the two `list` parses (`vr_list1`, `vr_list2`, `vr_tail`)

* (`vr_enter` is proved as `vr_enter_pf` in VecR0.)
* `vastepR`: one register instruction under `VAt` (`x29` kept).
* (`vl_call` is proved as `vl_call_pf` in VecLR.)
* (`vr_free` is proved as `vr_free_pf` in VecLT, with `(hnl : NLo o)`.)
* (`vr_ret0` is proved as `vr_ret0_pf` in VecR0.)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

theorem lk64 {p : DrvArgs} {Lx : Live} {X : Nat → Prop} {W W' : Bool → State}
    (hK : LKeep p Lx X W W') (b : Bool) (c : Nat) (hc : c + 8 ≤ 0xf0) (hX : ∀ i, i < 8 → ¬ X (c + i)) :
    (W' b).mem.read64 (vq p + BitVec.ofNat 64 c) = (W b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
  Q786.read64_congr (P := fun a => ∃ i, i < 8 ∧ a = vq p + BitVec.ofNat 64 (c + i))
    (fun a ⟨i, hi, e⟩ => e ▸ hK.fr b (c + i) (by omega) (hX i hi)) _
    (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- One register instruction under `VAt`. -/
theorem vastepR (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h29 : ∀ b, (Rf b).read 29#5 = (T b).regs.read 29#5)
    (h : VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c
        (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q := by
  have hsp : ∀ b, (T b).sp = vq p := fun b => (hW.r b).sp
  refine xstepR htl o i Rf (vq p) pc' ps hdec ho h4 hi hcov hbase hnl hW.xi hW.pc
    (fun b => by rw [hx b, ← hsp b]) hpub hfl ?_
  intro hX
  have e : (fun b => ({ T b with regs := Rf b, sp := vq p, pc := pc', pstate := ps b } : State)) =
      (fun b => ({ T b with regs := Rf b, pc := pc', pstate := ps b } : State)) :=
    funext fun b => by rw [← hsp b]
  rw [e] at hX ⊢
  refine h ⟨hX, fun b => rfl, fun b => ?_, ⟨hW.sv.m90, hW.sv.m98, hW.sv.ma0, hW.sv.ma8, hW.sv.mb0,
    hW.sv.mb8, hW.sv.mc0, hW.sv.mc8, hW.sv.md0, hW.sv.md8, hW.sv.me0, hW.sv.me8⟩, hW.slotv, hW.kindm,
    fun b => (h29 b).trans (hW.x29 b)⟩
  have r := hW.r b
  exact ⟨r.sp, hz.hH.frame env _ _ _ _ _ (T b) _ r.inv
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    hz.hE.frame env _ _ (T b) _ r.einv ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, rfl⟩, r.lx, r.mf, r.pk, r.ek,
    fun x hx c hc => hz.hC.frame env _ _ (T b) _ (r.ck x hx c hc) (fun _ _ => ⟨rfl, rfl, rfl⟩),
    r.stdin, r.entries, r.fds, r.fd0, r.cle, r.osk⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLA
/-!
# q850 Task B: flat states under `XI` for `list` (`0x10038d0`-`0x1003a78`)

`lst U R sp pc ps m` is a state over a base `U` with registers, `sp`, `pc`, flags and memory given.
Under `XI S` with every register `x0`-`x18` and the flags secret:
* `lstepP`: an effect-free (DIT-covered) instruction (registers, `sp`, flags, `pc`);
* `lldbW`: `ldrb` with write-back (the caller gives the executor's equation);
* `lstr64`: a 64-bit store of a value known in both runs;
* `lstp`: `stp xa, xc, [sp, #oo]` (values known in both runs);
* `lldp`: `ldp xa, xc, [sp, #oo]` (values known in both runs).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok Q804.New

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem drv_regs {p : DrvArgs} (i : BitVec 5) : (drvSec p false).regs i ↔ i.toNat ≤ 18 := by
  simp [drvSec]

theorem pub_of {p : DrvArgs} {R : Bool → RegFile} (h : Pub R) :
    ∀ i : BitVec 5, ¬ (drvSec p false).regs i → (R false).read i = (R true).read i :=
  fun i hi => h i fun h' => hi ((drv_regs i).2 h')

/-- The registers outside `x0`-`x18` of a pair under `XI drvSec`. -/
theorem xpub {p : DrvArgs} {T : Bool → State} (hX : XI (drvSec p false) T) : Pub (fun b => (T b).regs) :=
  fun j hj => hX.low.1 j fun h => hj ((drv_regs j).1 h)

theorem pub_w {R : Bool → RegFile} (h : Pub R) (d : BitVec 5) (v : Bool → BitVec 64)
    (hv : d.toNat ≤ 18 ∨ v false = v true) : Pub (fun b => (R b).write d (v b)) := by
  intro j hj
  by_cases e : j = d
  · subst e; rw [rws, rws]
    rcases hv with h1 | h1
    · exact absurd h1 hj
    · exact h1
  · rw [rwn _ _ e, rwn _ _ e]; exact h j hj

theorem pub_w' {R : Bool → RegFile} (h : Pub R) (d : BitVec 5) (v : BitVec 64) :
    Pub (fun b => (R b).write d v) := pub_w h d (fun _ => v) (Or.inr rfl)

/-- One effect-free instruction on flat states. -/
theorem lstepP {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat) (i : Instr)
    (Ra Rb : Bool → RegFile) (sa sb pc' : BitVec 64) (psa psb : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = []) (hnl : NLo o)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)))
    (hx : ∀ b, execInstPure i (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)) =
      lst (U b) (Rb b) sb pc' (psb b) (m b))
    (hpub : Pub Rb)
    (h : XI (drvSec p false) (fun b => lst (U b) (Rb b) sb pc' (psb b) (m b)) →
      TReach k St (fun b => lst (U b) (Rb b) sb pc' (psb b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)) Q :=
  tstepA _ o i (fun b _ => lst (U b) (Rb b) sb pc' (psb b) (m b)) hdec rfl ho h4 hi hcov hbase hX.good
    (fun _ => rfl) (fun b => not_stop htl (hX.good b).2.1 hnl.1 hnl.2) hx
    (h (xi_congr (fun b => rfl) (xi_regs hX Rb sb pc' psb (pub_of hpub) (fun h => absurd trivial h))))

/-- `ldp xa, xc, [sp, #oo]` on flat states (values known in each run, public). -/
theorem lldp {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat) (a c : BitVec 5) (oo : BitVec 64)
    (Ra : Bool → RegFile) (sa : BitVec 64) (ps : Bool → PState) (m : Bool → Memory)
    (v1 v2 : Bool → BitVec 64) (he1 : v1 false = v1 true) (he2 : v2 false = v2 true)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr a) (.gpr c) (.Offset .sp oo)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hsa : sa.toNat % 16 = 0)
    (hr1 : ∀ b, RwN (m b) (sa + oo) 8) (hr2 : ∀ b, RwN (m b) (sa + oo + 8#64) 8)
    (hv1 : ∀ b, (m b).read64 (sa + oo) = v1 b) (hv2 : ∀ b, (m b).read64 (sa + oo + 8#64) = v2 b)
    (h : XI (drvSec p false) (fun b => lst (U b) (((Ra b).write a (v1 b)).write c (v2 b)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) →
      TReach k St (fun b => lst (U b) (((Ra b).write a (v1 b)).write c (v2 b)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  have hP : Pub Ra := xpub hX
  have hqa : ∀ b, checkAddrSPAligned (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b))
      (.Offset .sp oo) = true := fun b => by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
    show ((sa &&& 0b1111#64) == 0#64) = true
    exact spAligned_of hsa
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + o)) o a c (.Offset .sp oo) (sa + oo) v1 v2 hdec rfl ho h4
    ha hc hX.good (fun _ => rfl) (fun b => not_stop htl (hX.good b).2.1 hnl.1 hnl.2) hqa
    (fun b => by simp [evalAddrMode, CpuState.readReg64, lst]) hr1 hr2 hv1 hv2 ?_
  rw [pc_add4 _ o rfl]
  exact h (xi_congr (fun b => rfl) (xi_regs hX (fun b => ((Ra b).write a (v1 b)).write c (v2 b)) sa
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) ps
    (pub_of (R := fun b => ((Ra b).write a (v1 b)).write c (v2 b))
      (pub_w (pub_w hP a v1 (Or.inr he1)) c v2 (Or.inr he2))) (fun h => absurd trivial h)))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLB
/-!
# q850 Task B: `LR`, the body's per-run state without `sp` (for `list`'s frame)

* `LR`: `VR` without the stack pointer; `lr_of_vr`, `vr_of_lr`.
* `lfv`: facts of the token's entry (live blocks, scratch, contexts, queue).
* `lr_mem` (GENERIC): `LR` survives a change of registers, `sp`, `pc`, flags, and of memory in
  the scratch stack or the body's blocks (permissions kept).
* `lr_call` (GENERIC): `LR` across an allocator call (`HeapCallPost` with a freed range inside
  the body's blocks, the allocator's invariant at the new blocks `Lx'`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {si : Nat} {s0 y : State} {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat}

theorem lr_of_vr {w : State} (h : VR H E C env p si s0 y Lx O' Q' bb nn tt c w) :
    LR H E C env p si s0 y Lx O' Q' bb nn tt c w :=
  ⟨h.inv, h.einv, h.lx, h.mf, h.pk, h.ek, h.ck, h.stdin, h.entries, h.fds, h.fd0, h.cle, h.osk⟩

theorem vr_of_lr {w : State} (h : LR H E C env p si s0 y Lx O' Q' bb nn tt c w) (hsp : w.sp = vq p) :
    VR H E C env p si s0 y Lx O' Q' bb nn tt c w :=
  ⟨hsp, h.inv, h.einv, h.lx, h.mf, h.pk, h.ek, h.ck, h.stdin, h.entries, h.fds, h.fd0, h.cle, h.osk⟩

/-- Facts of the token's entry. -/
theorem lfv (hz : VEnv k H E C env p s Y kind vs j) :
    (∀ a, InLive p.L a → ¬ env.others a ∧ ¬ InImage a) ∧
    (∀ a, DrvScratch p a → env.others a ∧ ¬ InImage a) ∧
    (∀ x ∈ p.ctxs, ∀ a, CtxObj x.q a → InLive p.L a) ∧
    (∀ a, InLive p.O a → InLive p.L a) := by
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hd
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s false) dH
  exact ⟨fun a ⟨e, he, ha⟩ => ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩,
    fun a ha => ⟨(dReg a (Or.inr ha)).1, env.others_offImage a (dReg a (Or.inr ha)).1⟩,
    fun x hx a ha => (ctxObj_live hz.hH (tokEntry_drvMem hz.he false) hx ha).1,
    fun a ⟨e, he, ha⟩ => ⟨e, dB.2.2.1 e he, ha⟩⟩

/-- GENERIC: `LR` survives a change of registers, `sp`, `pc`, flags and of memory in `F` (the scratch
stack or the body's blocks), permissions kept. -/
theorem lr_mem (hz : VEnv k H E C env p s Y kind vs j) {w w' : State}
    (hr : LR H E C env p si s0 y Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive p.L a)
    {F : BitVec 64 → Prop} (hF : ∀ a, F a → DrvScratch p a ∨ InLive Lx a)
    (hmf : MemFrame F w w')
    (hpv : ∀ a, w'.mem.perm a = w.mem.perm a ∧ w'.mem.vmMeta a = w.mem.vmMeta a)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hos : w'.os = w.os) :
    LR H E C env p si s0 y Lx O' Q' bb nn tt c w' := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hFo : ∀ a, F a → ¬ InImage a := fun a ha => by
    rcases hF a ha with h | h
    · exact (hSc a h).2
    · exact (hLx a h).2.1
  have hkeep : ∀ a, ¬ F a → w'.mem.read8 a = w.mem.read8 a := fun a ha => (hmf a ha).2.2
  refine ⟨?_, ?_, hr.lx, ?_, fun a ha => ⟨(hpv a).1.trans (hr.pk a ha).1,
    (hpv a).2.trans (hr.pk a ha).2⟩, ⟨htp.trans hr.ek.1, fun a ha => ⟨(hpv a).1.trans (hr.ek.2.1 a ha).1,
    (hpv a).2.trans (hr.ek.2.1 a ha).2⟩, fun a ha => (hkeep a (fun hf => hFo a hf (frozen_image ha))).trans
    (hr.ek.2.2 a ha)⟩, fun x hx c h => ?_, by rw [hos]; exact hr.stdin, by rw [hos]; exact hr.entries,
    fun fd h => by rw [hos]; exact hr.fds fd h, by rw [hos]; exact hr.fd0, hr.cle, by rw [hos]; exact hr.osk⟩
  · refine hz.hH.frame env _ _ _ _ _ w w' hr.inv ⟨hpv, fun a hL ho _ => hkeep a (fun ha => ?_),
      by rw [hos], by rw [hos], by show w'.os.physMemAvail = w.os.physMemAvail; rw [hos], htp⟩
    rcases hF a ha with h | h
    · exact ho (hSc a h).1
    · exact hL (Q850.Seal.inLive_r h)
  · refine hz.hE.frame env O' Q' w w' hr.einv ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hkeep a (fun hf => ?_)⟩, htp⟩
    rcases ha with ha | ha
    · exact hFo a hf (errStatic_image ha)
    · rcases hF a hf with h | h
      · exact (hLo a (hO' a ha)).1 (hSc a h).1
      · exact (hLx a h).2.2 (hO' a ha)
  · refine memFrame_mono (memFrame_trans hr.mf hmf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hF a h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨(hLx a h).2.2, (hLx a h).1, (hLx a h).2.1⟩
  · refine hz.hC.frame env x.q c w w' (hr.ck x hx c h) fun a ha => ⟨(hpv a).1, (hpv a).2,
      hkeep a fun hf => ?_⟩
    rcases hF a hf with h | h
    · exact (hLo a (hCx x hx a ha)).1 (hSc a h).1
    · exact (hLx a h).2.2 (hCx x hx a ha)

/-- GENERIC: `LR` across an allocator call from a state whose stack below `sp` is scratch. -/
theorem lr_call (hz : VEnv k H E C env p s Y kind vs j) {w v : State}
    (hr : LR H E C env p si s0 y Lx O' Q' bb nn tt c w) (hO' : ∀ a, InLive O' a → InLive p.L a)
    (hsp : ∀ a, stackBelow p.stackLo w.sp a → DrvScratch p a)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → InLive Lx a)
    (hp : HeapCallPost env (p.L ++ Lx) p.stackLo X X w v)
    {Lx' : Live} {bb' nn' tt' : Nat} (hi : H env (p.L ++ Lx') p.R bb' nn' tt' v)
    (hlx : ∀ e ∈ Lx', ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a)
    (hek : EnvKept w v) :
    LR H E C env p si s0 y Lx' O' Q' bb' nn' tt' c v := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  -- what the call leaves alone
  have nL : ∀ a, InLive p.L a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w X a := fun a ha h => by
    rcases h with h | h | h | h | h
    · exact h.1 (Q850.Seal.inLive_l ha)
    · exact (hLo a ha).2 (heapStatic_image h)
    · exact (hLo a ha).1 (hSc a (hsp a h)).1
    · exact (hLo a ha).2 (errno_image h)
    · exact (hLx a (hX a h)).2.2 ha
  have nE : ∀ a, ErrStatic a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w X a := fun a ha h => by
    have hi := errStatic_image ha
    rcases h with h | h | h | h | h
    · exact h.2.2 hi
    · exact (Q850.Seal.errS_facts ha).1 h
    · exact (hSc a (hsp a h)).2 hi
    · exact (Q850.Seal.errS_facts ha).2 h
    · exact (hLx a (hX a h)).2.1 hi
  have hkp : ∀ a, ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w X a →
      v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a ∧ v.mem.read8 a = w.mem.read8 a :=
    fun a ha => hp.2.1 a ha
  have hfs : v.os.fs = w.os.fs := hp.2.2.2.2.1
  refine ⟨hi, ?_, hlx, ?_, ?_, envKept_trans hr.ek hek, fun x hx c h => ?_,
    by rw [hfs]; exact hr.stdin, by rw [hfs]; exact hr.entries, fun fd h => by rw [hfs]; exact hr.fds fd h,
    by rw [hfs]; exact hr.fd0, hr.cle, ⟨hp.2.2.2.1.trans hr.osk.1, hp.2.2.2.2.2.2.1.trans hr.osk.2.1,
      hp.2.2.2.2.2.2.2.1.trans hr.osk.2.2.1, hp.2.2.2.2.2.2.2.2.1.trans hr.osk.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · refine hz.hE.frame env O' Q' w v hr.einv ⟨fun a ha => ?_, hek.1⟩
    rcases ha with ha | ha
    · exact hkp a (nE a ha)
    · exact hkp a (nL a (hO' a ha))
  · refine memFrame_mono (memFrame_trans hr.mf hp.2.1) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases h with h | h | h | h | h
      · exact Or.inl ⟨fun h' => h.1 (Q850.Seal.inLive_l h'), h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (hsp a h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl ⟨(hLx a (hX a h)).2.2, (hLx a (hX a h)).1, (hLx a (hX a h)).2.1⟩
  · intro a ha
    have h1 := hr.pk a ha
    rcases ha with ha | ha | ha
    · have h2 := hp.2.2.1 a (Or.inl ha)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hek.2.1 a ha
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.2.2.1 a (Or.inr ⟨Q850.Seal.inLive_l ha, fun hx => (hLx a (hX a hx)).2.2 ha⟩)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · exact hz.hC.frame env x.q c w v (hr.ck x hx c h) fun a ha =>
      hkp a (nL a (hCx x hx a ha))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLS
/-!
# q850 Task B: the specification side of `list` (capacities, credits, `listRest`/`lstoreRest`)

* `caps_succ`, `caps_one`, `lcap_succ`, `lcap_ge`, `caps_prefix`: `capsUpTo`'s doubling.
* `gr_phys`, `gr_bytes`, `gr_count`, `gr_size`: the credits of `growReqs 8 k` through `capsUpTo k`.
* `lcred_grow`: at a growth (`cnt = 0` or `lcap cnt = cnt`, `cnt < M`), the credits of
  `LCred p M` cover the live array and the new one; `lcred_mono`.
* `list_start`, `lr_step_c`, `lr_step_e`: `list`/`lstore` along the machine's loop.
-/

open ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q796

namespace Q850.Vec

theorem go_ne (k c f : Nat) : capsUpTo.go k c f ≠ [] := by
  cases f <;> simp only [capsUpTo.go] <;> (try split) <;> simp

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (h : l ≠ []) : (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => simp [List.getLast?_cons_cons]

theorem go_succ (k : Nat) (hk : 0 < k) : ∀ f c, 0 < c → k ≤ c * 2 ^ f →
    capsUpTo.go (k + 1) c (f + 1) =
      if (capsUpTo.go k c f).getLast? = some k then capsUpTo.go k c f ++ [2 * k]
      else capsUpTo.go k c f := by
  intro f
  induction f with
  | zero =>
    intro c hc hkc
    simp only [Nat.pow_zero, Nat.mul_one] at hkc
    simp only [capsUpTo.go]
    by_cases e : c = k
    · subst e; simp
    · have : k + 1 ≤ c := by omega
      simp [this, e, Ne.symm e]
  | succ f ih =>
    intro c hc hkc
    simp only [capsUpTo.go] at ih ⊢
    by_cases h1 : k ≤ c
    · by_cases e : c = k
      · subst e
        have h2 : ¬ c + 1 ≤ c := by omega
        have h3 : c + 1 ≤ 2 * c := by omega
        simp [h2, h3]
      · have : k + 1 ≤ c := by omega
        simp [h1, this, e, Ne.symm e]
    · have h2 : ¬ k + 1 ≤ c := by omega
      simp only [h1, h2, if_false]
      have hk2 : k ≤ 2 * c * 2 ^ f := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ f) 2, ← Nat.mul_assoc, Nat.mul_comm c 2] at hkc; exact hkc
      have := ih (2 * c) (by omega) hk2
      rw [this, getLast?_cons_ne c (go_ne k (2 * c) f)]
      split <;> simp

theorem caps_zero : capsUpTo 0 = [] := by simp [capsUpTo]

theorem caps_one : capsUpTo 1 = [4] := by decide

theorem caps_ne {k : Nat} (hk : 0 < k) : capsUpTo k ≠ [] := by
  unfold capsUpTo; rw [if_neg (by omega)]; exact go_ne _ _ _

theorem caps_last {k : Nat} (hk : 0 < k) : (capsUpTo k).getLast? = some (lcap k) := by
  unfold lcap
  cases h : (capsUpTo k).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) (caps_ne hk)
  | some x => rfl

theorem caps_succ {k : Nat} (hk : 0 < k) :
    capsUpTo (k + 1) = if lcap k = k then capsUpTo k ++ [2 * k] else capsUpTo k := by
  have e1 : capsUpTo (k + 1) = capsUpTo.go (k + 1) 4 (k + 1 + 1) := by
    unfold capsUpTo; rw [if_neg (by omega)]
  have e2 : capsUpTo k = capsUpTo.go k 4 (k + 1) := by
    unfold capsUpTo; rw [if_neg (by omega)]
  have hp : k ≤ 4 * 2 ^ (k + 1) := by
    have := Nat.lt_two_pow_self (n := k); rw [Nat.pow_succ]; omega
  rw [e1, go_succ k hk (k + 1) 4 (by omega) hp, ← e2, caps_last hk]
  simp

theorem lcap_zero : lcap 0 = 0 := by simp [lcap, caps_zero]

theorem lcap_one : lcap 1 = 4 := by simp [lcap, caps_one]

theorem lcap_succ {k : Nat} (hk : 0 < k) : lcap (k + 1) = if lcap k = k then 2 * k else lcap k := by
  show ((capsUpTo (k + 1)).getLast?).getD 0 = _
  rw [caps_succ hk]
  by_cases e : lcap k = k
  · rw [if_pos e, if_pos e]; simp
  · rw [if_neg e, if_neg e]; rfl

theorem lcap_ge : ∀ k, 0 < k → k ≤ lcap k ∧ (lcap k = 4 ∨ lcap k = k ∨ 2 * k ≤ lcap k * 2) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [lcap_one]; omega
    · rw [lcap_succ hk]
      have := ih hk
      split <;> omega

theorem lcap_le {k : Nat} (hk : 0 < k) : k ≤ lcap k := (lcap_ge k hk).1

/-! ## Credits -/

/-! ## `list` along the loop -/


end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLD
/-!
# q850 Task B: `list`'s frame, its protected bytes and its epilogue

`list` runs with `sp = spL p = vq p - 0x70` and saves `x29, x30, x28, …, x19` at `spL + 0x10 …`.
* `LSv`: the saved words (the caller's `x29`, the return address, `x28`…`x19`).
* `LP`: the bytes `list` must leave alone: `do_vec`'s frame outside the three cells, the body's
  blocks `Lx`, `main`'s loop-index slot; `lp_facts`.
* `lr_rw`: scratch bytes are read-write under `LR`.
* `lepi`: the epilogue `0x1003a4c`-`0x1003a68` back to the caller (`VAt` at `o + 4`, `LKeep`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vq_facts (hz : VEnv k H E C env p s Y kind vs j) :
    p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat + mainFrameSize ≤ 2 ^ 48 ∧
    (vq p).toNat = p.sp.toNat - 0xf0 ∧ (spL p).toNat = p.sp.toNat - 0x160 := by
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨-, hlo, -, -⟩ := stack_facts hd
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hq := vq_toNat (p := p) (by simp only [drvStackNeed] at hlo; omega)
  refine ⟨hlo, h48, hq, ?_⟩
  unfold spL; rw [BitVec.toNat_sub, hq]; simp only [drvStackNeed] at hlo; simp; omega

/-- What the protected bytes are. -/
theorem lp_facts (hz : VEnv k H E C env p s Y kind vs j) {Lx : Live} {ca cn : Nat} {a : BitVec 64}
    (h : LP p Lx ca cn a) :
    (env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ (spL p).toNat + 0x70 ≤ a.toNat ∧
      a.toNat < p.sp.toNat + 0x100) ∨ InLive Lx a := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨hLo, hSc, -, -⟩ := lfv hz
  rcases h with ⟨c, hc, -, rfl⟩ | h | h
  · have hsc : DrvScratch p (vq p + BitVec.ofNat 64 c) := by
      have := scr_vq (p := p) hlo c 0 (by omega); simpa using this
    have hn : (vq p + BitVec.ofNat 64 c).toNat = (vq p).toNat + c := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, drvStackNeed] at *; omega
    refine Or.inl ⟨(hSc _ hsc).1, (hSc _ hsc).2, fun hl => (hLo _ hl).1 (hSc _ hsc).1, ?_, ?_⟩ <;>
      rw [hn] <;> simp only [mainFrameSize, drvStackNeed] at * <;> omega
  · exact Or.inr h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hd
    have hml := slot_mainLocals h48 h
    have ho : env.others a := (hreg a (Or.inl (locals_frame h48 hml))).1
    refine Or.inl ⟨ho, env.others_offImage a ho, fun hl => (hLo _ hl).1 ho, ?_, ?_⟩ <;>
      unfold slot InRange at h <;> rw [BitVec.toNat_add] at h <;>
      simp only [BitVec.toNat_ofNat, mainFrameSize, drvStackNeed] at * <;> omega

/-- Scratch bytes are read-write under `LR`. -/
theorem lr_rw (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {a : BitVec 64} (ha : DrvScratch p a) :
    IsRw w.mem a ∧ ¬ InImage a := by
  have ho := ((lfv hz).2.1 a ha).1
  have h1 := hr.pk a (Or.inl ho)
  have h2 := hz.hF.w.pv b a
  have h3 := (stack_facts (tokEntry_drvMem hz.he b)).1 a ha
  exact ⟨isRw_of_pv (h1.1.trans h2.1) (h1.2.trans h2.2) h3.1, h3.2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLF
/-!
# q850 Task B: helpers for `list`'s prologue

* `sq_ctx`: the slot's context object lies in the live blocks.
* `tok_memL`: the token's bytes under `LR` (the token is in `argv`, off the body's frame).
* `exec_ccmp`, `cset_colon_nul`: `ccmp w8, #0, #4, ne` and the `cset` after it.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem sq_ctx (hz : VEnv k H E C env p s Y kind vs j) (si : Nat) (a : BitVec 64)
    (h : CtxObj (Q850.Seal.sq p si) a) : InLive p.L a := by
  unfold Q850.Seal.sq at h
  split at h
  · rename_i y hy
    have hm : y ∈ p.ctxs := by
      unfold DrvArgs.ctxs
      exact List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? hy, rfl⟩
    exact (lfv hz).2.2.1 y hm a h
  · exact absurd h.1 (by decide)

/-- The token's bytes under `LR`. -/
theorem tok_memL (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w)
    (i : Nat) (hi : i ≤ (tokStr p).length) :
    w.mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
    w.mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true := by
  have hd := tokEntry_drvMem hz.he b
  have hia := tokEntry_drvAt hz.he b
  obtain ⟨ht, -, hm⟩ := tok_cstrAt hd hia.2.2.2.2.2.2.2.2.2.2.1 hia.2.2.2.2.2.2.2.2.2.2.2
  have hR : ROk p (slotS p) := by
    intro a ha
    rcases ha with ha | ha
    · exact rOk_slot (tokEntry_drvMem hz.he false) a ha
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -⟩ :=
        tokEntry_drvMem hz.he false
      exact ⟨fun hm => hdisj a (Or.inr ha) hm, env.others_offImage a (hreg a (Or.inr ha)).1⟩
  have hcY := tok_at hz.he hR hz.hF.w b
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hargv, hdisj, -⟩ := hd
  obtain ⟨hLo, -, -, hOL⟩ := lfv hz
  have hc : CStrAt w.mem (tokAddr p) (tokStr p) := by
    refine cstrAt_frame hr.mf hcY (fun j hj hb => ?_)
    have ha : ArgvMem p (tokAddr p + BitVec.ofNat 64 j) := by
      apply hm; unfold InRange
      rw [toNat_add_ofNat _ _ (by have := ht.1; omega)]; omega
    have ho := hargv _ ha
    have hni := env.others_offImage _ ho
    rcases hb with h | h | h | h | h | h | h
    · exact h.2.1 ho
    · exact hni (heapStatic_image h)
    · exact hdisj _ (Or.inr h) ha
    · exact hni (errno_image h)
    · exact hni (errStatic_image h)
    · exact (hLo _ (hOL _ h)).1 ho
    · exact (hLo _ (sq_ctx hz si _ h)).1 ho
  refine ⟨?_, canRead_of 1 _ (fun j hj => by
    have : j = 0 := by omega
    subst this
    simpa using hc.2.2.2 i hi)⟩
  have := cstr_byte hc i hi
  unfold tb
  rw [List.getD_eq_getElem?_getD, this]
  rfl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLH
/-!
# q850 Task B: `list`'s zero return and small steps

* `lrT`: `LR` across a step that keeps memory.
* `lldbO`: `ldrb wd, [xn, #off]` on flat states (same byte in both runs).
* `lzero`: `0x1003a48` (`mov w0, wzr`) and the epilogue, back to the caller with `x0 = 0`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem lrT (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {U : State} {R R' : RegFile} {sp sp' pc pc' : BitVec 64}
    {ps ps' : PState} {m : Memory}
    (hr : LR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c (lst U R sp pc ps m)) :
    LR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c (lst U R' sp' pc' ps' m) :=
  lr_mem hz hr (lfv hz).2.2.2 (F := fun _ => False) (fun _ h => h.elim) (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun _ => ⟨rfl, rfl⟩) rfl rfl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLM
/-!
# q850 Task B: libc `free` under `XI`; `list`'s failure exit (`0x1003a40`-`0x1003a48`)

* `xfree`, `xfree_null` (GENERIC): libc `free(ptr)` of a live block / `free(NULL)` under `XI S`
  (as `Q804.New.gr_xrealloc`).
* `lblk_disj`, `lkeepC`, `lp_keepC`, `lsv_keepC`: what an allocator call from `list`'s frame keeps.
* `lfail`: `mov x0, x10; bl free; mov w0, wzr` and the epilogue, to the caller's failure
  continuation, the array's credits given back.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

section
variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- **GENERIC** libc `free(ptr)` of the live block at index `idx` under `XI`. -/
theorem xfree (hH : HeapOk_v2 (kernelProgram k) H) (htl : TokLike St) {S : Secrets}
    {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt idx : Nat) (lo : BitVec 64)
    (e : BitVec 64 × Nat)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = freeAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites freeAddr)
    (hne : r ≠ freeAddr)
    (hblk : blockAt L idx = some e) (h0 : ∀ b, (T b).regs.read 0#5 = e.1)
    (hfree : ∀ a, InRange e.1 e.2 a → ¬ S.mem a)
    (hinv : ∀ b, H env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo heapStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (InRange e.1 e.2) (InRange e.1 e.2) (T b) (U b) ∧
        H env (L.eraseIdx idx) R (bb + freePhysRefund e.2) (nn + mapCountCost e.2)
          (tt + mapByteCost e.2) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := lfArgs S L R bb nn tt idx lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hH.free env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · exact ⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), hstk b, hstko b⟩,
      ⟨e, hblk, h0 b, fun a ha hs => hfree a ha hs⟩⟩
  intro U hcs hil hlowU hpost
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => by
    obtain ⟨e', -, hp, -⟩ := (hpost b).2.2
    exact hp.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  refine h U hX' (fun b => ?_) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)
  obtain ⟨e', he', hp, hi⟩ := (hpost b).2.2
  have : e' = e := by
    have := hblk.symm.trans he'
    exact (Option.some.inj this).symm
  subst this
  exact ⟨hp, hi⟩

/-- **GENERIC** libc `free(NULL)` under `XI`. -/
theorem xfree_null (hH : HeapOk_v2 (kernelProgram k) H) (htl : TokLike St) {S : Secrets}
    {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt : Nat) (lo : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = freeAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites freeAddr)
    (hne : r ≠ freeAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = 0#64)
    (hinv : ∀ b, H env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo heapStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (fun _ => False) (fun _ => False) (T b) (U b) ∧
        H env L R bb nn tt (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := lfArgs S L R bb nn tt 0 lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hH.free_null env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · exact ⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), hstk b, hstko b⟩, h0 b⟩
  intro U hcs hil hlowU hpost
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => (hpost b).2.2.1.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  exact h U hX' (fun b => (hpost b).2.2) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)

end

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The blocks `Lx` and `L2` are disjoint. -/
theorem lblk_disj (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ L2) O' Q' bb nn tt c w) {a : BitVec 64}
    (ha : InLive Lx a) : ∀ e ∈ L2, ¬ InRange e.1 e.2 a := by
  have hl := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  rw [List.pairwise_append, List.pairwise_append] at hl
  obtain ⟨f, hf, hfa⟩ := ha
  intro e he hea
  exact hl.2.1.2.2 f hf e he a hfa hea

theorem lblk_cost (a : BitVec 64) (K : Nat) (hK : K ≠ 0) :
    lblk a K = [(a, 8 * lcap K)] ∧ Q850.Seal.costP (lblk a K) = freePhysRefund (8 * lcap K) ∧
    Q850.Seal.costC (lblk a K) = mapCountCost (8 * lcap K) ∧
    Q850.Seal.costB (lblk a K) = mapByteCost (8 * lcap K) := by
  simp [lblk, hK, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB, freePhysRefund]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLO
/-!
# q850 Task B: helpers for `list`'s array growth; the state `LS` at `0x1003a10`

* `exec_lsl3`, `rd64_eq`, `larr_move` (an array moved byte for byte), `lcap_bnd` (`lcap n < 2^48` from a
  live block), `lsv_congr'` (`LSv` needs only `[spL + 0x10, spL + 0x70)`).
* `LS`: the state at `0x1003a10` (`str x28, [x10, x22, lsl #3]`): the array `a` with room for
  `xs.length + 1` entries, `x28 = v` (the number), `x20 = tok + c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

theorem rd64_eq {m m' : Memory} {x x' : BitVec 64}
    (h : ∀ k, k < 8 → m'.read8 (x' + BitVec.ofNat 64 k) = m.read8 (x + BitVec.ofNat 64 k)) :
    m'.read64 x' = m.read64 x := by
  unfold Mem.read64
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
    h 6 (by omega), h 7 (by omega)]

theorem larr_move {m m' : Memory} {a u : BitVec 64} {xs : List Nat}
    (h : ∀ j, j < 8 * xs.length → m'.read8 (u + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j))
    (hA : LArr m a xs) : LArr m' u xs := by
  intro i hi
  rw [← hA i hi]
  refine rd64_eq fun k hk => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLP
/-!
# q850 Task B: `list`'s array store (`0x1003a10`, `str x28, [x10, x22, lsl #3]`)

* `b_eq2c` (the `cmp w9, #','` flags), `lldbU` (`ldurb wd, [xn, #off]`), `tn3`.
* `lblk_byte`: a byte of the array block (address arithmetic, and it is read-write, not `others`,
  not in `Lx`); `lblk_off`: bytes of `others` or of `Lx` are off the block's entries.
* `lwB`: `LR` across a 64-bit store into the array block; `larr_snoc`.
* `lsto`: the store from `LS`, keeping `LR`, the protected bytes, `LSv`, giving `LArr (xs ++ [v])`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem shl3 (n : Nat) (h : n < 2 ^ 60) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLT
/-!
# q850 Task B: libc `free` of a body block from `do_vec`'s frame (`vr_free`, proved)

* `scr_belowV`, `vkeep`: what an allocator call from `do_vec`'s frame (`sp = vq p`) keeps.
* `vr_free_pf`: `bl free` with `x0 = a`, the first body block `lblk a m` (`free(NULL)` when `m = 0`),
  back at `o + 4` under `VAt` with the block's credits given back.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem scr_belowV (hz : VEnv k H E C env p s Y kind vs j) {a : BitVec 64}
    (h : stackBelow p.stackLo (vq p) a) : DrvScratch p a := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  simp only [drvStackNeed] at hlo
  unfold DrvScratch stackBelow at *; omega

/-- What an allocator call from `do_vec`'s frame keeps (`L1` the blocks it may touch). -/
theorem vkeep (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L1 L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w w' : State}
    (hr : LR H E C env p si (s b) (Y b) (L1 ++ L2) O' Q' bb nn tt c w) (hsp : w.sp = vq p)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → InLive L1 a)
    (hp : HeapCallPost env (p.L ++ (L1 ++ L2)) p.stackLo X X w w') {a : BitVec 64}
    (ha : (env.others a ∧ ¬ InImage a ∧ (vq p).toNat ≤ a.toNat) ∨ InLive L2 a) :
    w'.mem.read8 a = w.mem.read8 a := by
  refine (hp.2.1 a fun h => ?_).2.2
  rcases ha with ⟨ho, hi, hge⟩ | ⟨f, hf, hfa⟩
  · rcases h with h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · have := h.2; rw [hsp] at this; omega
    · exact hi (errno_image h)
    · obtain ⟨e, he, hea⟩ := hX a h
      exact (hr.lx e (List.mem_append_left _ he) a hea).2.1 ho
  · have hlx := hr.lx f (List.mem_append_right _ hf) a hfa
    rcases h with h | h | h | h | h
    · exact h.1 (Q850.Seal.inLive_r (Q850.Seal.inLive_r ⟨f, hf, hfa⟩))
    · exact hlx.2.2 (heapStatic_image h)
    · rw [hsp] at h
      exact hlx.2.1 ((lfv hz).2.1 a (scr_belowV hz h)).1
    · exact hlx.2.2 (errno_image h)
    · exact lblk_disj hz hr (hX a h) f hf hfa

/-- **libc `free` of the first body block** (`free(NULL)` for an empty list), from offset `o`. -/
theorem vr_free_pf (hz : VEnv k H E C env p s Y kind vs j) {o : Nat} {off : BitVec 64}
    (hdec : decode (word o) = some (.bl off)) (ho : o + 8 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hoff : BitVec.ofNat 64 (0x1001000 + o) + off = freeAddr)
    (hrs : BitVec.ofNat 64 (0x1001000 + o + 4) ∈ returnSites freeAddr)
    {a : BitVec 64} {m : Nat} {L2 : Live} {bb nn tt : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o))
      (lblk a m ++ L2) p.O p.Q bb nn tt 0 W)
    (hx0 : ∀ b, (W b).regs.read 0#5 = a) (ha : m = 0 → a = 0#64)
    (h : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) L2
        p.O p.Q (bb + Q850.Seal.costP (lblk a m)) (nn + Q850.Seal.costC (lblk a m))
        (tt + Q850.Seal.costB (lblk a m)) 0 W' →
      LKeep p L2 (fun _ => False) W W' →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have pW := xpub hW.xi
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hal := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have e0 : W = fun b => lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate
      (W b).mem := funext fun b => by rw [← hW.pc b, ← (hW.r b).sp]; rfl
  have hr0 : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (lblk a m ++ L2) p.O p.Q bb nn tt 0
      (lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate (W b).mem) := fun b => by
    rw [show lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate (W b).mem = W b from
      congrFun e0.symm b]
    exact lr_of_vr (hW.r b)
  rw [e0]
  -- bl free
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (o + 4))
  let R1 : Bool → RegFile := fun b => (W b).regs.write 30#5 r
  have pR1 : Pub R1 := pub_w' pW 30#5 _
  refine lstepP htl o (.bl off) (fun b => (W b).regs) R1 (vq p) (vq p) freeAddr (fun b => (W b).pstate)
    (fun b => (W b).pstate) (fun b => (W b).mem) hdec (by omega) h4 (by simp) rfl (fun _ _ => rfl) hnl
    (by rw [← e0]; exact hW.xi)
    (fun b => by rw [exec_bl]; simp only [lst]; rw [hoff, pc_add4 _ o rfl]) pR1 fun hX1 => ?_
  let T : Bool → State := fun b => lst (W b) (R1 b) (vq p) freeAddr (W b).pstate (W b).mem
  have hT : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (lblk a m ++ L2) p.O p.Q bb nn tt 0 (T b) :=
    fun b => lrT hz (hr0 b)
  have hr0' : ∀ b, (R1 b).read 0#5 = a := fun b => by
    show ((W b).regs.write 30#5 r).read 0#5 = a; rw [rwn _ _ (by decide)]; exact hx0 b
  have hrs' : r ∈ returnSites freeAddr := by
    show BitVec.ofNat 64 (0x1001000 + (o + 4)) ∈ _; rw [← Nat.add_assoc]; exact hrs
  have hrne : r ≠ freeAddr := fun e => by
    have : freeAddr ∉ returnSites freeAddr := by decide
    exact this (e ▸ hrs')
  have hsecL : ∀ L : Live, ∀ x, (drvSec p false).mem x → InLive (p.L ++ L) x ∨ env.others x :=
    fun L x hx => by
      rcases hx with ⟨y, hy, hq'⟩ | h'
      · exact Or.inl (Q850.Seal.inLive_l (hCx y hy x hq'))
      · exact Or.inr (hSc x h').1
  have hstk : ∀ b, StackOk p.stackLo heapStackNeed (T b) := fun b => by
    refine ⟨?_, ?_, fun x hx => lr_rw hz (hT b) (scr_belowV hz hx)⟩
    · show _ ≤ (vq p).toNat
      simp only [heapStackNeed, drvStackNeed] at *; omega
    · show (vq p).toNat ≤ _
      simp only [mainFrameSize] at *; omega
  -- the frame's bytes: `others`, not in the image, at or above `vq p`
  have hfr : ∀ c, c < 0xf0 → env.others (vq p + BitVec.ofNat 64 c) ∧ ¬ InImage (vq p + BitVec.ofNat 64 c) ∧
      (vq p).toNat ≤ (vq p + BitVec.ofNat 64 c).toNat := fun c hc => by
    have h1 := hSc _ (scr_vq hlo 0 c (by omega))
    rw [show vq p + BitVec.ofNat 64 0 = vq p from by simp] at h1
    refine ⟨h1.1, h1.2, ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
    simp only [mainFrameSize] at h48
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have fin : ∀ U : Bool → State, XI (drvSec p false) U →
      (∀ b, HeapCallPost env (p.L ++ (lblk a m ++ L2)) p.stackLo (InRange a (8 * lcap m))
        (InRange a (8 * lcap m)) (T b) (U b) ∧
        H env (p.L ++ L2) p.R (bb + Q850.Seal.costP (lblk a m)) (nn + Q850.Seal.costC (lblk a m))
          (tt + Q850.Seal.costB (lblk a m)) (U b)) →
      (∀ b, EnvKept (T b) (U b)) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
    intro U hXU hp hek
    have hab := fun b => (hp b).1.1
    have hXb : ∀ x, InRange a (8 * lcap m) x → InLive (lblk a m) x := fun x hx => by
      by_cases hm : m = 0
      · subst hm; simp [lcap_zero, InRange] at hx; omega
      · exact ⟨(a, 8 * lcap m), by simp [lblk, hm], hx⟩
    have hk : ∀ b x, (env.others x ∧ ¬ InImage x ∧ (vq p).toNat ≤ x.toNat) ∨ InLive L2 x →
        (U b).mem.read8 x = (W b).mem.read8 x := fun b x hx => vkeep hz (hT b) rfl hXb (hp b).1 hx
    have hsp : ∀ b, (U b).sp = vq p := fun b => (hab b).2.2.1
    have hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i :=
      fun b i h1 h2 => by
        rw [(hab b).2.2.2.1 i h1 h2]
        show ((W b).regs.write 30#5 r).read i = _
        exact rwn _ _ (fun e => by subst e; simp at h2)
    have hfr8 : ∀ b c, c < 0xf0 → (U b).mem.read8 (vq p + BitVec.ofNat 64 c) =
        (W b).mem.read8 (vq p + BitVec.ofNat 64 c) := fun b c hc => hk b _ (Or.inl (hfr c hc))
    have hfr64 : ∀ b (c : Nat), c + 8 ≤ 0xf0 →
        (U b).mem.read64 (vq p + BitVec.ofNat 64 c) = (W b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
      fun b c h1 => read64_congr (P := fun x => ∃ i, i < 8 ∧ x = vq p + BitVec.ofNat 64 (c + i))
        (fun x ⟨i, hi, ea⟩ => ea ▸ hfr8 b (c + i) (by omega)) _
        (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
    refine h U ⟨hXU, fun b => ?_, fun b => ?_, vsaved_frame hW.sv fun b c h1 h2 => hfr64 b c h2,
      fun b => ?_, fun b => ?_, fun b => (hcs b 29#5 (by decide) (by decide)).trans (hW.x29 b)⟩
      ⟨hcs, fun b c h1 _ => hfr8 b c h1, fun b x hx => hk b x (Or.inr hx)⟩
    · rw [(hab b).2.1]; show ((W b).regs.write 30#5 r).read 30#5 = _; rw [rws, Nat.add_assoc]
    · refine vr_of_lr (lr_call hz (hT b) hO' (fun x hx => scr_belowV hz hx)
        (fun x hx => Q850.Seal.inLive_l (hXb x hx)) (hp b).1 (hp b).2
        (fun e he => (hT b).lx e (List.mem_append_right _ he)) (hek b)) (hsp b)
    · rw [← hW.slotv b]
      simp only [mainFrameSize] at h48
      have hs1 : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := by rw [BitVec.toNat_add]; simp; omega
      refine read64_congr (P := slot p) (fun x hx => hk b x (Or.inl ?_)) _ (fun i hi => by
        have hs2 : (p.sp + 0x70#64 + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x70 + i := by
          rw [BitVec.toNat_add, hs1]; simp; omega
        unfold slot InRange; rw [hs1, hs2]; omega)
      rcases lp_facts hz (Lx := []) (ca := 0) (cn := 0) (Or.inr (Or.inr hx)) with h1 | ⟨e, he, -⟩
      · exact ⟨h1.1, h1.2.1, by omega⟩
      · simp at he
    · rw [← hW.kindm b]
      exact read32_congr (P := fun x => ∃ i, i < 4 ∧ x = vq p + BitVec.ofNat 64 (68 + i))
        (fun x ⟨i, hi, ea⟩ => ea ▸ hfr8 b (68 + i) (by omega)) _
        (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
  by_cases hm : m = 0
  · have ha0 : a = 0#64 := ha hm
    subst hm
    have hL : lblk a 0 = [] := by simp [lblk]
    have hc0 : Q850.Seal.costP (lblk a 0) = 0 ∧ Q850.Seal.costC (lblk a 0) = 0 ∧
        Q850.Seal.costB (lblk a 0) = 0 := by simp [hL, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB]
    refine xfree_null hz.hH htl env (p.L ++ (lblk a 0 ++ L2)) p.R bb nn tt p.stackLo hX1
      (afterClosed_drvSec p) (fun _ => rfl) (fun _ => vq_al hal hsp0) r (fun b => rws _ _ _) hrs' hrne
      (fun b => (hr0' b).trans ha0) (fun b => (hT b).inv) (hsecL _) hstk
      (fun b x hx => (hSc x (scr_belowV hz hx)).1) (fun x hx => Or.inr (scr_belowV hz hx)) ?_
    intro U hXU hp hek
    refine fin U hXU (fun b => ⟨gr_post_mono (hp b).1 fun x hx => hx.elim, ?_⟩) (fun b => (hek b).1)
    have := (hp b).2
    rw [hL, List.nil_append] at this
    rw [hc0.1, hc0.2.1, hc0.2.2]
    simpa using this
  · obtain ⟨hL, hcP, hcC, hcB⟩ := lblk_cost a m hm
    refine xfree hz.hH htl env (p.L ++ (lblk a m ++ L2)) p.R bb nn tt p.L.length p.stackLo
      (a, 8 * lcap m) hX1 (afterClosed_drvSec p) (fun _ => rfl) (fun _ => vq_al hal hsp0) r
      (fun b => rws _ _ _) hrs' hrne (by rw [hL]; simp [blockAt]) hr0'
      (fun x hx hs' => ?_) (fun b => (hT b).inv) (hsecL _) hstk
      (fun b x hx => (hSc x (scr_belowV hz hx)).1) (fun x hx => Or.inr (scr_belowV hz hx)) ?_
    · have hb := (hr0 false).lx (a, 8 * lcap m) (by rw [hL]; simp) x hx
      rcases hs' with ⟨y, hy, hq'⟩ | h'
      · exact hb.1 (hCx y hy x hq')
      · exact hb.2.1 (hSc x h').1
    intro U hXU hp hek
    refine fin U hXU (fun b => ⟨(hp b).1, ?_⟩) (fun b => (hek b).1)
    have h2 := (hp b).2
    rw [hL, ← List.append_assoc, show p.L ++ [(a, 8 * lcap m)] = p.L ++ [(a, 8 * lcap m)] from rfl,
      show p.L ++ [(a, 8 * lcap m)] ++ L2 = p.L ++ [(a, 8 * lcap m)] ++ L2 from rfl, eraseIdx_mid] at h2
    rw [hcP, hcC, hcB]
    exact h2

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecR0a
/-!
# q850 Task B: facts at any body state and `TokPostM` after the body (`vtpm`)

* `vsq`, `vsq_live`: the slot's public entry and its context object.
* `vfr` (as Seal's `bfr`): the frame since the token's entry, permissions, thread pointer, stdin.
* `vglob` (as Seal's `b_glob`): the driver's globals kept.
* `vnext`: the token's public result after the body (blocks `N` of the queue's first use, queue
  `Q2`, credits `bb nn tt`, index `i'`, `c` bytes of standard input read).
* `vtpm` (as Seal's `tpm_fin`): `TokPostM` at `vnext` from `LR` at `N`, `p.O ++ N`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The slot's public entry. -/
theorem vsq (hz : VEnv k H E C env p s Y kind vs j) :
    ∃ y, p.slots[vs.getD 0 0]? = some (some y) ∧ y ∈ p.ctxs ∧ Q850.Seal.sq p (vs.getD 0 0) = y.q := by
  have h := hz.hF.sok.2
  unfold entB at h
  split at h
  · rename_i y hy
    refine ⟨y, hy, ?_, by unfold Q850.Seal.sq; rw [hy]⟩
    unfold DrvArgs.ctxs
    exact List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? hy, rfl⟩
  · exact absurd h (by decide)

theorem vsq_live (hz : VEnv k H E C env p s Y kind vs j) (b : Bool) :
    ∀ a, CtxObj (Q850.Seal.sq p (vs.getD 0 0)) a → InLive p.L a ∧ ¬ InLive p.O a := by
  obtain ⟨y, -, hy, hq⟩ := vsq hz
  rw [hq]
  exact fun a ha => ctxObj_live hz.hH (tokEntry_drvMem hz.he b) hy ha

/-- The frame since the token's entry. -/
theorem vfr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) :
    MemFrame (fun a => slot p a ∨ Q850.Seal.BFp env p (Q850.Seal.sq p si) a) (s b) w ∧
    PermKept (fun a => env.others a ∨ InImage a ∨ InLive p.L a) (s b) w ∧
    w.tpidrEl0 = (s b).tpidrEl0 ∧ w.os.fs.stdin = (s b).os.fs.stdin := by
  have hw := hz.hF.w
  have hos : (Y b).os = (s b).os := hw.os b
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_, by rw [hr.stdin, hos]⟩
  · have h1 := hr.mf a (fun h => ha (Or.inr h))
    have h2 := hw.fr b a (fun h => by
      rcases h with h | h | h
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  · have h1 := hr.pk a ha
    have h2 := hw.pv b a
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · rw [hr.ek.1]; exact hw.tp b

/-- The driver's globals at a body state. -/
theorem vglob (hz : VEnv k H E C env p s Y kind vs j) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx O' Q' bb nn tt c w) :
    ∀ a, KeptImg a → w.mem.read8 a = (s b).mem.read8 a := by
  intro a ha
  have hd := tokEntry_drvMem hz.he b
  have hn := Q850.Seal.bfp_not hz.hH hd (vsq_live hz b)
  refine ((vfr hz hr).1 a ?_).2.2
  rintro (h | h)
  · have h48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hl := slot_mainLocals h48 h
    have := (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inl (locals_frame h48 hl))).1
    exact env.others_offImage a this ha.1
  · exact hn.2.1 a ha h

/-- `DrvBlocks` does not read the credits `b`, `n`, `t`. -/
theorem drvBlocks_bnt {q : DrvArgs} (bb nn tt : Nat) (h : DrvBlocks q) :
    DrvBlocks { q with b := bb, n := nn, t := tt } := h

/-- **`TokPostM` after the body**, for any `F` with the body state's memory, OS state and thread
pointer at `main`'s stack pointer. -/
theorem vtpm (hz : VEnv k H E C env p s Y kind vs j) {N : Live} {Q2 : List (BitVec 32)}
    {bb nn tt c i' : Nat} (hne : ∀ e ∈ N, 0 < e.2)
    (hcrd : p.b + drvUsedPhys p ≤ bb + drvUsedPhys (vnext p N Q2 bb nn tt c i') ∧
      p.n + drvUsedCount p ≤ nn + drvUsedCount (vnext p N Q2 bb nn tt c i') ∧
      p.t + drvUsedBytes p ≤ tt + drvUsedBytes (vnext p N Q2 bb nn tt c i'))
    {b : Bool} {w F : State}
    (hr : LR H E C env p (vs.getD 0 0) (s b) (Y b) N (p.O ++ N) Q2 bb nn tt c w)
    (hFm : F.mem = w.mem) (hFtp : F.tpidrEl0 = w.tpidrEl0) (hFos : F.os = w.os)
    (hFsp : F.sp = p.sp) (hFst : F.status = .Running) (hFdit : F.dit = true) :
    TokPostM H E env p (vnext p N Q2 bb nn tt c i') (s b) F := by
  have hd := tokEntry_drvMem hz.he b
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp0 : (s b).sp = p.sp := hd.2.1
  obtain ⟨y, -, hyc, hq⟩ := vsq hz
  have hn := Q850.Seal.bfp_not hz.hH hd (vsq_live hz b)
  obtain ⟨hmf, hpk, htp, hstd⟩ := vfr hz hr
  have hos : (Y b).os = (s b).os := hz.hF.w.os b
  have hOL := (lfv hz).2.2.2
  have hLo := (lfv hz).1
  -- the allocator and queue at `F`
  have hHF : ∀ G : State, G.mem = w.mem → G.os.brk = w.os.brk → G.os.brkStart = w.os.brkStart →
      G.os.physMemAvail = w.os.physMemAvail → G.tpidrEl0 = w.tpidrEl0 →
      H env (p.L ++ N) p.R bb nn tt G := fun G hm h1 h2 h3 h4 =>
    hz.hH.frame env _ _ _ _ _ w G hr.inv ⟨fun a => by rw [hm]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by rw [hm], h1, h2, h3, h4⟩
  have hEF : ∀ G : State, G.mem = w.mem → G.tpidrEl0 = w.tpidrEl0 → E env (p.O ++ N) Q2 G :=
    fun G hm h4 => hz.hE.frame env _ _ w G hr.einv ⟨fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩, h4⟩
  -- the blocks
  have hpw := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  -- (via `drvBlocks_bnt`: unifying `bb` with `errNext`'s `p.b - …` directly costs the kernel ~70 s)
  have hB' : DrvBlocks { p with L := p.L ++ N, b := bb, n := nn, t := tt, O := p.O ++ N, Q := Q2 } :=
    drvBlocks_bnt bb nn tt
      (Q850.Seal.drvBlocks_next (Q' := Q2) hd.2.2.2.2.1 hpw hne (fun e he a ha => (hr.lx e he a ha).1))
  -- memory since the entry
  have kF : ∀ a, ¬ (slot p a ∨ Q850.Seal.BFp env p (Q850.Seal.sq p (vs.getD 0 0)) a) →
      F.mem.read8 a = (s b).mem.read8 a :=
    fun a ha => by rw [hFm]; exact (hmf a ha).2.2
  let F' : State := { F with os := { F.os with fs := (s b).os.fs } }
  have hDM := drvMem_genCtx hz.hH hd hyc (p.L ++ N) (p.O ++ N) bb nn tt Q2
    (hHF F' hFm (by show F.os.brk = _; rw [hFos]) (by show F.os.brkStart = _; rw [hFos])
      (by show F.os.physMemAvail = _; rw [hFos]) hFtp)
    (hEF F' hFm hFtp) hB' hFst (hFsp.trans hsp0.symm)
    (fun a ha => by
      show F.mem.perm a = _ ∧ F.mem.vmMeta a = _
      rw [hFm]
      rcases ha with ha | ha | ha
      · exact hpk a (Or.inl ha)
      · exact hpk a (Or.inr (Or.inl ha))
      · exact hpk a (Or.inr (Or.inr ha.1)))
    (fun a ho hns => kF a (fun h => by
      rcases h with h | h
      · exact hns (Or.inl (slot_mainFrame h48 h))
      · exact hn.1 a ho (fun h' => hns (Or.inr h')) h))
    (fun a ha => by show F.mem.read8 a = _; rw [hFm]; exact vglob hz hr a ha)
    (fun a hL hO hc => kF a (fun h => by
      rcases h with h | h
      · exact (hLo a hL).1 (hreg a (Or.inl (slot_mainFrame h48 h))).1
      · exact hn.2.2.1 a hL hO (by rw [hq]; exact hc) h))
    rfl (hFtp.trans htp)
  obtain ⟨-, -, -, -, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    -, -, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hDM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dIn, dOut, -⟩ := hd
  refine ⟨⟨fun a ha => ?_, hFtp.trans htp, ?_, ?_, ?_, fun fd h0 _ => ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, hFdit.trans (tokEntry_drvAt hz.he b).2.1.symm, Or.inl rfl,
    hcrd.1, hcrd.2.1, hcrd.2.2,
    ⟨hFst, hFsp, hHF F hFm (by rw [hFos]) (by rw [hFos]) (by rw [hFos]) hFtp, hEF F hFm hFtp, dB, dPre,
      dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb, ?_, ?_, dReg, dAo, dDis, dExit, dAl,
      dLo, dHi⟩⟩
  · -- the frame
    rw [hFm]
    refine (hmf a fun h => ha ?_)
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (slot_mainLocals h48 h))))
    · rcases h with h | h | h | h | h | h | h
      · exact Or.inl ⟨h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inl (hLo a (hOL a h))
      · exact Or.inl (hLo a (vsq_live hz b a h).1)
  · rw [hFos, hr.osk.1, hos]
  · rw [hFos, hr.entries, hos]
  · rw [hFos, hstd]
  · rw [hFos, hr.fds fd h0, hos]
  · rw [hFos, hr.osk.2.1, hos]
  · rw [hFos, hr.osk.2.2.1, hos]
  · rw [hFos, hr.osk.2.2.2.1, hos]
  · rw [hFos, hr.osk.2.2.2.2, hos]
  · -- standard input's descriptor
    obtain ⟨e, he1, he2⟩ := hr.fd0
    obtain ⟨e0, h1, h2, h3, h4⟩ := dIn
    rw [hos, h1] at he1
    cases he1
    exact ⟨{ e with offset := p.pos + c }, by rw [hFos]; exact he2, h2, h3, rfl⟩
  · rw [hFos, hr.fds 1#64 (by decide), hos]; exact dOut

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecR0
/-!
# q850 Task B: `do_vec`'s epilogue under `VAt` (`vepi`) and `return 0` after the lists (`vr_ret0_pf`)

```
1002e7c ldp  x20, x19, [sp, #0xe0]
...
1002e90 ldp  x29, x30, [sp, #0x90]
1002e94 add  sp, sp, #0xf0
1002e98 ret
```
* `vepi`: from `VAt` at `0x1002e7c` to the flat pair at `vRetAddr` with `epiRegs`, `sp = p.sp`,
  memory unchanged, under `XI`.
* `vret_of`: `VRet` at that pair for `p' = vnext p N Q2 bb nn tt c i'`, given the outcome.
* `vr_ret0_pf`: `vr_ret0` (VecLBlue's statement).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The epilogue under `VAt`.** -/
theorem vepi (hz : VEnv k H E C env p s Y kind vs j) {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State} {Q : (Bool → State) → Prop}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) 0x1002e7c#64 Lx O' Q' bb nn tt c W)
    (h : XI (drvSec p false) (vEpiS s W p) → TReach k (fun b => TokStop (s b)) (vEpiS s W p) Q) :
    TReach k (fun b => TokStop (s b)) W Q := by
  have htl := Q786.tokLike_tokStop s
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  have hal0 := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hal := vq_al hal0 hsp0
  have hs : ∀ i : BitVec 5, 18 < i.toNat → (s false).regs.read i = (s true).regs.read i :=
    fun i hi => hz.he.2.2.2.2.2.1 i (by simp [drvSec]; omega)
  have e0 : W = fun b => lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + 0x1e7c)) (W b).pstate
      (W b).mem := funext fun b => by
    rw [show BitVec.ofNat 64 (0x1001000 + 0x1e7c) = 0x1002e7c#64 from rfl, ← hW.pc b, ← (hW.r b).sp]; rfl
  have hX0 : XI (drvSec p false) (fun b => lst (W b) (W b).regs (vq p)
      (BitVec.ofNat 64 (0x1001000 + 0x1e7c)) (W b).pstate (W b).mem) := by rw [← e0]; exact hW.xi
  have hrw : ∀ b (off : Nat), off + 8 ≤ 0xf0 → RwN (W b).mem (vq p + BitVec.ofNat 64 off) 8 :=
    fun b off ho i hi => by
      have := (lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo off i (by omega))).1
      exact this
  have hrw8 : ∀ b (off : Nat), off + 16 ≤ 0xf0 → RwN (W b).mem (vq p + BitVec.ofNat 64 off + 8#64) 8 :=
    fun b off ho => by rw [q_add8]; exact hrw b (off + 8) (by omega)
  have r8 : ∀ b (off : Nat), (W b).mem.read64 (vq p + BitVec.ofNat 64 off + 8#64) =
      (W b).mem.read64 (vq p + BitVec.ofNat 64 (off + 8)) := fun b off => by rw [q_add8]
  rw [e0]
  refine lldp htl 0x1e7c 20#5 19#5 (BitVec.ofNat 64 0xe0) (fun b => (W b).regs) (vq p) (fun b => (W b).pstate)
    (fun b => (W b).mem) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX0 hal (fun b => hrw b 0xe0 (by omega))
    (fun b => hrw8 b 0xe0 (by omega)) (fun b => hW.sv.me0 b) (fun b => (r8 b 0xe0).trans (hW.sv.me8 b))
    fun hX1 => ?_
  refine lldp htl (0x1e7c + 4) 22#5 21#5 (BitVec.ofNat 64 0xd0) _ (vq p) (fun b => (W b).pstate)
    (fun b => (W b).mem) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX1 hal (fun b => hrw b 0xd0 (by omega))
    (fun b => hrw8 b 0xd0 (by omega)) (fun b => hW.sv.md0 b) (fun b => (r8 b 0xd0).trans (hW.sv.md8 b))
    fun hX2 => ?_
  refine lldp htl (0x1e7c + 4 + 4) 24#5 23#5 (BitVec.ofNat 64 0xc0) _ (vq p) (fun b => (W b).pstate)
    (fun b => (W b).mem) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX2 hal (fun b => hrw b 0xc0 (by omega))
    (fun b => hrw8 b 0xc0 (by omega)) (fun b => hW.sv.mc0 b) (fun b => (r8 b 0xc0).trans (hW.sv.mc8 b))
    fun hX3 => ?_
  refine lldp htl (0x1e7c + 4 + 4 + 4) 26#5 25#5 (BitVec.ofNat 64 0xb0) _ (vq p) (fun b => (W b).pstate)
    (fun b => (W b).mem) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX3 hal (fun b => hrw b 0xb0 (by omega))
    (fun b => hrw8 b 0xb0 (by omega)) (fun b => hW.sv.mb0 b) (fun b => (r8 b 0xb0).trans (hW.sv.mb8 b))
    fun hX4 => ?_
  refine lldp htl (0x1e7c + 4 + 4 + 4 + 4) 28#5 27#5 (BitVec.ofNat 64 0xa0) _ (vq p)
    (fun b => (W b).pstate) (fun b => (W b).mem) (fun b => (s b).regs.read 28#5) (fun _ => tokAddr p)
    (hs _ (by decide)) rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX4 hal (fun b => hrw b 0xa0 (by omega))
    (fun b => hrw8 b 0xa0 (by omega)) (fun b => hW.sv.ma0 b) (fun b => (r8 b 0xa0).trans (hW.sv.ma8 b))
    fun hX5 => ?_
  refine lldp htl (0x1e7c + 4 + 4 + 4 + 4 + 4) 29#5 30#5 (BitVec.ofNat 64 0x90) _ (vq p)
    (fun b => (W b).pstate) (fun b => (W b).mem) (fun b => (s b).regs.read 29#5) (fun _ => vRetAddr)
    (hs _ (by decide)) rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX5 hal (fun b => hrw b 0x90 (by omega))
    (fun b => hrw8 b 0x90 (by omega)) (fun b => hW.sv.m90 b) (fun b => (r8 b 0x90).trans (hW.sv.m98 b))
    fun hX6 => ?_
  -- add sp, sp, #0xf0
  let Rf : Bool → RegFile := fun b => epiRegs (s b) (tokAddr p) (W b).regs
  have pRf : Pub Rf := xpub hX6
  refine lstepP htl (0x1e7c + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W64 .ADD .sp .sp 0xf0#12 false) Rf Rf
    (vq p) p.sp (BitVec.ofNat 64 (0x1001000 + (0x1e7c + 4 + 4 + 4 + 4 + 4 + 4 + 4)))
    (fun b => (W b).pstate) (fun b => (W b).pstate) (fun b => (W b).mem) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX6
    (fun b => by
      rw [exec_addsp]; simp only [lst]
      have e : vq p + (0xf0#12 : BitVec 12).setWidth 64 = p.sp := by
        rw [show (0xf0#12 : BitVec 12).setWidth 64 = 0xf0#64 by rfl]
        unfold vq
        rw [BitVec.sub_add_cancel]
      rw [e, pc_add4 _ _ rfl]) pRf fun hX7 => ?_
  -- ret
  refine lstepP htl (0x1e7c + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.ret (.gpr 30#5)) Rf Rf p.sp p.sp
    vRetAddr (fun b => (W b).pstate) (fun b => (W b).pstate) (fun b => (W b).mem) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX7
    (fun b => by rw [exec_ret]; simp only [lst]; rw [epiRegs_30]) pRf fun hX8 => ?_
  exact h hX8

/-- `VRet` at the pair after the epilogue, for `p' = vnext p N Q2 bb nn tt c i'`. -/
theorem vret_of (hz : VEnv k H E C env p s Y kind vs j) {N : Live} {Q2 : List (BitVec 32)}
    {bb nn tt c i' : Nat} {W : Bool → State}
    (hX : XI (drvSec p false) (vEpiS s W p))
    (hr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) N (p.O ++ N) Q2 bb nn tt c (W b))
    (hsl : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hne : ∀ e ∈ N, 0 < e.2)
    (hcrd : p.b + drvUsedPhys p ≤ bb + drvUsedPhys (vnext p N Q2 bb nn tt c i') ∧
      p.n + drvUsedCount p ≤ nn + drvUsedCount (vnext p N Q2 bb nn tt c i') ∧
      p.t + drvUsedBytes p ≤ tt + drvUsedBytes (vnext p N Q2 bb nn tt c i'))
    (hout : VOut C env p (vnext p N Q2 bb nn tt c i') s (vEpiS s W p)) :
    VRet H E C env p s (vEpiS s W p) (vnext p N Q2 bb nn tt c i') := by
  have hd := tokEntry_drvMem hz.he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 :=
    (hd false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hX.good, hX.il, fun _ => rfl, fun b i h1 h2 h27 => epiRegs_cs _ _ _ i h1 h2 h27, hsl,
    fun b => ?_, hX.low, fun b => vtpm hz hne hcrd (hr b) rfl rfl rfl rfl (hX.good b).2.1 (hX.good b).2.2,
    hout⟩
  -- argc
  have hreg := (hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn := Q850.Seal.bfp_not hz.hH (hd b) (vsq_live hz b)
  show readLe (W b).mem (p.sp + 0x78#64) 8 = p.args.length + 1
  rw [← (tokEntry_drvAt hz.he b).2.2.2.2.2.2.2.2.2.1]
  refine readLe_congr fun j hj => ((vfr hz (hr b)).1 _ ?_).2.2
  have e : (p.sp + 0x78#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x78 + j := by
    simp only [mainFrameSize] at h48
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
  have hMF : MainFrame p (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢; rw [e]; omega
  rintro (h | h)
  · unfold slot InRange at h
    rw [e, toNat_add_ofNat _ _ (by simp only [mainFrameSize] at h48; omega)] at h
    omega
  · exact hn.1 _ (hreg _ (Or.inl hMF)).1 (mainFrame_not_scratch hMF) h

theorem used_nil (p : DrvArgs) (bb nn tt : Nat) :
    drvUsedPhys (vnext p [] p.Q bb nn tt 0 p.i) = drvUsedPhys p ∧
    drvUsedCount (vnext p [] p.Q bb nn tt 0 p.i) = drvUsedCount p ∧
    drvUsedBytes (vnext p [] p.Q bb nn tt 0 p.i) = drvUsedBytes p := by
  simp [vnext, drvUsedPhys, drvUsedCount, drvUsedBytes, DrvArgs.tableBlock, DrvArgs.ctxs]

/-- **`vr_ret0`**: `return 0` from `0x1002e7c` with no body block left. -/
theorem vr_ret0_pf (hz : VEnv k H E C env p s Y kind vs j) {bb nn tt : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) 0x1002e7c#64 [] p.O p.Q bb nn tt 0 W)
    (hb : p.b ≤ bb ∧ p.n ≤ nn ∧ p.t ≤ tt) (h0 : ∀ b, (W b).regs.read 0#5 = 0#64) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  refine vepi hz hW fun hX => hz.hret _ (vnext p [] p.Q bb nn tt 0 p.i) ?_
  have hu := used_nil p bb nn tt
  refine vret_of hz hX (fun b => by rw [List.append_nil]; exact lr_of_vr (hW.r b)) hW.slotv
    (fun e he => by simp at he) ⟨by omega, by omega, by omega⟩ (Or.inl ⟨fun b => ?_, rfl⟩)
  show (epiRegs (s b) (tokAddr p) (W b).regs).read 0#5 = 0#64
  rw [epiRegs_lo _ _ _ _ (by decide)]; exact h0 b

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecPS
/-!
# q850 Task B: the specification side (`vparse_eq`, `vparse_pf`) and the lists' credits (`vl_cred_pf`)

* `vBody kind r`: `parseTok`'s branch for `sealv:`/`openv:`/`openvd:` followed by `r`; `parse_v`.
* `vparse_eq`: from `VF`'s fields, `parseTok p.tok` is the two lists and the in-place tail after
  the cursor `j`; `vparse_pf` (VecRBlue's `vparse`).
* `lstore_list` (`lstore` = the parsed list's length), `lstore_le` (at most the commas + 1),
  `tok_split` (the token's requests begin with the two lists' growth), `vl_cred_pf` (VecLBlue's
  `vl_cred`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

theorem vlit_facts {p : DrvArgs} {kind : Nat} (hk : kind ≤ 2) (hpre : VPre p kind) :
    ∃ r, tokStr p = vlit kind ++ r := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · exact tokStr_pre (lit := litSealv) rfl (by decide) hpre
  · exact tokStr_pre (lit := litOpenv) rfl (by decide) hpre
  · exact tokStr_pre (lit := litOpenvd) rfl (by decide) hpre

theorem parse_v {p : DrvArgs} {kind : Nat} {r : Bytes} (hk : kind ≤ 2) (h : tokStr p = vlit kind ++ r) :
    parseTok p.tok = vBody kind r := by
  have h' : p.tok.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = vlit kind ++ r := h
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · unfold parseTok; rw [h']; rfl
  · unfold parseTok; rw [h']; rfl
  · unfold parseTok; rw [h']; rfl

theorem drop_vlit {kind : Nat} (hk : kind ≤ 2) (r : Bytes) :
    (vlit kind ++ r).drop (kwLen kind) = ascii ':' :: r := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem len3 {vs : List Nat} (h : vs.length = 3) : vs = [vs.getD 0 0, vs.getD 1 0, vs.getD 2 0] := by
  match vs, h with
  | [_, _, _], _ => rfl

theorem len2 {vs : List Nat} (h : vs.length = 2) : vs = [vs.getD 0 0, vs.getD 1 0] := by
  match vs, h with
  | [_, _], _ => rfl

theorem vbody_eq {kind : Nat} (hk : kind ≤ 2) {vs : List Nat} {r rest : Bytes}
    (hf : fields (nFields kind) (ascii ':' :: r) = some (vs, rest)) :
    vBody kind r = vRest kind vs rest := by
  have hl := fields_len _ _ _ _ hf
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · have hf' : fields 3 (ascii ':' :: r) = some (vs, rest) := hf
    rw [len3 hl] at hf' ⊢
    simp only [vBody, vRest, hf', Option.bind_eq_bind, Option.bind_some]
    rcases list rest with _ | ⟨ads, r1⟩
    · rfl
    · simp only [Option.bind_some]
      rcases list r1 with _ | ⟨ios, r2⟩
      · rfl
      · simp only [Option.bind_some]
        rcases inplaceTail r2 with _ | ip <;> rfl
  · have hf' : fields 2 (ascii ':' :: r) = some (vs, rest) := hf
    rw [len2 hl] at hf' ⊢
    simp only [vBody, vRest, hf', Option.bind_eq_bind, Option.bind_some]
    rcases list rest with _ | ⟨ads, r1⟩
    · rfl
    · simp only [Option.bind_some]
      rcases list r1 with _ | ⟨ios, r2⟩
      · rfl
      · simp only [Option.bind_some]
        rcases inplaceTail r2 with _ | ip <;> rfl
  · have hf' : fields 3 (ascii ':' :: r) = some (vs, rest) := hf
    rw [len3 hl] at hf' ⊢
    simp only [vBody, vRest, hf', Option.bind_eq_bind, Option.bind_some]
    rcases list rest with _ | ⟨ads, r1⟩
    · rfl
    · simp only [Option.bind_some]
      rcases list r1 with _ | ⟨ios, r2⟩
      · rfl
      · simp only [Option.bind_some]
        rcases inplaceTail r2 with _ | ip <;> rfl

/-- **The parsed token**, from the fields. -/
theorem vparse_eq {p : DrvArgs} {kind : Nat} {vs : List Nat} {j : Nat} (hk : kind ≤ 2) (hpre : VPre p kind)
    (hspec : fields (nFields kind) ((tokStr p).drop (kwLen kind)) = some (vs, (tokStr p).drop j)) :
    parseTok p.tok = vRest kind vs ((tokStr p).drop j) := by
  obtain ⟨r, hr⟩ := vlit_facts hk hpre
  rw [parse_v hk hr]
  rw [hr, drop_vlit hk] at hspec
  rw [← hr] at hspec
  exact vbody_eq hk hspec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **`vparse`**. -/
theorem vparse_pf (hz : VEnv k H E C env p s Y kind vs j) {j1 j2 : Nat} {ads ios : List Nat} {ip : Bool}
    (h1 : list ((tokStr p).drop j) = some (ads, (tokStr p).drop j1))
    (h2 : list ((tokStr p).drop j1) = some (ios, (tokStr p).drop j2))
    (h3 : inplaceTail ((tokStr p).drop j2) = some ip) :
    parseTok p.tok = some (vtok kind vs ads ios ip) := by
  rw [vparse_eq hz.hF.kle hz.hF.pre hz.hF.spec]
  simp [vRest, h1, h2, h3]

/-! ## `lstore` -/

/-! ## The lists' credits -/

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLGlue
/-!
# q850 Task B: `vr_list1` from the pieces (`vr_enter`, `vastepR`, `vl_call_pf`, `vr_ret0`)

```
10030d4 sub x0, x29, #0x10        ; &cur
10030d8 sub x1, x29, #0x18        ; &adl
10030dc sub x2, x29, #0x20        ; &nad
10030e0 bl  list
10030e4 cbz w0, 0x1002e7c         ; return 0
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vat_pc {si : Nat} {S : Secrets} {pc pc' : BitVec 64} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c W) (h : pc = pc') :
    VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c W := h ▸ hW

theorem vat_lx {si : Nat} {S : Secrets} {pc : BitVec 64} {Lx Lx' O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c W) (h : Lx = Lx') :
    VAt H E C env p si kind s Y S pc Lx' O' Q' bb nn tt c W := h ▸ hW

/-- A write to a secret register keeps the public registers equal. -/
theorem pub_write {S : Secrets} {T : Bool → State} (hX : XI S T) (d : BitVec 5) (hd : S.regs d)
    (v : Bool → BitVec 64) :
    ∀ i, ¬ S.regs i → ((T false).regs.write d (v false)).read i = ((T true).regs.write d (v true)).read i :=
  fun i hi => by
    have hne : i ≠ d := fun e => hi (e ▸ hd)
    rw [rwn _ _ hne, rwn _ _ hne]
    exact hX.low.1 i hi

theorem drvSec_r0 : (drvSec p false).regs 0#5 := by simp [drvSec]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecL2
/-!
# q850 Task B: the second `list` (`vr_list2_pf`) and `VAt` helpers

* `vat_regs`: `VAt` after a register-only change (XI given, `x29` kept).
* `valdr`: `ldur xd, [x29, #off]` (`d ≤ 18`) of a frame word known in both runs under `VAt`.
* `larr_keepL`: a list array survives a change keeping its block's bytes.
* `vr_list2_pf`: `0x10030e8`-`0x10030f8` (`list(&cur, &iol, &nio)`); failure `0x1003134`: load `adl`,
  `free(adl)`, `b 0x1002e78`, `mov w0, wzr`, `vr_ret0_pf`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `VAt` after a register/`pc`/flags change. -/
theorem vat_regs (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {pc : BitVec 64}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c T) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (ps : Bool → PState) (hX : XI S (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }))
    (h29 : ∀ b, (Rf b).read 29#5 = (T b).regs.read 29#5) :
    VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c
      (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) := by
  refine ⟨hX, fun b => rfl, fun b => ?_, ⟨hW.sv.m90, hW.sv.m98, hW.sv.ma0, hW.sv.ma8, hW.sv.mb0,
    hW.sv.mb8, hW.sv.mc0, hW.sv.mc8, hW.sv.md0, hW.sv.md8, hW.sv.me0, hW.sv.me8⟩, hW.slotv, hW.kindm,
    fun b => (h29 b).trans (hW.x29 b)⟩
  have r := hW.r b
  exact ⟨r.sp, hz.hH.frame env _ _ _ _ _ (T b) _ r.inv
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    hz.hE.frame env _ _ (T b) _ r.einv ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, rfl⟩, r.lx, r.mf, r.pk, r.ek,
    fun x hx c hc => hz.hC.frame env _ _ (T b) _ (r.ck x hx c hc) (fun _ _ => ⟨rfl, rfl, rfl⟩),
    r.stdin, r.entries, r.fds, r.fd0, r.cle, r.osk⟩

/-- `ldur xd, [x29, #off]` of the frame word at `vq + cc`, known in both runs. -/
theorem valdr (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (d : BitVec 5) (off : BitVec 64) (cc : Nat) (v : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) (.UnscaledOffset (.gpr 29#5) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hd : (d == 31#5) = false)
    (hd18 : d.toNat ≤ 18) (hoff : (0x90#64 : BitVec 64) + off = BitVec.ofNat 64 cc) (hcc : cc + 8 ≤ 0xf0)
    (hW : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hv : ∀ b, (T b).mem.read64 (vq p + BitVec.ofNat 64 cc) = v)
    (h : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o) + 4#64) Lx O' Q'
        bb nn tt c (fun b => { T b with regs := (T b).regs.write d v, pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64, pstate := (T b).pstate }) →
      TReach k St (fun b => { T b with regs := (T b).regs.write d v, pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64, pstate := (T b).pstate }) Q) :
    TReach k St T Q := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have hea : ∀ b, evalAddrMode (T b) (.UnscaledOffset (.gpr 29#5) off) = (vq p + BitVec.ofNat 64 cc, none) :=
    fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [hW.x29 b, x29_off cc off hoff]
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + o)) o .W64 .X64 d (.UnscaledOffset (.gpr 29#5) off)
    (vq p + BitVec.ofNat 64 cc) (fun _ => v) hdec rfl ho h4 hd hW.xi.good hW.pc
    (fun b => not_stop htl (hW.xi.good b).2.1 (by rw [hW.pc b]; exact hnl.1) (by rw [hW.pc b]; exact hnl.2))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]) hea
    (fun b => canRead_of 8 _ fun i hi =>
      isReadable_of_rw (lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo cc i (by omega))).1)
    (fun b => by simp only [ldVal, Mem.readSized]; exact hv b) ?_
  have hX := xi_regs' hW.xi (fun b => (T b).regs.write d v) (BitVec.ofNat 64 (0x1001000 + o) + 4#64)
    (fun i hi => by
      have hid : i ≠ d := fun e => hi (by subst e; simp [drvSec]; omega)
      rw [rwn _ _ hid, rwn _ _ hid]; exact hW.xi.low.1 i hi)
  exact h (vat_regs hz hW _ _ _ hX (fun b => rwn _ _ (fun e => by subst e; simp at hd18)))

theorem lsts_cost (adl iol : BitVec 64) (ads ios : List Nat) (x : Nat) :
    x - Q850.Seal.costP (lblk adl ads.length) - Q850.Seal.costP (lblk iol ios.length) =
      x - Q850.Seal.costP (lsts adl iol ads ios) ∧
    x - Q850.Seal.costC (lblk adl ads.length) - Q850.Seal.costC (lblk iol ios.length) =
      x - Q850.Seal.costC (lsts adl iol ads ios) ∧
    x - Q850.Seal.costB (lblk adl ads.length) - Q850.Seal.costB (lblk iol ios.length) =
      x - Q850.Seal.costB (lsts adl iol ads ios) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [lsts, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB, List.map_append, List.sum_append,
      Nat.sub_sub]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecT1
/-!
# q850 Task B: stores into `do_vec`'s frame under `VAt` (`vat_store`, `vastr`)

* `vat_store` (GENERIC): `VAt` survives a memory change confined to `n ≤ 8` bytes at `vq + cc`
  (`cc + n ≤ 0x90`, apart from the kind's local `[68, 72)`), permissions kept, `XI` given.
* `vastr`: `str`/`stur` (`X64` or `W32`) of any value into such a frame cell.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem sp70_vq (p : DrvArgs) : p.sp + 0x70#64 = vq p + BitVec.ofNat 64 0x160 := by
  unfold vq
  rw [show BitVec.ofNat 64 0x160 = 0xf0#64 + 0x70#64 by rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **`VAt` across a store into the frame** (memory changed only at `[vq + cc, vq + cc + n)`). -/
theorem vat_store (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {pc pc' : BitVec 64}
    {Lx : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx p.O Q' bb nn tt c T) (cc n : Nat) (hn : n ≤ 8)
    (hcc : cc + n ≤ 0x90) (hk : cc + n ≤ 68 ∨ 72 ≤ cc) (m' : Bool → Memory)
    (hkeep : ∀ b x, Off x (vq p + BitVec.ofNat 64 cc) n → (m' b).read8 x = (T b).mem.read8 x)
    (hpv : ∀ b x, (m' b).perm x = (T b).mem.perm x ∧ (m' b).vmMeta x = (T b).mem.vmMeta x)
    (hX : XI S (fun b => { T b with mem := m' b, pc := pc' })) :
    VAt H E C env p si kind s Y S pc' Lx p.O Q' bb nn tt c (fun b => { T b with mem := m' b, pc := pc' }) := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have ap : ∀ b (c' k' : Nat), c' < 2 ^ 32 → k' ≤ 8 → (c' + k' ≤ cc ∨ cc + n ≤ c') →
      ∀ i, i < k' → (m' b).read8 (vq p + BitVec.ofNat 64 c' + BitVec.ofNat 64 i) =
        (T b).mem.read8 (vq p + BitVec.ofNat 64 c' + BitVec.ofNat 64 i) :=
    fun b c' k' h1 h2 h3 i hi => hkeep b _ (vq_apn c' cc k' n h1 (by omega) h2 hn h3 i hi)
  refine ⟨hX, fun b => rfl, fun b => ?_, vsaved_frame hW.sv fun b c' h1 h2 =>
      read64_congr (P := fun x => ∃ i, i < 8 ∧ x = vq p + BitVec.ofNat 64 c' + BitVec.ofNat 64 i)
        (fun x ⟨i, hi, e⟩ => e ▸ ap b c' 8 (by omega) (by omega) (Or.inr (by omega)) i hi) _
        (fun i hi => ⟨i, hi, rfl⟩),
    fun b => ?_, fun b => ?_, hW.x29⟩
  · have hr := lr_of_vr (hW.r b)
    refine vr_of_lr (lr_mem hz hr (lfv hz).2.2.2 (F := fun a => ¬ Off a (vq p + BitVec.ofNat 64 cc) n)
      (fun a ha => Or.inl ?_) (fun a ha => ⟨(hpv b a).1, (hpv b a).2, hkeep b a (Classical.not_not.1 ha)⟩)
      (fun a => hpv b a) rfl rfl) (hW.r b).sp
    unfold Off at ha
    have e : vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 (a - (vq p + BitVec.ofNat 64 cc)).toNat = a := by
      bv_omega
    rw [← e]
    exact scr_vq hlo cc _ (by omega)
  · show (m' b).read64 _ = _
    rw [← hW.slotv b, sp70_vq]
    exact read64_congr (P := fun x => ∃ i, i < 8 ∧ x = vq p + BitVec.ofNat 64 0x160 + BitVec.ofNat 64 i)
      (fun x ⟨i, hi, e⟩ => e ▸ ap b 0x160 8 (by omega) (by omega) (Or.inr (by omega)) i hi) _
      (fun i hi => ⟨i, hi, rfl⟩)
  · show (m' b).read32 _ = _
    rw [← hW.kindm b]
    exact read32_congr (P := fun x => ∃ i, i < 4 ∧ x = vq p + BitVec.ofNat 64 68 + BitVec.ofNat 64 i)
      (fun x ⟨i, hi, e⟩ => e ▸ ap b 68 4 (by omega) (by omega) (by omega) i hi) _
      (fun i hi => ⟨i, hi, rfl⟩)

/-- **A store into the frame** (`X64` or `W32`) under `VAt`. -/
theorem vastr (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {Lx : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (sz : MemWidth) (rt : Reg) (addr : AddrMode) (cc : Nat)
    (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hsz : sz = .X64 ∨ sz = .W32) (hcc : cc + 8 ≤ 0x90 ∨ (sz = .W32 ∧ cc + 4 ≤ 0x90))
    (hk : cc + 8 ≤ 68 ∨ 72 ≤ cc ∨ (sz = .W32 ∧ cc + 4 ≤ 68))
    (hW : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx p.O Q' bb nn tt c T)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (vq p + BitVec.ofNat 64 cc, none))
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (h : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o) + 4#64) Lx p.O Q'
        bb nn tt c (fun b => { T b with mem := (T b).mem.writeSized sz (vq p + BitVec.ofNat 64 cc) (v b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) →
      TReach k St (fun b => { T b with mem := (T b).mem.writeSized sz (vq p + BitVec.ofNat 64 cc) (v b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St T Q := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have hsec : ∀ i, (drvSec p false).mem (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) ∨ cc + i ≥ 0xf0 :=
    fun i => by
      rcases Nat.lt_or_ge (cc + i) 0xf0 with h1 | h1
      · exact Or.inl (Or.inr (scr_vq hlo cc i h1))
      · exact Or.inr h1
  have hrw : ∀ b i, cc + i < 0xf0 → IsRw (T b).mem (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) ∧
      ¬ InImage (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) :=
    fun b i hi => lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo cc i hi)
  rcases hsz with rfl | rfl
  · have hc8 : cc + 8 ≤ 0x90 := by rcases hcc with h | ⟨h, -⟩; exact h; cases h
    have hk8 : cc + 8 ≤ 68 ∨ 72 ≤ cc := by rcases hk with h | h | ⟨h, -⟩; exact Or.inl h; exact Or.inr h; cases h
    have hst : ∀ b, StoreOk (T b).mem (vq p + BitVec.ofNat 64 cc) 8 := fun b =>
      storeOk_of_off (fun i hi => (hrw b i (by omega)).1) (fun i hi => (hrw b i (by omega)).2)
    refine xstepStr htl o .X64 rt addr _ v hdec ho h4 hnl hW.xi hW.pc hal hea (fun b => (hst b).1) hv ?_
    have hX := xi_store64 hW.xi (vq p + BitVec.ofNat 64 cc) v (BitVec.ofNat 64 (0x1001000 + o) + 4#64) hst
      (Or.inr fun i hi => ((hsec i).resolve_right (by omega)))
    exact h (vat_store hz hW cc 8 (by omega) hc8 hk8 _ (fun b x hx => read8_write64_off _ _ _ _ hx)
      (fun b x => write64_pv (v b) (hst b).1 x) hX)
  · have hc4 : cc + 4 ≤ 0x90 := by rcases hcc with h | ⟨-, h⟩ <;> omega
    have hk4 : cc + 4 ≤ 68 ∨ 72 ≤ cc := by rcases hk with h | h | ⟨-, h⟩ <;> omega
    have hst : ∀ b, StoreOk (T b).mem (vq p + BitVec.ofNat 64 cc) 4 := fun b =>
      storeOk_of_off (fun i hi => (hrw b i (by omega)).1) (fun i hi => (hrw b i (by omega)).2)
    refine xstepStr htl o .W32 rt addr _ v hdec ho h4 hnl hW.xi hW.pc hal hea (fun b => (hst b).1) hv ?_
    have hX := xi_store32 hW.xi (vq p + BitVec.ofNat 64 cc) (fun b => (v b).setWidth 32)
      (BitVec.ofNat 64 (0x1001000 + o) + 4#64) hst (Or.inr fun i hi => ((hsec i).resolve_right (by omega)))
    exact h (vat_store hz hW cc 4 (by omega) hc4 hk4 _ (fun b x hx => read8_write32_off _ _ _ _ hx)
      (fun b x => write32_pv _ (hst b).1 x) hX)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecT2
/-!
# q850 Task B: helpers for `inplace_tail` (`vr_tail`)

* `valdb`: `ldrb wd, [xn, #off]` of a byte known in both runs under `VAt`.
* `larr_fr`: a list array (a block of `Lx`) survives a change keeping every byte off `others`.
* `frk64`/`frk32`: frame stores keep bytes off `others`; `fr64`/`fr32`: and the other frame words.
* `tail_nul`, `tail_p`: `inplaceTail` from the token's bytes; `cbz8`, `b_ne3a`, `b_ne70`.
* `vt_of`: `VT` from `VL` at `0x10030fc` and the three stores.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `ldrb wd, [xn, #off]` of a byte known in both runs. -/
theorem valdb (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (d n : BitVec 5) (off a : BitVec 64) (cb : BitVec 8)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.Offset (.gpr n) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hd29 : d ≠ 29#5)
    (hW : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (ha : ∀ b, (T b).regs.read n = a) (hc : ∀ b, (T b).mem.read8 (a + off) = cb)
    (hr : ∀ b, (T b).mem.canRead (a + off) 1 = true)
    (h : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o) + 4#64) Lx O' Q'
        bb nn tt c (fun b => { T b with regs := (T b).regs.write d (zb8 cb), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64, pstate := (T b).pstate }) →
      TReach k St (fun b => { T b with regs := (T b).regs.write d (zb8 cb), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64, pstate := (T b).pstate }) Q) :
    TReach k St T Q := by
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + o)) o .W32 .B8 d (.Offset (.gpr n) off)
    (a + off) (fun _ => zb8 cb) hdec rfl ho h4 hd hW.xi.good hW.pc
    (fun b => not_stop htl (hW.xi.good b).2.1 (by rw [hW.pc b]; exact hnl.1) (by rw [hW.pc b]; exact hnl.2))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by simp [evalAddrMode, CpuState.readReg64, hn, ha b]) hr
    (fun b => by simp only [ldVal, Mem.readSized]; rw [hc b]; exact zx_ldb _) ?_
  have hX := xi_regs' hW.xi (fun b => (T b).regs.write d (zb8 cb)) (BitVec.ofNat 64 (0x1001000 + o) + 4#64)
    (fun i hi => by
      by_cases e : i = d
      · subst e; rw [rws, rws]
      · rw [rwn _ _ e, rwn _ _ e]; exact hW.xi.low.1 i hi)
  exact h (vat_regs hz hW _ _ _ hX (fun b => rwn _ _ (Ne.symm hd29)))

/-- A list array in `Lx` survives a change keeping the bytes off `others`. -/
theorem larr_fr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {a : BitVec 64} {xs : List Nat}
    (hf : xs ≠ [] → (a, 8 * lcap xs.length) ∈ Lx) (hA : LArr w.mem a xs) {m' : Memory}
    (hk : ∀ x, ¬ env.others x → m'.read8 x = w.mem.read8 x) : LArr m' a xs := by
  by_cases h0 : xs = []
  · subst h0; intro i hi; simp at hi
  have hm := hf h0
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hmem : (a, 8 * lcap xs.length) ∈ p.L ++ Lx := List.mem_append_right _ hm
  have hb : a.toNat + 8 * lcap xs.length ≤ 2 ^ 48 := (hl.2 _ hmem).1
  have hlc := lcap_le (k := xs.length) (List.length_pos_iff.2 h0)
  refine larr_move (fun q hq => hk _ ?_) hA
  have hin : InRange a (8 * lcap xs.length) (a + BitVec.ofNat 64 q) := by
    unfold InRange
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  exact ((hl.2 _ hmem).2 _ hin).2.1

theorem frk64 (hz : VEnv k H E C env p s Y kind vs j) (m : Memory) (cc : Nat) (hcc : cc + 8 ≤ 0xf0)
    (v : BitVec 64) (x : BitVec 64) (hx : ¬ env.others x) :
    (m.writeSized .X64 (vq p + BitVec.ofNat 64 cc) v).read8 x = m.read8 x := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  simp only [Mem.writeSized]
  exact read8_write64_off _ _ _ _ (off_of_ne fun i hi e => hx (e ▸ ((lfv hz).2.1 _ (scr_vq hlo cc i (by omega))).1))

theorem frk32 (hz : VEnv k H E C env p s Y kind vs j) (m : Memory) (cc : Nat) (hcc : cc + 4 ≤ 0xf0)
    (v : BitVec 64) (x : BitVec 64) (hx : ¬ env.others x) :
    (m.writeSized .W32 (vq p + BitVec.ofNat 64 cc) v).read8 x = m.read8 x := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  simp only [Mem.writeSized]
  exact read8_write32_off _ _ _ _ (off_of_ne4 fun i hi e => hx (e ▸ ((lfv hz).2.1 _ (scr_vq hlo cc i (by omega))).1))

theorem fr64 (m : Memory) (a c : Nat) (v : BitVec 64) (ha : a < 0x100) (hc : c < 0x100)
    (h : a + 8 ≤ c ∨ c + 8 ≤ a) :
    (m.writeSized .X64 (vq p + BitVec.ofNat 64 a) v).read64 (vq p + BitVec.ofNat 64 c) =
      m.read64 (vq p + BitVec.ofNat 64 c) := by
  simp only [Mem.writeSized]; exact rd_w64 m a c v ha hc h

theorem fr32 (m : Memory) (a c : Nat) (v : BitVec 64) (ha : a < 0x100) (hc : c < 0x100)
    (h : a + 4 ≤ c ∨ c + 8 ≤ a) :
    (m.writeSized .W32 (vq p + BitVec.ofNat 64 a) v).read64 (vq p + BitVec.ofNat 64 c) =
      m.read64 (vq p + BitVec.ofNat 64 c) := by
  simp only [Mem.writeSized]; exact rd_w32 m a c _ ha hc h

theorem tb_get {p : DrvArgs} {i : Nat} (hi : i < (tokStr p).length) : tb p i = (tokStr p)[i] := by
  unfold tb
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

theorem tail_nul {p : DrvArgs} {j2 : Nat} (hj : j2 ≤ (tokStr p).length) (h0 : tb p j2 = 0#8) :
    inplaceTail ((tokStr p).drop j2) = some false := by
  have : j2 = (tokStr p).length := by
    rcases Nat.lt_or_ge j2 (tokStr p).length with h | h
    · exact absurd h0 (tb_nz h)
    · omega
  rw [this, List.drop_length]; rfl

theorem tail_p {p : DrvArgs} {j2 : Nat} (hj : j2 ≤ (tokStr p).length) (h1 : tb p j2 = 0x3a#8)
    (h2 : tb p (j2 + 1) = 0x70#8) (h3 : tb p (j2 + 2) = 0#8) :
    inplaceTail ((tokStr p).drop j2) = some true := by
  have l1 : j2 < (tokStr p).length := tb_lt_of_nz hj (by rw [h1]; decide)
  have l2 : j2 + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (by rw [h2]; decide)
  have l3 : j2 + 2 = (tokStr p).length := by
    rcases Nat.lt_or_ge (j2 + 2) (tokStr p).length with h | h
    · exact absurd h3 (tb_nz h)
    · omega
  rw [tb_get l1] at h1
  rw [tb_get l2] at h2
  rw [List.drop_eq_getElem_cons l1, List.drop_eq_getElem_cons l2, show j2 + 1 + 1 = j2 + 2 by omega, l3,
    List.drop_length, h1, h2]
  decide

theorem cbz8 : ∀ c : BitVec 8, ((((zb8 c).truncate 32).zeroExtend 64 : BitVec 64) == 0#64) = decide (c = 0#8) :=
  byte_all (by decide +kernel)

theorem b_ne3a : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (c ≠ 0x3a#8) :=
  byte_all (by decide +kernel)

theorem b_ne70 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x70#12) = decide (c ≠ 0x70#8) :=
  byte_all (by decide +kernel)

/-- `VT` from `VL` at `0x10030fc` and the three stores. -/
theorem vt_of (hz : VEnv k H E C env p s Y kind vs j) {j2 : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {W T : Bool → State}
    (hW : VL H E C env p s Y kind vs 0x10030fc#64 j2 ads ios adl iol W)
    (hva : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) 0x1003150#64 (lsts adl iol ads ios) p.O p.Q
      (p.b - Q850.Seal.costP (lsts adl iol ads ios)) (p.n - Q850.Seal.costC (lsts adl iol ads ios))
      (p.t - Q850.Seal.costB (lsts adl iol ads ios)) 0 T)
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 → (T b).regs.read i = (W b).regs.read i)
    (hm : ∀ b, (T b).mem = (((W b).mem.writeSized .X64 (vq p + BitVec.ofNat 64 0x28)
      (BitVec.ofNat 64 (vs.getD 0 0))).writeSized .X64 (vq p + BitVec.ofNat 64 0x18)
      (if kind = 0 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64)).writeSized .W32
      (vq p + BitVec.ofNat 64 0x54) (if ip then 0#64 else 1#64)) :
    VT H E C env p s Y kind vs j2 ads ios adl iol ip T := by
  have k64 : ∀ b c, c < 0x100 → c + 8 ≤ 0x18 ∨ 0x58 ≤ c →
      (T b).mem.read64 (vq p + BitVec.ofNat 64 c) = (W b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
    fun b c h1 h2 => by
      rw [hm b, fr32 _ 0x54 c _ (by omega) h1 (by omega), fr64 _ 0x18 c _ (by omega) h1 (by omega),
        fr64 _ 0x28 c _ (by omega) h1 (by omega)]
  have kno : ∀ b x, ¬ env.others x → (T b).mem.read8 x = (W b).mem.read8 x := fun b x hx => by
    rw [hm b, frk32 hz _ 0x54 (by omega) _ x hx, frk64 hz _ 0x18 (by omega) _ x hx,
      frk64 hz _ 0x28 (by omega) _ x hx]
  have hr := fun b => lr_of_vr (hW.va.r b)
  refine ⟨⟨hva, ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b i hi => ?_⟩,
    fun b => (k64 b 0x80 (by omega) (by omega)).trans (hW.cur b),
    fun b => (k64 b 0x78 (by omega) (by omega)).trans (hW.m78 b),
    fun b => (k64 b 0x70 (by omega) (by omega)).trans (hW.m70 b),
    fun b => (k64 b 0x68 (by omega) (by omega)).trans (hW.m68 b),
    fun b => (k64 b 0x60 (by omega) (by omega)).trans (hW.m60 b),
    fun b => larr_fr hz (hr b) (fun h0 => by simp [lsts, lblk, h0]) (hW.arrA b) (kno b),
    fun b => larr_fr hz (hr b) (fun h0 => by simp [lsts, lblk, h0]) (hW.arrI b) (kno b),
    hW.a0, hW.i0, hW.jle⟩, fun b => ?_, fun b => ?_, fun b => ?_⟩
  · rw [hcs b 19#5 (by decide) (by decide)]; exact hW.rg.x19 b
  · rw [hcs b 20#5 (by decide) (by decide)]; exact hW.rg.x20 b
  · rw [hcs b 21#5 (by decide) (by decide)]; exact hW.rg.x21 b
  · rw [hcs b 22#5 (by decide) (by decide)]; exact hW.rg.x22 b
  · rw [hcs b 24#5 (by decide) (by decide)]; exact hW.rg.x24 b
  · have hr' : 19 ≤ i.toNat ∧ i.toNat ≤ 28 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
    rw [hcs b i hr'.1 hr'.2]; exact hW.rg.cs b i hi
  · rw [hm b, fr32 _ 0x54 0x28 _ (by omega) (by omega) (by omega), fr64 _ 0x18 0x28 _ (by omega) (by omega)
      (by omega)]
    simp only [Mem.writeSized]; exact read64_write64_same _ _ _
  · rw [hm b, fr32 _ 0x54 0x18 _ (by omega) (by omega) (by omega)]
    simp only [Mem.writeSized]; exact read64_write64_same _ _ _
  · rw [hm b]
    simp only [Mem.writeSized]
    rw [read32_write32_same]
    cases ip <;> rfl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecT3
/-!
# q850 Task B: steps of `inplace_tail` (`vr_tail`) with abstract continuations

* `tldb` (`ldrb`), `tcbz` (`cbz w`), `tcne` (`cmp w, #imm; b.ne`): the continuation gets any `V`
  with the new registers and the same memory.
* `tail_fail` (`0x1003124`): free both list arrays, return 0.
* `tail_st` (`0x1003144`/`0x10035d8`): `str x20, [sp, #40]; str x22, [sp, #24]; stur wt, [x29, #-60]`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem pc4 (o : Nat) : BitVec.ofNat 64 (0x1001000 + o) + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
  rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm

theorem rdw32 (st : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    st.readReg .W32 (.gpr d) = ((st.regs.read d).truncate 32).zeroExtend 64 := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd, Bool.false_eq_true, if_false]

theorem vq_al16 (hz : VEnv k H E C env p s Y kind vs j) : (vq p).toNat % 16 = 0 := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  have hal := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  rw [hq]; simp only [drvStackNeed] at hlo; omega

/-- `ldrb` with an abstract continuation. -/
theorem tldb (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (d n : BitVec 5) (off a : BitVec 64) (cb : BitVec 8)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.Offset (.gpr n) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hd29 : d ≠ 29#5)
    (hW : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (ha : ∀ b, (T b).regs.read n = a) (hc : ∀ b, (T b).mem.read8 (a + off) = cb)
    (hr : ∀ b, (T b).mem.canRead (a + off) 1 = true)
    (h : ∀ V, VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + (o + 4))) Lx O' Q'
        bb nn tt c V → (∀ b, (V b).regs = (T b).regs.write d (zb8 cb)) → (∀ b, (V b).mem = (T b).mem) →
      TReach k St V Q) :
    TReach k St T Q :=
  valdb hz htl o d n off a cb hdec ho h4 hnl hd hn hd29 hW ha hc hr fun hV =>
    h _ (vat_pc hV (pc4 o)) (fun _ => rfl) (fun _ => rfl)

/-- `cbz w` on a known byte with an abstract continuation. -/
theorem tcbz (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (d : BitVec 5) (off : BitVec 64) (cb : BitVec 8)
    (hdec : decode (word o) = some (.cbz .W32 false (.gpr d) off))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hd : (d == 31#5) = false)
    (hW : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hr : ∀ b, (T b).regs.read d = zb8 cb)
    (h : ∀ V, VAt H E C env p si kind s Y (drvSec p false)
        (if cb = 0#8 then BitVec.ofNat 64 (0x1001000 + o) + off else BitVec.ofNat 64 (0x1001000 + (o + 4)))
        Lx O' Q' bb nn tt c V → (∀ b, (V b).regs = (T b).regs) → (∀ b, (V b).mem = (T b).mem) →
      TReach k St V Q) :
    TReach k St T Q := by
  refine vastepR hz htl o (.cbz .W32 false (.gpr d) off) (fun b => (T b).regs) _ (fun b => (T b).pstate)
    hdec ho h4 (by simp) rfl (fun _ _ => rfl) hnl hW (fun b => ?_) (fun i hi => hW.xi.low.1 i hi)
    (fun hf => absurd trivial hf) (fun b => rfl) fun hV => h _ hV (fun _ => rfl) (fun _ => rfl)
  rw [Q786.exec_cbz32, hW.pc b, rdw32 _ _ hd, hr b, cbz8, ← pc4 o]
  by_cases h0 : cb = 0#8
  · simp only [h0, decide_true, if_true]
  · simp only [h0, decide_false, Bool.false_eq_true, if_false]

/-- `cmp w, #imm; b.ne` on a known byte with an abstract continuation. -/
theorem tcne (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (d : BitVec 5) (imm : BitVec 12) (off : BitVec 64) (cb c' : BitVec 8)
    (hd1 : decode (word o) = some (.addSubImm .W32 .SUBS .xzr (.gpr d) imm false))
    (hd2 : decode (word (o + 4)) = some (.bCond .NE off))
    (ho : o + 8 ≤ 0xe000) (h4 : o % 4 = 0) (hn1 : NLo o) (hn2 : NLo (o + 4)) (hd : (d == 31#5) = false)
    (hW : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hr : ∀ b, (T b).regs.read d = zb8 cb)
    (hne : ConditionHolds .NE (flagsWI .SUBS (zb8 cb) imm) = decide (cb ≠ c'))
    (h : ∀ V, VAt H E C env p si kind s Y (drvSec p false)
        (if cb ≠ c' then BitVec.ofNat 64 (0x1001000 + (o + 4)) + off else BitVec.ofNat 64 (0x1001000 + (o + 4 + 4)))
        Lx O' Q' bb nn tt c V → (∀ b, (V b).regs = (T b).regs) → (∀ b, (V b).mem = (T b).mem) →
      TReach k St V Q) :
    TReach k St T Q := by
  refine vastepR hz htl o (.addSubImm .W32 .SUBS .xzr (.gpr d) imm false) (fun b => (T b).regs)
    (BitVec.ofNat 64 (0x1001000 + o) + 4#64) (fun b => flagsWI .SUBS (zb8 cb) imm)
    hd1 (by omega) h4 (by simp) rfl (fun _ _ => rfl) hn1 hW
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ hd, hr b, hW.pc b])
    (fun i hi => hW.xi.low.1 i hi) (fun _ => rfl) (fun b => rfl) fun hV1 => ?_
  have hV1' := vat_pc hV1 (pc4 o)
  have e : ∀ st : State, st.pstate = flagsWI .SUBS (zb8 cb) imm → st.pc = BitVec.ofNat 64 (0x1001000 + (o + 4)) →
      execInstPure (.bCond .NE off) st = { st with pc := if cb ≠ c' then BitVec.ofNat 64 (0x1001000 + (o + 4)) + off else BitVec.ofNat 64 (0x1001000 + (o + 4 + 4)) } := fun st h1 h2 => by
    rw [exec_bcond, h1, h2, hne, pc4 (o + 4)]
    by_cases hc : cb = c'
    · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
    · simp only [hc, ne_eq, not_false_eq_true, decide_true, if_true]
  refine vastepR hz htl (o + 4) (.bCond .NE off) (fun b => (T b).regs) _ (fun b => flagsWI .SUBS (zb8 cb) imm)
    hd2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) hn2 hV1'
    (fun b => by rw [e _ rfl (hV1'.pc b)])
    (fun i hi => hV1'.xi.low.1 i hi) (fun _ => rfl) (fun b => rfl) fun hV => h _ hV (fun _ => rfl) (fun _ => rfl)

/-- **Failure** at `0x1003124`: free both list arrays and return 0. -/
theorem tail_fail (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64}
    {T : Bool → State}
    (hV : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + 0x2124))
      (lsts adl iol ads ios) p.O p.Q
      (p.b - Q850.Seal.costP (lsts adl iol ads ios)) (p.n - Q850.Seal.costC (lsts adl iol ads ios))
      (p.t - Q850.Seal.costB (lsts adl iol ads ios)) 0 T)
    (h78 : ∀ b, (T b).mem.read64 (vq p + BitVec.ofNat 64 0x78) = adl)
    (h68 : ∀ b, (T b).mem.read64 (vq p + BitVec.ofNat 64 0x68) = iol)
    (ha0 : ads = [] → adl = 0#64) (hi0 : ios = [] → iol = 0#64) :
    TReach k (fun b => TokStop (s b)) T (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  -- ldur x0, [x29, #-24]
  refine valdr hz htl 0x2124 0#5 0xffffffffffffffe8#64 0x78 adl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl (by decide) (by decide) (by omega) hV h78 fun hV1 => ?_
  have hV1' := vat_lx (vat_pc hV1 (pc' := BitVec.ofNat 64 (0x1001000 + 0x2128)) rfl)
    (show lsts adl iol ads ios = lblk adl ads.length ++ lblk iol ios.length from rfl)
  -- bl free
  refine vr_free_pf hz (o := 0x2128) rfl (by decide) (by decide) (nlo_ok (by decide) (by decide))
    (by decide) (by decide) hV1' (fun b => rws _ _ _)
    (fun hn => ha0 (List.length_eq_zero_iff.1 hn)) fun W3 hV3 hK => ?_
  -- ldur x0, [x29, #-40]
  refine valdr hz htl 0x212c 0#5 0xffffffffffffffd8#64 0x68 iol rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl (by decide) (by decide) (by omega) (vat_pc hV3 rfl)
    (fun b => (lk64 hK b 0x68 (by omega) (fun _ _ h => h)).trans (h68 b)) fun hV4 => ?_
  have hV4' := vat_pc hV4 (pc' := BitVec.ofNat 64 (0x1001000 + 0x2130)) rfl
  -- b 0x1003138
  refine vastepR hz htl 0x2130 (.b 0x8#64) (fun b => (W3 b).regs.write 0#5 iol)
    (BitVec.ofNat 64 (0x1001000 + 0x2138)) (fun b => (W3 b).pstate) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hV4'
    (fun b => by rw [Q786.exec_b, hV4'.pc b]; rfl)
    (fun i hi => hV4'.xi.low.1 i hi) (fun hf => absurd trivial hf) (fun b => rfl) fun hV5 => ?_
  -- bl free
  refine vr_free_pf hz (o := 0x2138) rfl (by decide) (by decide) (nlo_ok (by decide) (by decide))
    (by decide) (by decide) (vat_lx hV5 (List.append_nil _).symm) (fun b => rws _ _ _)
    (fun hn => hi0 (List.length_eq_zero_iff.1 hn)) fun W6 hV6 _ => ?_
  -- b 0x1002e78
  refine vastepR hz htl 0x213c (.b 0xfffffffffffffd3c#64) (fun b => (W6 b).regs) 0x1002e78#64
    (fun b => (W6 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nlo_ok (by decide) (by decide)) (vat_pc hV6 rfl)
    (fun b => by rw [Q786.exec_b, hV6.pc b]; rfl)
    (fun i hi => hV6.xi.low.1 i hi) (fun hf => absurd trivial hf) (fun b => rfl) fun hV7 => ?_
  -- mov w0, wzr
  refine vastepR hz htl 0x1e78 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun b => (W6 b).regs.write 0#5 0#64) 0x1002e7c#64 (fun b => (W6 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) (vat_pc hV7 rfl)
    (fun b => by rw [Q796.exec_movwzr _ _ rfl]; rfl)
    (pub_write hV7.xi 0#5 drvSec_r0 (fun _ => 0#64)) (fun hf => absurd trivial hf)
    (fun b => rwn _ _ (by decide)) fun hV8 => ?_
  have eP := (lsts_cost adl iol ads ios p.b).1
  have eC := (lsts_cost adl iol ads ios p.n).2.1
  have eB := (lsts_cost adl iol ads ios p.t).2.2
  exact vr_ret0_pf hz hV8 ⟨by omega, by omega, by omega⟩ (fun b => rws _ _ _)

/-- **The three stores** of the in-place test's exits: `str x20, [sp, #40]; str x22, [sp, #24];
`stur wt, [x29, #-60]`. -/
theorem tail_st (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {Lx : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (rt : Reg) (ip : Bool)
    (hd1 : decode (word o) = some (.str .X64 (.gpr 20#5) (.Offset .sp 0x28#64)))
    (hd2 : decode (word (o + 4)) = some (.str .X64 (.gpr 22#5) (.Offset .sp 0x18#64)))
    (hd3 : decode (word (o + 4 + 4)) =
      some (.str .W32 rt (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc4#64)))
    (ho : o + 12 ≤ 0xe000) (h4 : o % 4 = 0) (hn1 : NLo o) (hn2 : NLo (o + 4)) (hn3 : NLo (o + 4 + 4))
    (hV : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx p.O Q' bb nn tt c T)
    (h20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 (vs.getD 0 0))
    (h22 : ∀ b, (T b).regs.read 22#5 = if kind = 0 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64)
    (hrt : ∀ b, (T b).readReg64 rt = if ip then 0#64 else 1#64)
    (h : ∀ V, VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4))) Lx p.O Q'
        bb nn tt c V → (∀ b, (V b).regs = (T b).regs) →
        (∀ b, (V b).mem = (((T b).mem.writeSized .X64 (vq p + BitVec.ofNat 64 0x28)
          (BitVec.ofNat 64 (vs.getD 0 0))).writeSized .X64 (vq p + BitVec.ofNat 64 0x18)
          (if kind = 0 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64)).writeSized .W32
          (vq p + BitVec.ofNat 64 0x54) (if ip then 0#64 else 1#64)) →
      TReach k St V Q) :
    TReach k St T Q := by
  have hal : ∀ T' : Bool → State, (∀ b, (T' b).sp = vq p) → ∀ b off,
      checkAddrSPAligned (T' b) (.Offset .sp off) = true := fun T' hs b off => by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
    show (((T' b).sp &&& 0b1111#64) == 0#64) = true
    rw [hs b]; exact spAligned_of (vq_al16 hz)
  have hea : ∀ T' : Bool → State, (∀ b, (T' b).sp = vq p) → ∀ b (cc : Nat),
      evalAddrMode (T' b) (.Offset .sp (BitVec.ofNat 64 cc)) = (vq p + BitVec.ofNat 64 cc, none) :=
    fun T' hs b cc => by simp only [evalAddrMode, CpuState.readReg64]; rw [hs b]
  refine vastr hz htl o .X64 (.gpr 20#5) (.Offset .sp 0x28#64) 0x28 (fun _ => BitVec.ofNat 64 (vs.getD 0 0))
    hd1 (by omega) h4 hn1 (Or.inl rfl) (Or.inl (by omega)) (Or.inl (by omega)) hV
    (fun b => hal T (fun b => (hV.r b).sp) b _) (fun b => hea T (fun b => (hV.r b).sp) b 0x28)
    (fun b => by
      simp only [CpuState.readReg64, show ((20#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true,
        if_false]
      exact h20 b) fun hV1 => ?_
  have hV1' := vat_pc hV1 (pc4 o)
  refine vastr hz htl (o + 4) .X64 (.gpr 22#5) (.Offset .sp 0x18#64) 0x18
    (fun _ => if kind = 0 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64)
    hd2 (by omega) (by omega) hn2 (Or.inl rfl) (Or.inl (by omega)) (Or.inl (by omega)) hV1'
    (fun b => hal _ (fun b => (hV1'.r b).sp) b _) (fun b => hea _ (fun b => (hV1'.r b).sp) b 0x18)
    (fun b => by
      simp only [CpuState.readReg64, show ((22#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true,
        if_false]
      exact h22 b) fun hV2 => ?_
  have hV2' := vat_pc hV2 (pc4 (o + 4))
  refine vastr hz htl (o + 4 + 4) .W32 rt (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc4#64) 0x54
    (fun _ => if ip then 0#64 else 1#64)
    hd3 (by omega) (by omega) hn3 (Or.inr rfl) (Or.inr ⟨rfl, by omega⟩) (Or.inr (Or.inl (by omega))) hV2'
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [hV2'.x29 b, x29_off 0x54 _ (by decide)])
    (fun b => hrt b) fun hV3 => h _ (vat_pc hV3 (pc4 (o + 4 + 4))) (fun _ => rfl) (fun _ => rfl)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecT4
/-!
# q850 Task B: `inplace_tail` (`vr_tail_pf`, `0x10030fc`-`0x100314c`, `0x10035d8`-`0x10035e4`)

The byte after the second list: NUL (`ip = false`), `":p"` then NUL (`ip = true`), or anything else
(free both list arrays, return 0).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem ne8 {i : BitVec 5} (h : 19 ≤ i.toNat) : i ≠ 8#5 := fun e => by subst e; simp at h
theorem ne9 {i : BitVec 5} (h : 19 ≤ i.toNat) : i ≠ 9#5 := fun e => by subst e; simp at h

/-- **`inplace_tail`** (the statement of `VecRBlue.vr_tail`). -/
theorem vr_tail_pf (hz : VEnv k H E C env p s Y kind vs j) {j2 : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {W : Bool → State}
    (hW : VL H E C env p s Y kind vs 0x10030fc#64 j2 ads ios adl iol W)
    (h : ∀ ip V, VT H E C env p s Y kind vs j2 ads ios adl iol ip V →
      inplaceTail ((tokStr p).drop j2) = some ip →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hv0 := vat_pc hW.va (pc' := BitVec.ofNat 64 (0x1001000 + 0x20fc)) rfl
  have tk : ∀ b i, i ≤ (tokStr p).length → (W b).mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
      (W b).mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true :=
    fun b i hi => tok_memL hz (lr_of_vr (hW.va.r b)) i hi
  have ad : ∀ i, tokAddr p + BitVec.ofNat 64 j2 + BitVec.ofNat 64 i = tokAddr p + BitVec.ofNat 64 (j2 + i) :=
    fun i => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  -- ldur x8, [x29, #-16]
  refine valdr hz htl 0x20fc 8#5 0xfffffffffffffff0#64 0x80 (tokAddr p + BitVec.ofNat 64 j2) rfl (by decide)
    (by decide) (nlo_ok (by decide) (by decide)) rfl (by decide) (by decide) (by omega) hv0 hW.cur fun hV1 => ?_
  -- ldrb w9, [x8]
  refine tldb hz htl 0x2100 9#5 8#5 0#64 (tokAddr p + BitVec.ofNat 64 j2) (tb p j2) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl (by decide) (vat_pc hV1 rfl) (fun b => rws _ _ _)
    (fun b => by rw [BitVec.add_zero]; exact (tk b j2 hW.jle).1)
    (fun b => by rw [BitVec.add_zero]; exact (tk b j2 hW.jle).2) fun V2 hV2 r2 m2 => ?_
  -- cbz w9
  refine tcbz hz htl 0x2104 9#5 0x3c#64 (tb p j2) rfl (by decide) (by decide) (nlo_ok (by decide) (by decide))
    rfl hV2 (fun b => by rw [r2 b, rws]) fun V3 hV3 r3 m3 => ?_
  have hreg : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → (V3 b).regs.read i = (W b).regs.read i :=
    fun b i h8 h9 => by rw [r3 b, r2 b, rwn _ _ h9]; exact rwn _ _ h8
  have m78 : ∀ b, (V3 b).mem.read64 (vq p + BitVec.ofNat 64 0x78) = adl := fun b => by
    rw [m3 b, m2 b]; exact hW.m78 b
  have m68 : ∀ b, (V3 b).mem.read64 (vq p + BitVec.ofNat 64 0x68) = iol := fun b => by
    rw [m3 b, m2 b]; exact hW.m68 b
  by_cases h0 : tb p j2 = 0#8
  · -- NUL: mov w8, #1
    rw [if_pos h0] at hV3
    have hV3' := vat_pc hV3 (pc' := BitVec.ofNat 64 (0x1001000 + 0x2140)) rfl
    refine vastepR hz htl 0x2140 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0001#16 0)
      (fun b => (V3 b).regs.write 8#5 ((0x0001#16).zeroExtend 64)) (BitVec.ofNat 64 (0x1001000 + 0x2140) + 4#64)
      (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (nlo_ok (by decide) (by decide)) hV3' (fun b => by rw [exec_movz32 _ _ _ rfl, hV3'.pc b])
      (fun i hi => by
        by_cases e : i = 8#5
        · subst e; rw [rws, rws]
        · rw [rwn _ _ e, rwn _ _ e]; exact hV3'.xi.low.1 i hi)
      (fun hf => absurd trivial hf) (fun b => rwn _ _ (by decide)) fun hV4 => ?_
    refine tail_st hz htl 0x2144 (.gpr 8#5) false rfl rfl rfl (by decide) (by decide)
      (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
      (vat_pc hV4 rfl)
      (fun b => (rwn _ _ (by decide)).trans ((hreg b 20#5 (by decide) (by decide)).trans (hW.rg.x20 b)))
      (fun b => (rwn _ _ (by decide)).trans ((hreg b 22#5 (by decide) (by decide)).trans (hW.rg.x22 b)))
      (fun b => by
        simp only [CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true,
          if_false]
        rw [rws]; decide) fun V5 hV5 r5 m5 => ?_
    refine h false _ (vt_of hz hW (vat_pc hV5 rfl) (fun b i h1 h2 => ?_) (fun b => ?_)) (tail_nul hW.jle h0)
    · rw [r5 b]; exact (rwn _ _ (ne8 h1)).trans (hreg b i (ne8 h1) (ne9 h1))
    · rw [m5 b]; show _ = _; rw [m3 b, m2 b]
  · rw [if_neg h0] at hV3
    -- cmp w9, #0x3a; b.ne
    refine tcne hz htl 0x2108 9#5 0x03a#12 0x18#64 (tb p j2) 0x3a#8 rfl rfl (by decide) (by decide)
      (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) rfl (vat_pc hV3 rfl)
      (fun b => by rw [r3 b, r2 b, rws]) (b_ne3a _) fun V4 hV4 r4 m4 => ?_
    by_cases h1 : tb p j2 = 0x3a#8
    · rw [if_neg (fun h => h h1)] at hV4
      have l1 : j2 < (tokStr p).length := tb_lt_of_nz hW.jle (by rw [h1]; decide)
      -- ldrb w9, [x8, #1]
      refine tldb hz htl 0x2110 9#5 8#5 1#64 (tokAddr p + BitVec.ofNat 64 j2) (tb p (j2 + 1)) rfl (by decide)
        (by decide) (nlo_ok (by decide) (by decide)) rfl rfl (by decide) (vat_pc hV4 rfl)
        (fun b => by rw [r4 b, r3 b, r2 b, rwn _ _ (by decide)]; exact rws _ _ _)
        (fun b => by rw [m4 b, m3 b, m2 b, ad]; exact (tk b (j2 + 1) (by omega)).1)
        (fun b => by rw [m4 b, m3 b, m2 b, ad]; exact (tk b (j2 + 1) (by omega)).2) fun V5 hV5 r5 m5 => ?_
      -- cmp w9, #0x70; b.ne
      refine tcne hz htl 0x2114 9#5 0x070#12 0xc#64 (tb p (j2 + 1)) 0x70#8 rfl rfl (by decide) (by decide)
        (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) rfl (vat_pc hV5 rfl)
        (fun b => by rw [r5 b, rws]) (b_ne70 _) fun V6 hV6 r6 m6 => ?_
      by_cases h2 : tb p (j2 + 1) = 0x70#8
      · rw [if_neg (fun h => h h2)] at hV6
        have l2 : j2 + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (by rw [h2]; decide)
        -- ldrb w8, [x8, #2]
        refine tldb hz htl 0x211c 8#5 8#5 2#64 (tokAddr p + BitVec.ofNat 64 j2) (tb p (j2 + 2)) rfl (by decide)
          (by decide) (nlo_ok (by decide) (by decide)) rfl rfl (by decide) (vat_pc hV6 rfl)
          (fun b => by
            rw [r6 b, r5 b, rwn _ _ (by decide), r4 b, r3 b, r2 b, rwn _ _ (by decide)]; exact rws _ _ _)
          (fun b => by rw [m6 b, m5 b, m4 b, m3 b, m2 b, ad]; exact (tk b (j2 + 2) (by omega)).1)
          (fun b => by rw [m6 b, m5 b, m4 b, m3 b, m2 b, ad]; exact (tk b (j2 + 2) (by omega)).2)
          fun V7 hV7 r7 m7 => ?_
        -- cbz w8
        refine tcbz hz htl 0x2120 8#5 0x4b8#64 (tb p (j2 + 2)) rfl (by decide) (by decide)
          (nlo_ok (by decide) (by decide)) rfl hV7 (fun b => by rw [r7 b, rws]) fun V8 hV8 r8 m8 => ?_
        have hr8 : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → (V8 b).regs.read i = (W b).regs.read i :=
          fun b i h8 h9 => by
            rw [r8 b, r7 b, rwn _ _ h8, r6 b, r5 b, rwn _ _ h9, r4 b]; exact hreg b i h8 h9
        by_cases h3 : tb p (j2 + 2) = 0#8
        · -- ":p"
          rw [if_pos h3] at hV8
          refine tail_st hz htl 0x25d8 .xzr true rfl rfl rfl (by decide) (by decide)
            (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
            (vat_pc hV8 rfl)
            (fun b => (hr8 b 20#5 (by decide) (by decide)).trans (hW.rg.x20 b))
            (fun b => (hr8 b 22#5 (by decide) (by decide)).trans (hW.rg.x22 b))
            (fun b => rfl) fun V9 hV9 r9 m9 => ?_
          -- b 0x1003150
          refine vastepR hz htl 0x25e4 (.b 0xfffffffffffffb6c#64) (fun b => (V9 b).regs) 0x1003150#64
            (fun b => (V9 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
            (nlo_ok (by decide) (by decide)) (vat_pc hV9 rfl)
            (fun b => by rw [Q786.exec_b, hV9.pc b]; rfl)
            (fun i hi => hV9.xi.low.1 i hi) (fun hf => absurd trivial hf) (fun b => rfl) fun hV10 => ?_
          refine h true _ (vt_of hz hW hV10 (fun b i h1 h2 => ?_) (fun b => ?_)) (tail_p hW.jle h1 h2 h3)
          · show (V9 b).regs.read i = _
            rw [r9 b]; exact hr8 b i (ne8 h1) (ne9 h1)
          · show (V9 b).mem = _
            rw [m9 b, m8 b, m7 b, m6 b, m5 b, m4 b, m3 b, m2 b]
        · rw [if_neg h3] at hV8
          exact tail_fail hz (vat_pc hV8 rfl) (fun b => by rw [m8 b, m7 b, m6 b, m5 b, m4 b]; exact m78 b)
            (fun b => by rw [m8 b, m7 b, m6 b, m5 b, m4 b]; exact m68 b) hW.a0 hW.i0
      · rw [if_pos h2] at hV6
        exact tail_fail hz (vat_pc hV6 rfl) (fun b => by rw [m6 b, m5 b, m4 b]; exact m78 b)
          (fun b => by rw [m6 b, m5 b, m4 b]; exact m68 b) hW.a0 hW.i0
    · rw [if_pos h1] at hV4
      exact tail_fail hz (vat_pc hV4 rfl) (fun b => by rw [m4 b]; exact m78 b)
        (fun b => by rw [m4 b]; exact m68 b) hW.a0 hW.i0

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS1
/-!
# q850 Task B (vr_sec): `VAt` rebuilt from a later state, `VR` across `OPENSSL_malloc`

* `VFr p a`: the frame bytes `VAt` reads (`[vq, vq + 0xf0)` and `main`'s slot at `vq + 0x160`);
  `vfr_facts`: they are `others`, off the image, off `p.L`, at or above `vq`.
* `vat_of` (GENERIC): `VAt` at a later pair `V` from `VAt` at `U`, given `XI`, `pc`, `VR`, `x29`
  and the frame bytes `VFr` of `U`.
* `vr_mal` (GENERIC): `VR` across `OPENSSL_malloc` (`MalPost`), the block appended to `Lx`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vfr_facts (hz : VEnv k H E C env p s Y kind vs j) {a : BitVec 64} (h : VFr p a) :
    env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ (vq p).toNat ≤ a.toNat := by
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  obtain ⟨hLo, hSc, -, -⟩ := lfv hz
  obtain ⟨c, hc, rfl⟩ := h
  have hn : (vq p + BitVec.ofNat 64 c).toNat = (vq p).toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [mainFrameSize, drvStackNeed] at *
    omega
  rcases hc with hc | hc
  · have hs : DrvScratch p (vq p + BitVec.ofNat 64 c) := by
      have := scr_vq (p := p) hlo c 0 (by omega); simpa using this
    exact ⟨(hSc _ hs).1, (hSc _ hs).2, fun hl => (hLo _ hl).1 (hSc _ hs).1, by omega⟩
  · have hsl : slot p (vq p + BitVec.ofNat 64 c) := by
      unfold slot InRange
      rw [hn, BitVec.toNat_add, hq]
      simp only [BitVec.toNat_ofNat, mainFrameSize, drvStackNeed] at *
      omega
    rcases lp_facts hz (Lx := []) (ca := 0) (cn := 0) (Or.inr (Or.inr hsl)) with h1 | ⟨e, he, -⟩
    · exact ⟨h1.1, h1.2.1, h1.2.2.1, by omega⟩
    · simp at he

/-- **`VAt` at a later pair** from `VAt` at `U`. -/
theorem vat_of {si : Nat} {S S' : Secrets} {pc pc' : BitVec 64} {Lx Lx' O' O'' : Live}
    {Q' Q'' : List (BitVec 32)} {bb nn tt c bb' nn' tt' c' : Nat} {U V : Bool → State}
    (hU : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c U)
    (hX : XI S' V) (hpc : ∀ b, (V b).pc = pc')
    (hr : ∀ b, VR H E C env p si (s b) (Y b) Lx' O'' Q'' bb' nn' tt' c' (V b))
    (h29 : ∀ b, (V b).regs.read 29#5 = (U b).regs.read 29#5)
    (hfr : ∀ b a, VFr p a → (V b).mem.read8 a = (U b).mem.read8 a) :
    VAt H E C env p si kind s Y S' pc' Lx' O'' Q'' bb' nn' tt' c' V := by
  have h64 : ∀ b c, c + 8 ≤ 0xf0 ∨ (0x160 ≤ c ∧ c + 8 ≤ 0x168) →
      (V b).mem.read64 (vq p + BitVec.ofNat 64 c) = (U b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
    fun b c hc => read64_congr (P := VFr p) (fun a ha => hfr b a ha) _ (fun i hi =>
      ⟨c + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
  refine ⟨hX, hpc, hr, vsaved_frame hU.sv fun b c h1 h2 => h64 b c (Or.inl h2), fun b => ?_,
    fun b => ?_, fun b => (h29 b).trans (hU.x29 b)⟩
  · rw [sp70_vq, h64 b 0x160 (Or.inr ⟨by omega, by omega⟩), ← sp70_vq]; exact hU.slotv b
  · rw [← hU.kindm b]
    exact read32_congr (P := VFr p) (fun a ha => hfr b a ha) _ (fun i hi =>
      ⟨68 + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)

/-- **`VR` across `OPENSSL_malloc`**. -/
theorem vr_mal (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c req obl : Nat} {w v : State} {u : BitVec 64}
    (hr : VR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c w)
    (hp : Q850.Seal.MalPost H env (p.L ++ Lx) p.R bb nn tt p.stackLo req obl w u v) :
    VR H E C env p si (s b) (Y b) (Lx ++ [(u - 8#64, req + 8)]) p.O Q'
      (bb - mallocPhysCost (req + 8)) (nn - mapCountCost (req + 8)) (tt - mapByteCost (req + 8)) c v := by
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hsp : ∀ a, stackBelow p.stackLo w.sp a → DrvScratch p a := fun a h => by
    rw [hr.sp] at h; exact scr_belowV hz h
  have nL : ∀ a, InLive p.L a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w (fun _ => False) a :=
    fun a ha h => by
      rcases h with h | h | h | h | h
      · exact h.1 (Q850.Seal.inLive_l ha)
      · exact (hLo a ha).2 (heapStatic_image h)
      · exact (hLo a ha).1 (hSc a (hsp a h)).1
      · exact (hLo a ha).2 (errno_image h)
      · exact h
  have nE : ∀ a, ErrStatic a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w (fun _ => False) a :=
    fun a ha h => by
      have hi := errStatic_image ha
      rcases h with h | h | h | h | h
      · exact h.2.2 hi
      · exact (Q850.Seal.errS_facts ha).1 h
      · exact (hSc a (hsp a h)).2 hi
      · exact (Q850.Seal.errS_facts ha).2 h
      · exact h
  have hkp : ∀ a, ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w (fun _ => False) a →
      v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a ∧ v.mem.read8 a = w.mem.read8 a :=
    fun a ha => hp.mf a ha
  have hfs : v.os.fs = w.os.fs := hp.os.2.1
  refine ⟨hp.sp.trans hr.sp, ?_, ?_, ?_, ?_, ?_, envKept_trans hr.ek hp.ek, fun x hx c h => ?_,
    by rw [hfs]; exact hr.stdin, by rw [hfs]; exact hr.entries, fun fd h => by rw [hfs]; exact hr.fds fd h,
    by rw [hfs]; exact hr.fd0, hr.cle, ⟨hp.os.1.trans hr.osk.1, hp.os.2.2.2.1.trans hr.osk.2.1,
      hp.os.2.2.2.2.1.trans hr.osk.2.2.1, hp.os.2.2.2.2.2.1.trans hr.osk.2.2.2.1,
      hp.os.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · rw [← List.append_assoc]; exact hp.inv
  · refine hz.hE.frame env p.O Q' w v hr.einv ⟨fun a ha => ?_, hp.ek.1⟩
    rcases ha with ha | ha
    · exact hkp a (nE a ha)
    · exact hkp a (nL a (hO' a ha))
  · intro e he a ha
    rcases List.mem_append.1 he with he | he
    · exact hr.lx e he a ha
    · rw [List.mem_singleton] at he; subst he
      obtain ⟨-, h1, h2, h3⟩ := hp.fresh.2.2.2.2 a ha
      exact ⟨fun h => h1 (Q850.Seal.inLive_l h), h2, h3⟩
  · refine memFrame_mono (memFrame_trans hr.mf hp.mf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases h with h | h | h | h | h
      · exact Or.inl ⟨fun h' => h.1 (Q850.Seal.inLive_l h'), h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (hsp a h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact h.elim
  · intro a ha
    have h1 := hr.pk a ha
    rcases ha with ha | ha | ha
    · have h2 := hp.pk a (Or.inl ha)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.ek.2.1 a ha
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.pk a (Or.inr (Q850.Seal.inLive_l ha))
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · exact hz.hC.frame env x.q c w v (hr.ck x hx c h) fun a ha => hkp a (nL a (hCx x hx a ha))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS2
/-!
# q850 Task B (vr_sec): `OPENSSL_malloc` under `VAt` (`vat_mal`)

* `vhooks`: the allocator hooks at any body state.
* `vat_mal` (GENERIC): `bl OPENSSL_malloc` at offset `obl` with `x0 = max m 1` under `VAt` with secrets
  `addMem drvSec M` (`M` inside the body's blocks): the continuation gets `VAt` at `obl + 4` with
  `blk u m` appended and its credits spent, `x0 = u`, `x19`-`x29` kept, the body's blocks' bytes
  kept, the size prefix, and `u`'s bounds.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vhooks (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx O' Q' bb nn tt c w) : OsslHooksOff w := by
  intro x hx
  have hdk := (tokEntry_drvMem hz.he b).2.2.2.2.2.2.1 x hx
  have hk : KeptImg x := kept_in _ _ (by decide) x hx
  have hp := (vfr hz hr).2.1 x (Or.inr (Or.inl hk.1))
  exact ⟨isReadable_of_pv hp.1 hp.2 hdk.1, (vglob hz hr x hk).trans hdk.2⟩

/-- **`OPENSSL_malloc(max m 1)` under `VAt`**. -/
theorem vat_mal (hz : VEnv k H E C env p s Y kind vs j) {M : BitVec 64 → Prop} {Lx : Live}
    (hM : ∀ a, M a → InLive Lx a ∧ ¬ InImage a)
    {St : Bool → State → Prop} {Q : (Bool → State) → Prop} (htl : TokLike St)
    {obl : Nat} {offm : BitVec 64} (hm : Q850.Seal.MalCode obl offm)
    {Q' : List (BitVec 32)} {bb nn tt c m : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) M)
      (BitVec.ofNat 64 (0x1001000 + obl)) Lx p.O Q' bb nn tt c W)
    (h0 : ∀ b, (W b).regs.read 0#5 = BitVec.ofNat 64 (max m 1)) (hm60 : m < 2 ^ 60)
    (hcred : mallocPhysCost (max m 1 + 8) ≤ bb ∧ mapCountCost (max m 1 + 8) ≤ nn ∧
      mapByteCost (max m 1 + 8) ≤ tt ∧ max m 1 + 8 ≤ p.R)
    (h : ∀ (u : BitVec 64) (U : Bool → State),
      VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) M)
        (BitVec.ofNat 64 (0x1001000 + (obl + 4))) (Lx ++ [Q850.Seal.blk u m]) p.O Q'
        (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
        (tt - mapByteCost (max m 1 + 8)) c U →
      (∀ b, (U b).regs.read 0#5 = u ∧
        (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i) ∧
        (∀ a, InLive Lx a ∨ VFr p a → (U b).mem.read8 a = (W b).mem.read8 a) ∧
        readLe (U b).mem (u - 8#64) 8 = max m 1) →
      8 ≤ u.toNat → u.toNat + m ≤ 2 ^ 48 → (u - 8#64).toNat = u.toNat - 8 →
      TReach k St U Q) :
    TReach k St W Q := by
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hal0 := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hal := vq_al hal0 hsp0
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  refine Q850.Seal.mal_call hz.hH hz.hO htl hcl hm hW.xi hW.pc (fun b => (hW.r b).sp) hal
    (by rw [hq]; simp only [osslStackNeed, heapStackNeed, drvStackNeed] at *; omega)
    (by rw [hq]; simp only [mainFrameSize] at *; omega) h0
    (fun b => (hW.r b).inv) (fun a ha => ?_)
    (fun b a ha => ⟨(lr_rw hz (lr_of_vr (hW.r b)) (scr_belowV hz ha)).1,
      (lr_rw hz (lr_of_vr (hW.r b)) (scr_belowV hz ha)).2, (hSc a (scr_belowV hz ha)).1⟩)
    (fun a ha => Or.inl (Or.inr (scr_belowV hz ha)))
    (fun b => vhooks hz (lr_of_vr (hW.r b))) (fun a ha hs => ?_)
    ⟨by omega, hcred.2.2.2, hcred.1, hcred.2.1, hcred.2.2.1⟩ ?_
  · rcases ha with (⟨x, hx, hq'⟩ | h) | h
    · exact Or.inl (Q850.Seal.inLive_l (hCx x hx a hq'))
    · exact Or.inr (hSc a h).1
    · exact Or.inl (Q850.Seal.inLive_r (hM a h).1)
  · have hi := hooks_image ha
    rcases hs with (⟨x, hx, hq'⟩ | h) | h
    · exact (hLo a (hCx x hx a hq')).2 hi
    · exact (hSc a h).2 hi
    · exact (hM a h).2 hi
  intro u U hXU hu0 hpost
  have hfr := (hpost false).fresh
  obtain ⟨hu8, hun, hue⟩ := Q850.Seal.u_bnd hfr.1 hfr.2.2.2.1
  have hU : ∀ b, VR H E C env p (vs.getD 0 0) (s b) (Y b) (Lx ++ [Q850.Seal.blk u m]) p.O Q'
      (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
      (tt - mapByteCost (max m 1 + 8)) c (U b) := fun b =>
    vr_mal hz (hW.r b) (hpost b)
  -- what the call leaves alone
  have hkeep : ∀ b a, (InLive Lx a ∨ VFr p a) → (U b).mem.read8 a = (W b).mem.read8 a := by
    intro b a ha
    have hr := hW.r b
    refine ((hpost b).mf a fun h => ?_).2.2
    have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a :=
      fun a ⟨e, he, ha⟩ => ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
    rcases ha with ha | ha
    · obtain ⟨h1, h2, h3⟩ := hLx a ha
      rcases h with h | h | h | h | h
      · exact h.1 (Q850.Seal.inLive_r ha)
      · exact h2 (heapStatic_image h)
      · rw [hr.sp] at h; exact h1 (hSc a (scr_belowV hz h)).1
      · exact h2 (errno_image h)
      · exact h
    · obtain ⟨h1, h2, h3, h4⟩ := vfr_facts hz ha
      rcases h with h | h | h | h | h
      · exact h.2.1 h1
      · exact h2 (heapStatic_image h)
      · rw [hr.sp] at h; unfold stackBelow at h; omega
      · exact h2 (errno_image h)
      · exact h
  refine h u U (vat_of hW hXU (fun b => (hpost b).pc) hU
    (fun b => (hpost b).keep 29#5 (by decide) (by decide)) (fun b a ha => hkeep b a (Or.inr ha)))
    (fun b => ⟨(hpost b).x0, fun i h1 h2 => (hpost b).keep i h1 h2, fun a ha => hkeep b a ha,
      (hpost b).pre⟩) hu8 hun hue

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS3
/-!
# q850 Task B (vr_sec): a generic read loop with any `cbz` target and no `b` after it (`vrd_loop`)

As `Q850.Seal.rd_loop`, but the head's `cbz xR` goes to `o + offZ` (the ad loop of `do_vec` jumps
back to its store block) and the short exit is the fall-through at `o + 0x24` itself.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- One iteration from the head with `d < n` read: back to the head with `d + r` (`r > 0`), or the
short exit `b E` with standard input exhausted. -/
theorem vrd_iter (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : VRLCode o rC rR offZ offbl)
    {u sp0 lo : BitVec 64} {n off d : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdinAt w (off + d) ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a))
    (hJrd : ∀ d r b (w v : State), J d b w → d < n → r ≤ n - d →
      RdEff lo sp0 (u + BitVec.ofNat 64 d) (off + d) r w v → J (d + r) b v)
    {W : Bool → State} (hX : XI (addMem S (InRange u d)) W) (hW : RLHead o rC rR u sp0 n d J W)
    (hd : d < n)
    (hnext : ∀ r (W' : Bool → State), 0 < r → d + r ≤ n → XI (addMem S (InRange u (d + r))) W' →
      RLHead o rC rR u sp0 n (d + r) J W' → TReach k St W' Q)
    (hshort : ∀ V : Bool → State, XI (addMem S (InRange u d)) V →
      (∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + (o + 0x24))) → (∀ b, (V b).sp = sp0) →
      (∀ b, J d b (V b)) → (∀ b, (V b).os.fs.stdin.length ≤ off + d) → TReach k St V Q) :
    TReach k St W Q := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, hbl, hra, hrne, hlo', hhi, h4, c31, r31, hcr,
    ⟨c0, c1, c2, c30⟩, ⟨r0, r1, r2, r30⟩, hcb, hrb⟩ := hc
  let Sd := addMem S (InRange u d)
  have pW : ∀ i : BitVec 5, ¬ Sd.regs i → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hX.low.1 i hi
  have hnd : n - d ≠ 0 := by omega
  have hR0 : ∀ b, (W b).regs.read rR ≠ 0#64 := fun b => by
    rw [hW.xr b]; intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  -- cbz xR (not taken)
  refine xstepR' htl o (.cbz .W64 false (.gpr rR) offZ) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0) hlo' (by omega); simpa using this) hX hW.pc
    (fun b => by rw [exec_cbz64 _ _ _ r31, if_neg (hR0 b), hW.pc b, pcA]) pW ?_
  intro hX1
  -- mov w0, wzr
  let R1 : Bool → RegFile := fun b => (W b).regs.write 0#5 0#64
  have pR1 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => 0#64) (fun _ => rfl)
  refine xstepR' htl (o + 4) (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (o + 8))) d1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 4) hlo' (by omega); simpa using this) hX1 (fun _ => rfl)
    (fun b => by rw [Q786.exec_movwzr _ _ rfl, pcA, Nat.add_assoc]) pR1 ?_
  intro hX2
  -- mov x1, xC
  have hR1c : ∀ b, (R1 b).read rC = u + BitVec.ofNat 64 d := fun b => by
    show ((W b).regs.write 0#5 0#64).read rC = _
    rw [rd_write, if_neg c0, hW.xc b]
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 ((R1 b).read rC)
  have pR2 := pubw (R := R1) pR1 1#5 (fun b => (R1 b).read rC) (fun _ => by rw [hR1c, hR1c])
  refine xstepR' htl (o + 8) (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (o + 0xc))) d2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 8) hlo' (by omega); simpa using this) hX2 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl c31, pcA, Nat.add_assoc]) pR2 ?_
  intro hX3
  -- mov x2, xR
  have hR2r : ∀ b, (R2 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    show (((W b).regs.write 0#5 0#64).write 1#5 _).read rR = _
    rw [rd_write, if_neg r1, rd_write, if_neg r0, hW.xr b]
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 ((R2 b).read rR)
  have pR3 := pubw (R := R2) pR2 2#5 (fun b => (R2 b).read rR) (fun _ => by rw [hR2r, hR2r])
  refine xstepR' htl (o + 0xc) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (o + 0x10))) d3 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0xc) hlo' (by omega); simpa using this) hX3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl r31, pcA, Nat.add_assoc]) pR3 ?_
  intro hX4
  -- bl read
  let ra : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (o + 0x14))
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 ra
  have pR4 := pubw (R := R3) pR3 30#5 (fun _ => ra) (fun _ => rfl)
  refine xstepR' htl (o + 0x10) (.bl offbl) R4 readAddr d4 (by omega) (by omega) (by simp)
    rfl (fun _ _ => rfl) (by have := nlA (o := o) (j := 0x10) hlo' (by omega); simpa using this)
    hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [pcA, Nat.add_assoc, hbl]) pR4 ?_
  intro hX5
  have hx0 : ∀ b, (R4 b).read 0#5 = 0#64 := fun b => by
    simp +decide only [R4, R3, R2, R1, rd_write, if_false, if_true, ↓reduceIte]
  have hx1 : ∀ b, (R4 b).read 1#5 = u + BitVec.ofNat 64 d := fun b => by
    have := hR1c b
    simp +decide only [R4, R3, R2, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hx2 : ∀ b, (R4 b).read 2#5 = BitVec.ofNat 64 (n - d) := fun b => by
    have := hR2r b
    simp +decide only [R4, R3, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hxr : ∀ b (i : BitVec 5), ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) →
      (R4 b).read i = (W b).regs.read i := by
    intro b i hi
    simp only [R4, R3, R2, R1, rd_write]
    simp only [show ¬ i = 30#5 from fun e => hi (Or.inr (Or.inr (Or.inr e))),
      show ¬ i = 2#5 from fun e => hi (Or.inr (Or.inr (Or.inl e))),
      show ¬ i = 1#5 from fun e => hi (Or.inr (Or.inl e)),
      show ¬ i = 0#5 from fun e => hi (Or.inl e), if_false]
  have hJX : ∀ b, J d b { W b with regs := R4 b, pc := readAddr, pstate := (W b).pstate } :=
    fun b => hJreg d b (W b) (R4 b) readAddr (W b).pstate (hW.j b) (fun i h1 h2 _ _ => hxr b i (by
      rintro (rfl | rfl | rfl | rfl) <;> simp at h1 h2))
  have hpre := fun b => hJpre d b _ (hJX b) hd
  have hud : (u + BitVec.ofNat 64 d).toNat = u.toNat + d := Q786.toNat_add_ofNat _ _ (by omega)
  refine rd_call hio htl (afterClosed_addMem hcl _) hX5 lo sp0 (u + BitVec.ofNat 64 d) (n - d)
    (off + d) ra hra hrne (fun _ => rfl) (fun b => hW.sp b) hal hlo h48 hx0 hx1 hx2 (fun b => rws _ _ _)
    (fun b a ha => (hpre b).2.1 a ha) (fun a ha => Or.inl (hstkS a ha))
    (fun b a ha => (hpre b).2.2 a ha) (by rw [hud]; omega) (fun b => (hpre b).1) ?_
  intro r U hr hrle hXU hU hUpc
  have hr63 : r < 2 ^ 63 := by rw [hr]; simp only [readCount, maxRwCount]; omega
  have hJU : ∀ b, J (d + r) b (U b) := fun b => hJrd d r b _ (U b) (hJX b) hd hrle (hU b)
  have hXU' : XI (addMem S (InRange u (d + r))) U := xi_mono hXU (addMem_merge hun (by omega))
  let Sr := addMem S (InRange u (d + r))
  have pU : ∀ i : BitVec 5, ¬ Sr.regs i → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU'.low.1 i hi
  have hUx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 r := fun b => (hU b).x0
  have hUc : ∀ b, (U b).regs.read rC = u + BitVec.ofNat 64 d := fun b => by
    rw [(hU b).keep rC hcb.1 hcb.2]
    show (R4 b).read rC = _
    rw [hxr b rC (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xc b
  have hUr : ∀ b, (U b).regs.read rR = BitVec.ofNat 64 (n - d) := fun b => by
    rw [(hU b).keep rR hrb.1 hrb.2]
    show (R4 b).read rR = _
    rw [hxr b rR (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xr b
  -- cmp x0, #0
  let P1 : PState := cmp64 (BitVec.ofNat 64 r) 0#64
  refine xstepR htl (o + 0x14) (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (U b).regs)
    sp0 (BitVec.ofNat 64 (0x1001000 + (o + 0x18))) (fun _ => P1) d5 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by have := nlA (o := o) (j := 0x14) hlo' (by omega); simpa using this) hXU' hUpc
    (fun b => by rw [exec_cmpi0 _ _ rfl, hUx0 b, hUpc b, ← (hU b).sp, pcA, Nat.add_assoc]) pU
    (fun _ => rfl) ?_
  intro hY1
  -- add xC, xC, x0
  let R6 : Bool → RegFile := fun b => (U b).regs.write rC ((U b).regs.read rC + (U b).regs.read 0#5)
  have pR6 := pubw (R := fun b => (U b).regs) pU rC
    (fun b => (U b).regs.read rC + (U b).regs.read 0#5) (fun _ => by rw [hUc, hUc, hUx0, hUx0])
  refine xstepR' htl (o + 0x18) (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (o + 0x1c))) d6 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x18) hlo' (by omega); simpa using this) hY1 (fun _ => rfl)
    (fun b => by rw [exec_addr _ _ _ _ c31 c31 rfl, pcA, Nat.add_assoc]) pR6 ?_
  intro hY2
  -- sub xR, xR, x0
  have h6r : ∀ b, (R6 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm hcr)]; exact hUr b
  have h60 : ∀ b, (R6 b).read 0#5 = BitVec.ofNat 64 r := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm c0)]; exact hUx0 b
  let R7 : Bool → RegFile := fun b => (R6 b).write rR ((R6 b).read rR - (R6 b).read 0#5)
  have pR7 := pubw (R := R6) pR6 rR (fun b => (R6 b).read rR - (R6 b).read 0#5)
    (fun _ => by rw [h6r, h6r, h60, h60])
  refine xstepR' htl (o + 0x1c) (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (o + 0x20))) d7 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x1c) hlo' (by omega); simpa using this) hY2 (fun _ => rfl)
    (fun b => by rw [exec_subr _ _ _ _ r31 r31 rfl, pcA, Nat.add_assoc]) pR7 ?_
  intro hY3
  have h7c : ∀ b, (R7 b).read rC = u + BitVec.ofNat 64 (d + r) := fun b => by
    simp only [R7, R6]; rw [rwn _ _ hcr, rws, hUc b, hUx0 b, BitVec.add_assoc, BitVec.ofNat_add]
  have h7r : ∀ b, (R7 b).read rR = BitVec.ofNat 64 (n - (d + r)) := fun b => by
    simp only [R7]; rw [rws, h6r b, h60 b, ofNat_sub_ofNat _ _ hrle (by omega), Nat.sub_sub]
  have h7k : ∀ b (i : BitVec 5), i ≠ rC → i ≠ rR → (R7 b).read i = (U b).regs.read i := fun b i h1 h2 => by
    simp only [R7, R6]; rw [rwn _ _ h2, rwn _ _ h1]
  have hJ7 : ∀ b (pc' : BitVec 64), J (d + r) b { U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } :=
    fun b pc' => by
      have e : ({ U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } : State) =
          { U b with regs := R7 b, pc := pc', pstate := P1 } := by rw [← (hU b).sp]
      rw [e]; exact hJreg (d + r) b (U b) (R7 b) pc' P1 (hJU b) (fun i _ _ h1 h2 => h7k b i h1 h2)
  -- b.gt
  have hc : ConditionHolds .GT P1 = decide (0 < r) := by
    rw [cond_gt0 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega)]
  by_cases hr0 : 0 < r
  · refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7 (BitVec.ofNat 64 (0x1001000 + o))
      d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0x20) hlo' (by omega); simpa using this) hY3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hc, decide_eq_true hr0, if_pos rfl, pc_back o (by omega)]) pR7 ?_
    intro hY4
    exact hnext r _ hr0 (by omega) hY4 ⟨fun _ => rfl, fun _ => rfl, h7c, h7r, fun b => hJ7 b _⟩
  · have hr00 : r = 0 := by omega
    refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7
      (BitVec.ofNat 64 (0x1001000 + (o + 0x24)))
      d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0x20) hlo' (by omega); simpa using this) hY3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hc, decide_eq_false hr0]
        simp only [Bool.false_eq_true, if_false]
        rw [pcA, Nat.add_assoc]) pR7 ?_
    intro hY4
    subst hr00
    refine hshort _ (xi_mono hY4 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => by simpa using ha⟩) (fun _ => rfl) (fun _ => rfl)
      (fun b => by have := hJ7 b (BitVec.ofNat 64 (0x1001000 + (o + 0x24))); simpa using this)
      (fun b => ?_)
    have hlenW : (W false).os.fs.stdin.length = (W true).os.fs.stdin.length :=
      hX.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hr' : 0 = readCount (W false).os.fs.stdin (off + d) (n - d) := hr
    have hl0 : (W false).os.fs.stdin.length ≤ off + d := by
      simp only [readCount, maxRwCount] at hr'; omega
    have hsd : ((U b).os.fs.stdin) = (W b).os.fs.stdin := by
      obtain ⟨e, -, hos⟩ := (hU b).os
      rw [hos]; rfl
    show (U b).os.fs.stdin.length ≤ off + d
    rw [hsd]
    cases b
    · exact hl0
    · rw [← hlenW]; exact hl0

/-- The whole loop from its head with `d ≤ n` read: to `o + 0x28` with all `n` bytes read, or the
short exit `b E` (`d' < n` read, standard input exhausted). -/
theorem vrd_loop (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : VRLCode o rC rR offZ offbl)
    {u sp0 lo : BitVec 64} {n off : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdinAt w (off + d) ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a))
    (hJrd : ∀ d r b (w v : State), J d b w → d < n → r ≤ n - d →
      RdEff lo sp0 (u + BitVec.ofNat 64 d) (off + d) r w v → J (d + r) b v)
    (hdone : ∀ W : Bool → State, XI (addMem S (InRange u n)) W →
      (∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o) + offZ) → (∀ b, (W b).sp = sp0) →
      (∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 n) → (∀ b, J n b (W b)) → TReach k St W Q)
    (hshort : ∀ (d : Nat) (V : Bool → State), d < n → XI (addMem S (InRange u d)) V →
      (∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + (o + 0x24))) → (∀ b, (V b).sp = sp0) →
      (∀ b, J d b (V b)) → (∀ b, (V b).os.fs.stdin.length ≤ off + d) → TReach k St V Q) :
    ∀ d (W : Bool → State), d ≤ n → XI (addMem S (InRange u d)) W →
      RLHead o rC rR u sp0 n d J W → TReach k St W Q := by
  suffices H : ∀ m d (W : Bool → State), n - d ≤ m → d ≤ n → XI (addMem S (InRange u d)) W →
      RLHead o rC rR u sp0 n d J W → TReach k St W Q from
    fun d W hd hX hW => H (n - d) d W (Nat.le_refl _) hd hX hW
  intro m
  induction m with
  | zero =>
    intro d W hm hd hX hW
    have e : d = n := by omega
    subst e
    -- cbz xR (taken)
    obtain ⟨d0, -, -, -, -, -, -, -, -, -, -, -, hlo', hhi, h4, -, r31, -, -, -, -, -⟩ := hc
    refine xstepR' htl o (.cbz .W64 false (.gpr rR) offZ) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + o) + offZ) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0) hlo' (by omega); simpa using this) hX hW.pc
      (fun b => by rw [exec_cbz64 _ _ _ r31, if_pos (by rw [hW.xr b]; simp), hW.pc b]) hX.low.1 ?_
    intro hX1
    exact hdone _ hX1 (fun _ => rfl) (fun b => hW.sp b) (fun b => hW.xc b)
      (fun b => hJreg d b (W b) (W b).regs _ (W b).pstate (hW.j b) (fun _ _ _ _ _ => rfl))
  | succ m ih =>
    intro d W hm hd hX hW
    rcases Nat.lt_or_ge d n with hdn | hdn
    · exact vrd_iter hio htl hcl hc hal hlo h48 hstkS hun hJreg hJpre hJrd hX hW hdn
        (fun r W' hr hdr hX' hW' => ih (d + r) W' (by omega) hdr hX' hW')
        (fun V hXV hpc hsp hJ hst => hshort d V hdn hXV hpc hsp hJ hst)
    · exact ih d W (by omega) hd hX hW

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS4
/-!
# q850 Task B (vr_sec): the read loop under `VAt` (`vat_rd`)

* `lr_step` (GENERIC): `LR` across a step changing memory in scratch / the body's blocks, the
  operating system's file state only by standard input's offset.
* `vr_regs`, `vr_stdin`.
* `vat_rd` (GENERIC): `vrd_loop` from `VAt` at the loop head (`rC = u`, `rR = n`, the buffer
  inside the body's blocks) to `VAt` at `o + offZ` with the `n` bytes read and secret, or the short
  exit at `o + 0x24`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- GENERIC: `LR` across a step writing scratch or the body's blocks and moving standard input. -/
theorem lr_step (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c c' : Nat} {w w' : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive p.L a)
    {F : BitVec 64 → Prop} (hF : ∀ a, F a → DrvScratch p a ∨ InLive Lx a)
    (hmf : MemFrame F w w')
    (hpv : ∀ a, w'.mem.perm a = w.mem.perm a ∧ w'.mem.vmMeta a = w.mem.vmMeta a)
    (htp : w'.tpidrEl0 = w.tpidrEl0)
    (hos : w'.os.brk = w.os.brk ∧ w'.os.brkStart = w.os.brkStart ∧
      w'.os.physMemAvail = w.os.physMemAvail ∧ w'.os.sigActions = w.os.sigActions ∧
      w'.os.sigAltStack = w.os.sigAltStack ∧ w'.os.sigMask = w.os.sigMask ∧
      w'.os.sigPending = w.os.sigPending)
    (hfs : w'.os.fs.stdin = w.os.fs.stdin ∧ w'.os.fs.entries = w.os.fs.entries ∧
      ∀ fd, fd ≠ 0#64 → w'.os.fs.fds fd = w.os.fs.fds fd)
    (hfd0 : ∃ e, (Y b).os.fs.fds 0#64 = some e ∧
      w'.os.fs.fds 0#64 = some { e with offset := p.pos + c' })
    (hcle : p.pos + c' ≤ (Y b).os.fs.stdin.length) :
    LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c' w' := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hFo : ∀ a, F a → ¬ InImage a := fun a ha => by
    rcases hF a ha with h | h
    · exact (hSc a h).2
    · exact (hLx a h).2.1
  have hkeep : ∀ a, ¬ F a → w'.mem.read8 a = w.mem.read8 a := fun a ha => (hmf a ha).2.2
  refine ⟨?_, ?_, hr.lx, ?_, fun a ha => ⟨(hpv a).1.trans (hr.pk a ha).1,
    (hpv a).2.trans (hr.pk a ha).2⟩, ⟨htp.trans hr.ek.1, fun a ha => ⟨(hpv a).1.trans (hr.ek.2.1 a ha).1,
    (hpv a).2.trans (hr.ek.2.1 a ha).2⟩, fun a ha => (hkeep a (fun hf => hFo a hf (frozen_image ha))).trans
    (hr.ek.2.2 a ha)⟩, fun x hx c h => ?_, hfs.1.trans hr.stdin, hfs.2.1.trans hr.entries,
    fun fd h => (hfs.2.2 fd h).trans (hr.fds fd h), hfd0, hcle,
    ⟨hos.2.1.trans hr.osk.1, hos.2.2.2.1.trans hr.osk.2.1, hos.2.2.2.2.1.trans hr.osk.2.2.1,
      hos.2.2.2.2.2.1.trans hr.osk.2.2.2.1, hos.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · refine hz.hH.frame env _ _ _ _ _ w w' hr.inv ⟨hpv, fun a hL ho _ => hkeep a (fun ha => ?_),
      hos.1, hos.2.1, hos.2.2.1, htp⟩
    rcases hF a ha with h | h
    · exact ho (hSc a h).1
    · exact hL (Q850.Seal.inLive_r h)
  · refine hz.hE.frame env O' Q' w w' hr.einv ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hkeep a (fun hf => ?_)⟩, htp⟩
    rcases ha with ha | ha
    · exact hFo a hf (errStatic_image ha)
    · rcases hF a hf with h | h
      · exact (hLo a (hO' a ha)).1 (hSc a h).1
      · exact (hLx a h).2.2 (hO' a ha)
  · refine memFrame_mono (memFrame_trans hr.mf hmf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hF a h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨(hLx a h).2.2, (hLx a h).1, (hLx a h).2.1⟩
  · refine hz.hC.frame env x.q c w w' (hr.ck x hx c h) fun a ha => ⟨(hpv a).1, (hpv a).2,
      hkeep a fun hf => ?_⟩
    rcases hF a hf with h | h
    · exact (hLo a (hCx x hx a ha)).1 (hSc a h).1
    · exact (hLx a h).2.2 (hCx x hx a ha)

/-- `VR` across a register / pc / flags change. -/
theorem vr_regs (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : VR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c w) (R : RegFile) (pc : BitVec 64)
    (ps : PState) :
    VR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c { w with regs := R, pc := pc, pstate := ps } :=
  vr_of_lr (lr_mem hz (lr_of_vr hr) (lfv hz).2.2.2 (F := fun _ => False) (fun _ h => h.elim)
    (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl rfl) hr.sp

/-- Standard input at a body state, `c` bytes on. -/
theorem vr_stdin (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) : StdinAt w (p.pos + c) := by
  obtain ⟨e, h1, h2⟩ := hr.fd0
  obtain ⟨e', h1', h2', h3', -⟩ := (tokEntry_drvMem hz.he b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hz.hF.w.os b, h1'] at h1
  cases h1
  exact ⟨_, h2, h2', h3', rfl⟩

/-- **The read loop under `VAt`**. -/
theorem vat_rd (hz : VEnv k H E C env p s Y kind vs j) {M : BitVec 64 → Prop} {Lx : Live}
    (hM : ∀ a, M a → InLive Lx a ∧ ¬ InImage a)
    {St : Bool → State → Prop} {Q : (Bool → State) → Prop} (htl : TokLike St)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : VRLCode o rC rR offZ offbl)
    (h29 : rC ≠ 29#5 ∧ rR ≠ 29#5)
    {Q' : List (BitVec 32)} {bb nn tt c n : Nat} {u : BitVec 64} (hun : u.toNat + n ≤ 2 ^ 48)
    (hbl : ∀ a, InRange u n a → InLive Lx a) {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) M)
      (BitVec.ofNat 64 (0x1001000 + o)) Lx p.O Q' bb nn tt c W)
    (hxc : ∀ b, (W b).regs.read rC = u) (hxr : ∀ b, (W b).regs.read rR = BitVec.ofNat 64 n)
    (hdone : ∀ V, VAt H E C env p (vs.getD 0 0) kind s Y
        (addMem (drvSec p false) (fun a => M a ∨ InRange u n a)) (BitVec.ofNat 64 (0x1001000 + o) + offZ)
        Lx p.O Q' bb nn tt (c + n) V →
      (∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR →
          (V b).regs.read i = (W b).regs.read i) ∧
        (V b).regs.read rC = u + BitVec.ofNat 64 n ∧
        (∀ a, ¬ InRange u n a → ¬ stackBelow p.stackLo (vq p) a → (V b).mem.read8 a = (W b).mem.read8 a) ∧
        readBytes (V b).mem u n = Q850.Seal.seg p (s b) c n) →
      TReach k St V Q)
    (hshort : ∀ (d : Nat) (V : Bool → State), d < n → VAt H E C env p (vs.getD 0 0) kind s Y
        (addMem (drvSec p false) (fun a => M a ∨ InRange u d a)) (BitVec.ofNat 64 (0x1001000 + (o + 0x24)))
        Lx p.O Q' bb nn tt (c + d) V → TReach k St V Q) :
    TReach k St W Q := by
  have hio := ChachaPolyCt.ioOk k hz.hk
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hal0 := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hal := vq_al hal0 hsp0
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  have hblkF : ∀ b (w : State) c', VR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O Q' bb nn tt c' w →
      ∀ a, InRange u n a → IsRw w.mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := by
    intro b w c' hr a ha
    obtain ⟨e, he, hea⟩ := hbl a ha
    have hl := hz.hH.live env _ _ _ _ _ w hr.inv
    have h1 := (hl.2 _ (List.mem_append_right _ he)).2 a hea
    have h2 := hr.lx e he a hea
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.1⟩
  have hsub : ∀ d r a, d + r ≤ n → InRange (u + BitVec.ofNat 64 d) r a → InRange u n a := by
    intro d r a h ha
    unfold InRange at *
    rw [toNat_add_ofNat _ _ (by omega)] at ha; omega
  have hfrk : ∀ a, VFr p a → ¬ InRange u n a ∧ ¬ stackBelow p.stackLo (vq p) a := fun a ha =>
    ⟨fun h => (hblkF false (W false) c (hW.r false) a h).2.1 (vfr_facts hz ha).1,
      fun h => by have := (vfr_facts hz ha).2.2.2; unfold stackBelow at h; omega⟩
  let J : Nat → Bool → State → Prop := fun d b w =>
    VR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O Q' bb nn tt (c + d) w ∧
    readBytes w.mem u d = Q850.Seal.seg p (s b) c d ∧
    (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → w.regs.read i = (W b).regs.read i) ∧
    (∀ a, ¬ InRange u n a → ¬ stackBelow p.stackLo (vq p) a → w.mem.read8 a = (W b).mem.read8 a)
  refine vrd_loop hio htl hcl hc (u := u) (sp0 := vq p) (lo := p.stackLo) (n := n) (off := p.pos + c)
    (J := J) hal (by rw [hq]; simp only [drvStackNeed] at hlo; omega)
    (by rw [hq]; simp only [mainFrameSize] at h48; omega)
    (fun a ha => Or.inl (Or.inr (scr_belowV hz ha))) hun ?_ ?_ ?_ ?_ ?_ 0 W (Nat.zero_le _)
    (xi_mono hW.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => Or.inl ha⟩)
    ⟨hW.pc, fun b => (hW.r b).sp, fun b => by rw [hxc b, BitVec.add_zero],
      fun b => by rw [hxr b, Nat.sub_zero], fun b => ⟨by simpa using hW.r b, by simp [readBytes, Q850.Seal.seg],
        fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · -- registers
    intro d b w R' pc' ps hJ hR
    exact ⟨vr_regs hz hJ.1 R' pc' ps, hJ.2.1, fun i h1 h2 h3 h4 => (hR i h1 h2 h3 h4).trans
      (hJ.2.2.1 i h1 h2 h3 h4), hJ.2.2.2⟩
  · -- `read`'s preconditions
    intro d b w hJ hd
    refine ⟨by rw [Nat.add_assoc]; exact vr_stdin hz (lr_of_vr hJ.1), fun a ha => ?_, fun a ha => ?_⟩
    · exact lr_rw hz (lr_of_vr hJ.1) (scr_belowV hz ha)
    · have hm' := hsub d (n - d) a (by omega) ha
      obtain ⟨f1, f2, f3, -⟩ := hblkF b w _ hJ.1 a hm'
      exact ⟨f1, f3, fun hs => f2 (hSc a (scr_belowV hz hs)).1⟩
  · -- `read`'s effect
    intro d r b w v hJ hd hr hR
    obtain ⟨hr0, hbytes, hregs, hmem⟩ := hJ
    obtain ⟨e, he, hvos⟩ := hR.os
    have hlen : r ≤ w.os.fs.stdin.length - (p.pos + c + d) := by
      have := congrArg List.length hR.bytes
      rw [Q850.Seal.readBytes_len, List.length_take, List.length_drop] at this; omega
    have hwin : w.os.fs.stdin = (s b).os.fs.stdin := by rw [hr0.stdin, hz.hF.w.os b]
    have hYin : (Y b).os.fs.stdin = (s b).os.fs.stdin := by rw [hz.hF.w.os b]
    have hF : ∀ a, (InRange (u + BitVec.ofNat 64 d) r a ∨ stackBelow p.stackLo (vq p) a) →
        DrvScratch p a ∨ InLive Lx a := by
      intro a ha
      rcases ha with ha | ha
      · exact Or.inr (hbl a (hsub d r a (by omega) ha))
      · exact Or.inl (scr_belowV hz ha)
    have hkeep : ∀ a, ¬ InRange (u + BitVec.ofNat 64 d) r a → ¬ stackBelow p.stackLo (vq p) a →
        v.mem.read8 a = w.mem.read8 a := fun a h1 h2 =>
      (hR.mf a (by rintro (h | h); exact h1 h; exact h2 h)).2.2
    obtain ⟨e0, he0, hw0⟩ := hr0.fd0
    rw [hw0] at he; cases he
    refine ⟨vr_of_lr (lr_step hz (lr_of_vr hr0) hO' hF hR.mf (fun a => hR.pk a trivial) hR.ek.1
      (by rw [hvos]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [hvos]; exact ⟨rfl, rfl, fun fd hfd => by simp [FsState.setFd, hfd]⟩)
      ⟨e0, he0, by rw [hvos]; simp [FsState.setFd]; omega⟩
      (by rw [hYin]; rw [hwin] at hlen; have := hr0.cle; rw [hYin] at this; omega)) hR.sp, ?_,
      fun i h1 h2 h3 h4 => ((hR.keep i h1 h2).trans (hregs i h1 h2 h3 h4)), fun a h1 h2 => ?_⟩
    · show readBytes v.mem u (d + r) = Q850.Seal.seg p (s b) c (d + r)
      rw [readBytes_split, Q850.Seal.seg, take_drop_split, ← Q850.Seal.seg, ← hbytes, hR.bytes, hwin,
        Nat.add_assoc]
      congr 1
      refine readBytes_congr fun j hj => hkeep _ (fun h => ?_) (fun h => ?_)
      · unfold InRange at h
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
      · have hm' : InRange u n (u + BitVec.ofNat 64 j) := by
          unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
        exact (hblkF b w _ hr0 _ hm').2.1 (hSc _ (scr_belowV hz h)).1
    · refine (hkeep a (fun h => h1 ?_) h2).trans (hmem a h1 h2)
      exact hsub d r a (by omega) h
  · -- done
    intro V hXV hpc hsp hxc' hJ
    refine hdone V (vat_of hW (xi_mono hXV ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => by
        rcases ha with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)⟩) hpc (fun b => (hJ b).1)
      (fun b => (hJ b).2.2.1 29#5 (by decide) (by decide) (Ne.symm h29.1) (Ne.symm h29.2))
      (fun b a ha => (hJ b).2.2.2 a (hfrk a ha).1 (hfrk a ha).2)) fun b =>
      ⟨(hJ b).2.2.1, hxc' b, (hJ b).2.2.2, (hJ b).2.1⟩
  · -- short standard input
    intro d V hd hXV hpc hsp hJ _
    refine hshort d V hd (vat_of hW (xi_mono hXV ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => by
        rcases ha with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)⟩) hpc (fun b => (hJ b).1)
      (fun b => (hJ b).2.2.1 29#5 (by decide) (by decide) (Ne.symm h29.1) (Ne.symm h29.2))
      (fun b a ha => (hJ b).2.2.2 a (hfrk a ha).1 (hfrk a ha).2))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS5
/-!
# q850 Task B (vr_sec): `exit(2)` at `0x100321c` under `VAt` (`vexit2`), `b` under `VAt` (`vjmp`)

```
221c mov w0, #2
2220 bl  exit
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `EnvKept` from the token's entry to a body state. -/
theorem vek (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) : EnvKept (s b) w := by
  have hw := hz.hF.w
  have hd := tokEntry_drvMem hz.he b
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e1 : EnvKept (s b) (Y b) := ⟨hw.tp b, fun a _ => hw.pv b a, fun a ha => by
    refine (hw.fr b a fun h => ?_).2.2
    have hi := frozen_image ha
    have hsl : slot p a → False := fun h =>
      env.others_offImage a (hreg a (Or.inl (locals_frame h48 (slot_mainLocals h48 h)))).1 hi
    rcases h with h | h | h
    · exact env.others_offImage a (hreg a (Or.inr h)).1 hi
    · exact hsl h
    · exact env.others_offImage a (hreg a (Or.inr h)).1 hi⟩
  exact envKept_trans e1 hr.ek

/-- **`exit(2)` at `0x100321c`** (short standard input). -/
theorem vexit2 (hz : VEnv k H E C env p s Y kind vs j)
    {M : BitVec 64 → Prop} (hM : ∀ a, M a → ¬ InImage a)
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) M) 0x100321c#64 Lx O' Q'
      bb nn tt c W) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hex := (ChachaPolyCt.startOk_and_exitOk_v2 k hz.hk).2
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hal0 := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hal := vq_al hal0 hsp0
  have hX := hW.xi
  have pW : ∀ i : BitVec 5, ¬ (addMem (drvSec p false) M).regs i →
      (W false).regs.read i = (W true).regs.read i := fun i hi => hX.low.1 i hi
  -- mov w0, #2
  let R5 : Bool → RegFile := fun b => (W b).regs.write 0#5 ((2#16 : BitVec 16).zeroExtend 64)
  have pR5 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => (2#16 : BitVec 16).zeroExtend 64)
    (fun _ => rfl)
  refine xstepR' htl 0x221c (.moveWide .W32 .MOVZ (.gpr 0#5) 2#16 0) R5 0x1003220#64 rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x221c (by decide) (by decide)) hX
    (fun b => hW.pc b) (fun b => by rw [exec_movz32 _ _ _ rfl, hW.pc b]; rfl) pR5 ?_
  intro hX5
  -- bl exit
  let R6 : Bool → RegFile := fun b => (R5 b).write 30#5 0x1003224#64
  have pR6 := pubw (R := R5) pR5 30#5 (fun _ => 0x1003224#64) (fun _ => rfl)
  refine xstepR' htl 0x2220 (.bl 0x7f98#64) R6 exitAddr rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2220 (by decide) (by decide)) hX5 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [show (0x1003220#64 : BitVec 64) + 4#64 = 0x1003224#64 by decide,
        show (0x1003220#64 : BitVec 64) + 0x7f98#64 = exitAddr by decide]) pR6 ?_
  intro hX6
  let Sr := addMem (drvSec p false) M
  let pp : PlainArgs Unit := { sec := { Sr with regs := fun i => Sr.regs i ∧ ¬ i = 0#5 }, stackLo := p.stackLo, arg := () }
  have hlowY := lowEq_pubRegs (fun i => i = 0#5) (fun i hi => by subst hi; rfl) hX6.low
  have hspW : ∀ b, (W b).sp = vq p := fun b => (hW.r b).sp
  refine xcall hex pp htl hX6 (fun _ => rfl) (fun b => by show (W b).sp.toNat % 16 = 0; rw [hspW b]; exact hal)
    0x1003224#64 (fun _ => rfl) (by decide) (by decide) (fun b => ?_) hlowY ?_
  · have hr := lr_of_vr (hW.r b)
    have hd := tokEntry_drvMem hz.he b
    have hdx := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hfr := (vfr hz hr).1
    have hfp : ∀ a, ExitBytes a → ¬ (slot p a ∨ Q850.Seal.BFp env p (Q850.Seal.sq p (vs.getD 0 0)) a) := by
      intro a ha h
      obtain ⟨hi, hhs, her⟩ := exitBytes_facts ha
      have h48' : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 :=
        hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rcases h with h | h | h | h | h | h | h | h
      · exact env.others_offImage a (hreg a (Or.inl (locals_frame h48' (slot_mainLocals h48' h)))).1 hi
      · exact h.2.2 hi
      · exact hhs h
      · exact (hSc a h).2 hi
      · exact her h
      · exact Q850.Seal.exit_errS ha h
      · exact (hLo a (hO' a h)).2 hi
      · exact (hLo a (vsq_live hz b a h).1).2 hi
    have hek : EnvKept (s b) (W b) := vek hz hr
    have hev : ExitView (W b) := exitView_frame hdx hek hfr hfp
    refine ⟨hev, fun a ha hs => ?_, fun h => h.2 rfl, ?_⟩
    · obtain ⟨hi, -, -⟩ := exitBytes_facts ha
      rcases hs with (⟨x, hx, hq'⟩ | h) | h
      · exact (hLo a (hCx x hx a hq')).2 hi
      · exact (hSc a h).2 hi
      · exact hM a h hi
    · refine ⟨?_, ?_, fun a ha => ?_⟩
      · show p.stackLo.toNat + exitStackNeed ≤ (W b).sp.toNat
        rw [hspW b, hq]; simp only [exitStackNeed, drvStackNeed] at hlo ⊢; omega
      · show (W b).sp.toNat ≤ 2 ^ 48; rw [hspW b, hq]; simp only [mainFrameSize] at h48; omega
      · have ha' : stackBelow p.stackLo (vq p) a := by
          simpa [hspW b] using ha
        exact lr_rw hz hr (scr_belowV hz ha')
  · intro U _ hil hlowU hpost
    have hterm : ∀ b, Terminated (U b) := fun b => Or.inl ⟨_, (hpost b).2.2⟩
    have hnr : ∀ b, (U b).status ≠ .Running := fun b hr => by
      rcases hterm b with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hr] at hc <;> cases hc
    refine TReach.done (fun b => Or.inr (hterm b)) ⟨hil false, hil true, p, ?_,
      fun hr => absurd hr (hnr false), fun hr => absurd hr (hnr true), fun b hr => absurd hr (hnr b)⟩
    unfold drvSecOut
    rw [if_neg (hnr false)]
    refine lowEq_mono ?_ hlowU
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact ⟨h, by simp⟩
    · rcases hi with h | h
      · exact h
      · exact h

/-- `b off` under `VAt`. -/
theorem vjmp (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (htl : TokLike St) (o : Nat) (off : BitVec 64)
    (hdec : decode (word o) = some (.b off)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (h : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o) + off) Lx O' Q' bb nn tt c V →
      TReach k St V Q) :
    TReach k St T Q :=
  vastepR hz htl o (.b off) (fun b => (T b).regs) _ (fun b => (T b).pstate) hdec ho h4 (by simp) rfl
    (fun _ _ => rfl) hnl hW (fun b => by rw [Q786.exec_b, hW.pc b]) (fun i hi => hW.xi.low.1 i hi)
    (fun hf => hW.xi.low.2.2.2.1 hf) (fun _ => rfl) fun hV => h _ hV

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS6
/-!
# q850 Task B (vr_sec): step lemmas under `VAt` with any secrets, abstract continuations; credits

* `vR`: a register-only instruction.
* `vL`: a load of a value common to both runs (any register but `x29`).
* `vSf`: a 64-bit store into `do_vec`'s frame (`cc + 8 ≤ 0x90`, off the kind's local), any value,
  secrets containing the scratch stack.
* `vSh`: a 64-bit store of a common value into the body's blocks.
* `CR p A R`: the credits left for the requests `R` once the body's blocks are `A` (with the queue's
  first use); `cr_pop`: one `OPENSSL_malloc`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- A register-only instruction under `VAt`, abstract continuation. -/
theorem vR (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile)
    (pc' : BitVec 64) (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = []) (hnl : NLo o)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h29 : ∀ b, (Rf b).read 29#5 = (T b).regs.read 29#5)
    (h : ∀ V, VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c V → (∀ b, (V b).regs = Rf b) →
      (∀ b, (V b).mem = (T b).mem) → (∀ b, (V b).pstate = ps b) → TReach k St V Q) :
    TReach k St T Q :=
  vastepR hz htl o i Rf pc' ps hdec ho h4 hi hcov hbase hnl hW hx hpub hfl h29 fun hV =>
    h _ hV (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- A load of a value common to both runs under `VAt`. -/
theorem vL (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (htl : TokLike St) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea v : BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : NLo o) (hd : (d == 31#5) = false) (hd29 : d ≠ 29#5)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true) (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr : ∀ b, (T b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((T b).mem.readSized sz false ea) = v)
    (h : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + (o + 4))) Lx O' Q' bb nn tt c V →
      (∀ b, (V b).regs = (T b).regs.write d v) → (∀ b, (V b).mem = (T b).mem) → TReach k St V Q) :
    TReach k St T Q := by
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + o)) o w sz d addr ea (fun _ => v) hdec rfl ho h4 hd
    hW.xi.good hW.pc
    (fun b => not_stop htl (hW.xi.good b).2.1 (by rw [hW.pc b]; exact hnl.1) (by rw [hW.pc b]; exact hnl.2))
    hal hea hr hv ?_
  have hX := xi_regs' hW.xi (fun b => (T b).regs.write d v) (BitVec.ofNat 64 (0x1001000 + o) + 4#64)
    (fun i hi => by
      by_cases hid : i = d
      · subst hid; rw [rws, rws]
      · rw [rwn _ _ hid, rwn _ _ hid]; exact hW.xi.low.1 i hi)
  have hV := vat_regs hz hW _ _ (fun b => (T b).pstate) hX (fun b => rwn _ _ (Ne.symm hd29))
  exact h _ (vat_pc hV (pc4 o)) (fun _ => rfl) (fun _ => rfl)

/-- A 64-bit store into `do_vec`'s frame under `VAt`, secrets containing the scratch stack. -/
theorem vSf (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (hS : ∀ a, DrvScratch p a → S.mem a)
    (htl : TokLike St) (o : Nat) (rt : Reg) (addr : AddrMode) (cc : Nat) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str .X64 rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hc8 : cc + 8 ≤ 0x90) (hk8 : cc + 8 ≤ 68 ∨ 72 ≤ cc)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx p.O Q' bb nn tt c T)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (vq p + BitVec.ofNat 64 cc, none))
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (h : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + (o + 4))) Lx p.O Q' bb nn tt c V →
      (∀ b, (V b).regs = (T b).regs) →
      (∀ b, (V b).mem = (T b).mem.write64 (vq p + BitVec.ofNat 64 cc) (v b)) → TReach k St V Q) :
    TReach k St T Q := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have hrw : ∀ b i, cc + i < 0xf0 → IsRw (T b).mem (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) ∧
      ¬ InImage (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) :=
    fun b i hi => lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo cc i hi)
  have hst : ∀ b, StoreOk (T b).mem (vq p + BitVec.ofNat 64 cc) 8 := fun b =>
    storeOk_of_off (fun i hi => (hrw b i (by omega)).1) (fun i hi => (hrw b i (by omega)).2)
  refine xstepStr htl o .X64 rt addr _ v hdec ho h4 hnl hW.xi hW.pc hal hea (fun b => (hst b).1) hv ?_
  have hX := xi_store64 hW.xi (vq p + BitVec.ofNat 64 cc) v (BitVec.ofNat 64 (0x1001000 + o) + 4#64) hst
    (Or.inr fun i hi => hS _ (scr_vq hlo cc i (by omega)))
  have hV := vat_store hz hW cc 8 (by omega) hc8 hk8 _ (fun b x hx => read8_write64_off _ _ _ _ hx)
    (fun b x => write64_pv (v b) (hst b).1 x) hX
  exact h _ (vat_pc hV (pc4 o)) (fun _ => rfl) (fun _ => rfl)

/-- One `OPENSSL_malloc(max m 1)` of the requests. -/
theorem cr_pop {A : Live} {m : Nat} {R : List Req} (h : CR p A (oReq m :: R)) (u : BitVec 64) :
    CR p (A ++ [Q850.Seal.blk u m]) R ∧
    mallocPhysCost (max m 1 + 8) ≤ p.b - Q850.Seal.costP A ∧
    mapCountCost (max m 1 + 8) ≤ p.n - Q850.Seal.costC A ∧
    mapByteCost (max m 1 + 8) ≤ p.t - Q850.Seal.costB A ∧ max m 1 + 8 ≤ p.R := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [reqsPhys, reqsCount, reqsBytes, List.map_cons, List.sum_cons, oReq] at h1 h2 h3
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at h2
  refine ⟨⟨?_, ?_, ?_, fun r hr => h4 r (List.mem_cons_of_mem _ hr)⟩, by omega, by omega, by omega,
    h4 _ List.mem_cons_self⟩
  · rw [Q850.Seal.costP_snoc]; simp only [Q850.Seal.blk]; unfold reqsPhys; omega
  · rw [Q850.Seal.costC_snoc]; simp only [Q850.Seal.blk]; unfold reqsCount; omega
  · rw [Q850.Seal.costB_snoc]; simp only [Q850.Seal.blk]; unfold reqsBytes; omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS7
/-!
# q850 Task B (vr_sec): the credits of the body (`vcr0`), helpers

* `vtagR kind vs ios`: the requests after the iovec buffers (the tag, or `openv`'s array copy).
* `vcr0`: at the in-place test, `CR` for all the body's requests after the lists.
* `VK p L0 a`: the bytes the secrets phase keeps: the lists' blocks and the frame cells
  `[0x18, 0x20)`, `[0x28, 0x30)`, `[0x54, 0x58)`, `[0x60, 0x80)`.
* `vspal`, `vspea`, `vfpea`: addressing off `sp` and `x29` in `do_vec`'s frame.
* `vat_smono`: `VAt` with more secrets.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vspal (hz : VEnv k H E C env p s Y kind vs j) {T : Bool → State} (hs : ∀ b, (T b).sp = vq p)
    (b : Bool) (off : BitVec 64) : checkAddrSPAligned (T b) (.Offset .sp off) = true := by
  simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
  show (((T b).sp &&& 0b1111#64) == 0#64) = true
  rw [hs b]; exact spAligned_of (vq_al16 hz)

theorem vspea {T : Bool → State} (hs : ∀ b, (T b).sp = vq p) (b : Bool) (cc : Nat) :
    evalAddrMode (T b) (.Offset .sp (BitVec.ofNat 64 cc)) = (vq p + BitVec.ofNat 64 cc, none) := by
  simp only [evalAddrMode, CpuState.readReg64]; rw [hs b]

theorem vfpea {T : Bool → State} (hs : ∀ b, (T b).regs.read 29#5 = vq p + 0x90#64) (b : Bool) (cc : Nat)
    (off : BitVec 64) (hoff : (0x90#64 : BitVec 64) + off = BitVec.ofNat 64 cc) :
    evalAddrMode (T b) (.UnscaledOffset (.gpr 29#5) off) = (vq p + BitVec.ofNat 64 cc, none) := by
  simp only [evalAddrMode, CpuState.readReg64]
  rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
  simp only [Bool.false_eq_true, if_false]
  rw [hs b, x29_off cc off hoff]

theorem vat_smono {si : Nat} {S S' : Secrets} {pc : BitVec 64} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c W) (h : S.Sub S') :
    VAt H E C env p si kind s Y S' pc Lx O' Q' bb nn tt c W :=
  ⟨xi_mono hW.xi h, hW.pc, hW.r, hW.sv, hW.slotv, hW.kindm, hW.x29⟩

/-- A frame byte at `vq + cc` (`cc < 0xf0`) is not in the body's blocks. -/
theorem vfr_nblk (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {a : BitVec 64} (ha : VFr p a) :
    ¬ InLive Lx a := fun ⟨e, he, hea⟩ => (hr.lx e he a hea).2.1 (vfr_facts hz ha).1

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS8
/-!
# q850 Task B (vr_sec): bounds of the parsed sizes (`vbnds`)

Every parsed size (`nl`, `mt`/`tl`, the entries of both lists) is at most `maxLen = 2^40`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem digits_le (mx : Nat) : ∀ (s : Bytes) (x : Nat) (any : Bool) (v : Nat) (any' : Bool) (r : Bytes),
    digits mx x any s = some (v, any', r) → x ≤ mx → v ≤ mx
  | [], x, any, v, any', r, h, hx => by
    simp only [digits, Option.some.injEq, Prod.mk.injEq] at h; omega
  | b :: bs, x, any, v, any', r, h, hx => by
    simp only [digits] at h
    split at h
    · rename_i d _
      split at h
      · cases h
      · exact digits_le mx bs _ _ v any' r h (by omega)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega

theorem num_le {mx : Nat} {s : Bytes} {v : Nat} {r : Bytes} (h : num mx s = some (v, r)) : v ≤ mx := by
  unfold num at h
  split at h
  · rename_i x hd; simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ digits_le mx s 0 false x true [] hd (Nat.zero_le _)
  · rename_i x b bs hd
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ digits_le mx s 0 false x true _ hd (Nat.zero_le _)
    · cases h
  · cases h

theorem fields_le : ∀ (n : Nat) (s : Bytes) (vs : List Nat) (r : Bytes),
    fields n s = some (vs, r) → ∀ v ∈ vs, v ≤ maxLen
  | 0, s, vs, r, h => by
    simp only [fields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; simp
  | n + 1, s, vs, r, h => by
    simp only [fields] at h
    rcases h1 : field maxLen s with _ | ⟨v, r1⟩
    · rw [h1] at h; cases h
    rw [h1] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    rcases h2 : fields n r1 with _ | ⟨vs', r2⟩
    · rw [h2] at h; cases h
    rw [h2] at h
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · unfold field at h1
      split at h1
      · split at h1
        · exact num_le h1
        · cases h1
      · cases h1
    · exact fields_le n r1 vs' r2 h2 w hw

theorem listRest_le : ∀ (f : Nat) (s : Bytes) (xs : List Nat) (r : Bytes),
    listRest f s = some (xs, r) → ∀ v ∈ xs, v ≤ maxLen
  | 0, s, xs, r, h => by simp [listRest] at h
  | f + 1, s, xs, r, h => by
    simp only [listRest] at h
    split at h
    · cases h
    · rename_i v b bs hn
      split at h
      · rcases hl : listRest f bs with _ | ⟨xs', r'⟩
        · rw [hl] at h; cases h
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact num_le hn
        · exact listRest_le f bs xs' r' hl w hw
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro w hw; rw [List.mem_singleton] at hw; subst hw; exact num_le hn
    · rename_i v hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro w hw; rw [List.mem_singleton] at hw; subst hw; exact num_le hn

theorem list_le {s : Bytes} {xs : List Nat} {r : Bytes} (h : list s = some (xs, r)) :
    ∀ v ∈ xs, v ≤ maxLen := by
  match s, h with
  | [], h => simp [list] at h
  | b :: bs, h =>
    simp only [list] at h
    split at h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
            · cases h
        · exact listRest_le _ _ _ _ h
      · cases h
    · cases h

theorem getD_le {m : Nat} : ∀ {xs : List Nat}, (∀ v ∈ xs, v ≤ m) → ∀ i, xs.getD i 0 ≤ m
  | [], _, i => by simp
  | x :: xs, h, 0 => by simpa using h x List.mem_cons_self
  | x :: xs, h, i + 1 => by
    simpa using getD_le (xs := xs) (fun v hv => h v (List.mem_cons_of_mem _ hv)) i

/-- **The parsed sizes are at most `maxLen`**. -/
theorem vbnds (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {ip : Bool}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) :
    vs.getD 1 0 ≤ maxLen ∧ vs.getD 2 0 ≤ maxLen ∧ (∀ v ∈ ads, v ≤ maxLen) ∧ (∀ v ∈ ios, v ≤ maxLen) := by
  have hv := fields_le _ _ _ _ hz.hF.spec
  refine ⟨getD_le hv 1, getD_le hv 2, ?_⟩
  rw [vparse_eq hz.hF.kle hz.hF.pre hz.hF.spec] at hp
  unfold vRest at hp
  rcases h1 : list ((tokStr p).drop j) with _ | ⟨a1, r1⟩
  · rw [h1] at hp; cases hp
  rw [h1] at hp
  simp only [Option.bind_some] at hp
  rcases h2 : list r1 with _ | ⟨i1, r2⟩
  · rw [h2] at hp; cases hp
  rw [h2] at hp
  simp only [Option.bind_some] at hp
  rcases h3 : inplaceTail r2 with _ | ip'
  · rw [h3] at hp; cases hp
  rw [h3] at hp
  simp only [Option.map_some, Option.some.injEq] at hp
  have hk := hz.hF.kle
  have e : a1 = ads ∧ i1 = ios := by
    rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;>
      simp only [vtok, Tok.sealv.injEq, Tok.openv.injEq, Tok.openvd.injEq, true_and] at hp <;>
      exact ⟨hp.1, hp.2.1⟩
  rw [← e.1, ← e.2]
  exact ⟨list_le h1, list_le h2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS9
/-!
# q850 Task B (vr_sec): the nonce, `0x1003150` to `0x1003194` (`vs_nonce`)

```
2150 cmp   x21, #1
2154 csinc x0, x21, xzr, hi        ; max(nl, 1)
2158 bl    OPENSSL_malloc
215c cbz   x0, 22e4                ; exit(3): excluded
2160 mov   x20, x0
2164 str   x0, [sp, #56]           ; nb
2168 str   x21, [sp, #32]          ; nl
216c … read loop (x20 cursor, x21 left, done -> 2194), short read -> 2190 b 221c (exit(2))
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem cost3 (L : Live) (u : BitVec 64) (m bb nn tt : Nat) :
    bb - Q850.Seal.costP L - mallocPhysCost (max m 1 + 8) = bb - Q850.Seal.costP (L ++ [Q850.Seal.blk u m]) ∧
    nn - Q850.Seal.costC L - mapCountCost (max m 1 + 8) = nn - Q850.Seal.costC (L ++ [Q850.Seal.blk u m]) ∧
    tt - Q850.Seal.costB L - mapByteCost (max m 1 + 8) = tt - Q850.Seal.costB (L ++ [Q850.Seal.blk u m]) := by
  simp [Q850.Seal.costP_snoc, Q850.Seal.costC_snoc, Q850.Seal.costB_snoc, Q850.Seal.blk, Nat.sub_sub]

theorem pubR {S : Secrets} {R : Bool → RegFile}
    (h : ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i) (d : BitVec 5) (v : BitVec 64) :
    ∀ i : BitVec 5, ¬ S.regs i → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  by_cases e : i = d
  · subst e; rw [rws, rws]
  · rw [rwn _ _ e, rwn _ _ e]; exact h i hi

theorem vblk_bnd (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {e : BitVec 64 × Nat} (he : e ∈ Lx) :
    e.1.toNat + e.2 ≤ 2 ^ 48 ∧ ∀ a, InRange e.1 e.2 a → ¬ env.others a ∧ ¬ InImage a :=
  ⟨((hz.hH.live env _ _ _ _ _ w hr.inv).2 e (List.mem_append_right _ he)).1,
    fun a ha => ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2⟩⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS10
/-!
# q850 Task B (vr_sec): memory glue for the array loops

* `KX p Lx D m' m`: `m'` agrees with `m` on the body's blocks `Lx` and the frame (`VFr`), off `D`.
* `ir_off`: `InRange (u + k) l` in `toNat` terms (no wrap).
* `off_nir`, `kw64`: a 64-bit store keeps the bytes off its 8-byte range.
* `kx_rd`: a change confined to new blocks `L2` and the stack below `vq` keeps `Lx` and the frame.
* `bf_congr`: a block's size prefix and bytes from agreement on `blk u n`.
* `ldisj`: two halves of the body's blocks are disjoint.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem inLive_app_l {A B : Live} {a : BitVec 64} (h : InLive A a) : InLive (A ++ B) a :=
  let ⟨e, he, hea⟩ := h; ⟨e, List.mem_append_left _ he, hea⟩

/-- The bytes `ea + i` (`i < n`) are in `InRange ea n` (no wrap). -/
theorem ir_self {ea : BitVec 64} {n i : Nat} (hn : ea.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    InRange ea n (ea + BitVec.ofNat 64 i) := by
  have := ea.isLt
  unfold InRange
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS11
/-!
# q850 Task B (vr_sec): the ad loop's state (`AH`) and its glue

* `uA nl nb aa ads abs`: the user ranges after `abs.length` ad entries: the nonce, the ad iovec array
  `aa` (`16 * |ads|` bytes), and the entry blocks `abs.zip ads`.
* `vRB`: the requests after the ad entries.
* `AH … abs pc W0 V`: the pair with `abs.length` ad entries read, at `pc`; `W0` is the pair right after
  `aa`'s allocation (the bytes the loop keeps are compared with it).
* `zip_snoc`, `uA_snoc`, `ah_keep` (an iteration's memory change confined to `aa`'s cell `i` keeps the
  facts about entries `< i`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem oBlks_app (U V : List (BitVec 64 × Nat)) : oBlks (U ++ V) = oBlks U ++ oBlks V := by
  simp [oBlks]

theorem la_snoc (L : Live) (U : List (BitVec 64 × Nat)) (u : BitVec 64) (m : Nat) :
    L ++ oBlks (U ++ [(u, m)]) = (L ++ oBlks U) ++ [Q850.Seal.blk u m] := by
  simp [oBlks]

theorem blk_mem_oBlks {U : List (BitVec 64 × Nat)} {e : BitVec 64 × Nat} (he : e ∈ U) :
    Q850.Seal.blk e.1 e.2 ∈ oBlks U := List.mem_map_of_mem he

/-- The secret user ranges are in the body's blocks, outside the image. -/
theorem secU_live (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L O' : Live}
    {U : List (BitVec 64 × Nat)} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (L ++ oBlks U) O' Q' bb nn tt c w) {a : BitVec 64}
    (ha : ∃ e ∈ U, InRange e.1 e.2 a) : InLive (L ++ oBlks U) a ∧ ¬ InImage a := by
  obtain ⟨e, he, hea⟩ := ha
  have hm : Q850.Seal.blk e.1 e.2 ∈ L ++ oBlks U := List.mem_append_right _ (blk_mem_oBlks he)
  obtain ⟨hbb, -⟩ := vblk_bnd hz hr hm
  have hin := (Q850.Seal.blk_parts0 hbb).1 a hea
  exact ⟨⟨_, hm, hin⟩, (hr.lx _ hm a hin).2.2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS12
/-!
# q850 Task B (vr_sec): what an ad-loop iteration keeps (`ah_keep`)

An iteration changes the body's blocks and the frame only in `aa`'s cell `i` (`[aa + 16 i, +16)`);
the facts about the kept bytes, the entries `< i` and their blocks carry over.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem tn_add {u : BitVec 64} {k : Nat} (h : u.toNat + k < 2 ^ 64) :
    (u + BitVec.ofNat 64 k).toNat = u.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem tn_add2 {u : BitVec 64} {k i : Nat} (h : u.toNat + k + i < 2 ^ 64) :
    (u + BitVec.ofNat 64 k + BitVec.ofNat 64 i).toNat = u.toNat + k + i := by
  rw [tn_add (by rw [tn_add (by omega)]; omega), tn_add (by omega)]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS13
/-!
# q850 Task B (vr_sec): the head of an ad-loop iteration (`va_head`)

From `AH … abs` at the loop head `0x10031dc` (`i = |abs| < |ads|`): `ldr x22, [x21, x26, lsl #3]`
(`ads[i]`), `max ads[i] 1`, `OPENSSL_malloc` (block `u`), `mov x23, x0; mov x25, x0; cbz x0`, the read loop
of `ads[i]` bytes into `u` (short input: `exit(2)`), to `0x10031c0`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem lx_rw (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {a : BitVec 64} (ha : InLive Lx a) :
    IsRw w.mem a :=
  let ⟨e, he, hea⟩ := ha
  (((hz.hH.live env _ _ _ _ _ w hr.inv).2 e (List.mem_append_right _ he)).2 a hea).1

/-- The ad list's entry `i`, read from a memory agreeing with `w0` on the lists' blocks. -/
theorem ah_arr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    (hr : LR H E C env p si (s b) (Y b) (lsts adl iol ads ios ++ L2) O' Q' bb nn tt c w) {i : Nat}
    (hi : i < ads.length) {m w0 : Memory}
    (hm : ∀ a, InLive (lsts adl iol ads ios) a → m.read8 a = w0.read8 a) (harr : LArr w0 adl ads) :
    m.read64 (adl + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ads[i] ∧
      RwN w.mem (adl + BitVec.ofNat 64 (8 * i)) 8 := by
  have hn : ads.length ≠ 0 := by omega
  have he : (adl, 8 * lcap ads.length) ∈ lsts adl iol ads ios := by simp [lsts, lblk, hn]
  have hb := (vblk_bnd hz hr (List.mem_append_left _ he)).1
  simp only at hb
  have hc := lcap_le (Nat.pos_of_ne_zero hn)
  have hin : ∀ q, q < 8 → InRange adl (8 * lcap ads.length) (adl + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 q) :=
    fun q hq => by
      have e := tn_add2 (u := adl) (k := 8 * i) (i := q) (by omega)
      unfold InRange; rw [e]; constructor <;> omega
  refine ⟨?_, fun q hq => lx_rw hz hr (inLive_app_l ⟨_, he, hin q hq⟩)⟩
  rw [read64_congr (P := fun a => InLive (lsts adl iol ads ios) a) hm _ fun q hq => ⟨_, he, hin q hq⟩]
  exact harr i hi

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS15
/-!
# q850 Task B (vr_sec): the tail of an ad-loop iteration (`va_tail`)

From `0x10031c0` (entry `i` read into `u`): `add x8, x27, x26, lsl #4; str x23, [x8]`,
`ldr x9, [x21, x26, lsl #3]; add x26, x26, #1; cmp x26, x20; str x9, [x8, #8]; b.eq 0x1003224`:
`AH … (abs ++ [u])` at the loop head `0x10031dc` (more entries) or at `0x1003224` (done).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem exec_bcond' (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  show (if _ then _ else _) = _
  split <;> rfl

theorem ofNat_succ12 (i : Nat) :
    BitVec.ofNat 64 i + (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS16
/-!
# q850 Task B (vr_sec): helpers for the ad phase's setup

* `ah_nil`: `AH … []` from the pair right after `aa`'s allocation (registers only changed since).
* `mcAA` (the `aa` malloc at `0x21a4`), `exec_movxz` (`mov xd, xzr`), `shl4b`, `vfrw` (frame cells are
  read-write), `nads_bnd` (`8 * |ads| ≤ 2^48`), `vk_rd64` (a frame word kept by `VK`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem exec_movxz (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem vfrw (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {pc : BitVec 64} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c T) (b : Bool) (cc : Nat) (hcc : cc + 8 ≤ 0xf0) :
    RwN (T b).mem (vq p + BitVec.ofNat 64 cc) 8 := fun i hi =>
  (lr_rw hz (lr_of_vr (hW.r b)) (scr_vq (vq_facts hz).1 cc i (by omega))).1

theorem nios_bnd (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    (hr : LR H E C env p si (s b) (Y b) (lsts adl iol ads ios ++ L2) O' Q' bb nn tt c w) :
    8 * ios.length ≤ 2 ^ 48 := by
  by_cases hn : ios.length = 0
  · omega
  have he : (iol, 8 * lcap ios.length) ∈ lsts adl iol ads ios := by simp [lsts, lblk, hn]
  have hb := (vblk_bnd hz hr (List.mem_append_left _ he)).1
  simp only at hb
  have := lcap_le (Nat.pos_of_ne_zero hn); omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS19
/-!
# q850 Task B (vr_sec): the io loop's state (`IH`) and what an iteration keeps (`ih_keep`)

* `uIO ip ibs obs ios`: the io entries' user ranges (in-block, then out-block unless in place).
* `IH … abs ia ibs obs pc W0 V`: the pair in the io loop with `|ibs| = |obs|` entries done; `W0` is the pair
  right after `ia`'s allocation and `str x0, [sp, #72]`. The user ranges are `uSec …` (the final ones once
  `|ibs| = |ios|`). Cells: `[ia + 24e] = obs[e]` (out), `[ia + 24e + 8] = ibs[e]` (in), `[+16] = ios[e]`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem uSec_eq (nl : Nat) (ads ios : List Nat) (ip : Bool) (nb aa ia : BitVec 64)
    (abs ibs obs : List (BitVec 64)) :
    uSec nl ads ios ip nb aa ia abs ibs obs = uA nl nb aa ads abs ++ [(ia, 24 * ios.length)] ++ uIO ip ibs obs ios := by
  simp [uSec, uA, uIO]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS20
/-!
# q850 Task B (vr_sec): the head of an io-loop iteration (`vi_head`)

From `IH … ibs obs` at the loop head `0x1003274` (`i = |ibs| < |ios|`, `x22 = iol`, `x21 = i`):
`ldr x26, [x22, x21, lsl #3]` (`ios[i]`), `max ios[i] 1`, `OPENSSL_malloc` (the in-block `u`),
`mov x25, x0; mov x27, x0; cbz x0`, the read loop of `ios[i]` bytes into `u` (short input: `b` to
`exit(2)`), to `0x10032b8`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The io list's entry `i`, read from a memory agreeing with `w0` on the lists' blocks. -/
theorem ih_arr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    (hr : LR H E C env p si (s b) (Y b) (lsts adl iol ads ios ++ L2) O' Q' bb nn tt c w) {i : Nat}
    (hi : i < ios.length) {m w0 : Memory}
    (hm : ∀ a, InLive (lsts adl iol ads ios) a → m.read8 a = w0.read8 a) (harr : LArr w0 iol ios) :
    m.read64 (iol + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ios[i] ∧
      RwN w.mem (iol + BitVec.ofNat 64 (8 * i)) 8 := by
  have hn : ios.length ≠ 0 := by omega
  have he : (iol, 8 * lcap ios.length) ∈ lsts adl iol ads ios := by simp [lsts, lblk, hn]
  have hb := (vblk_bnd hz hr (List.mem_append_left _ he)).1
  simp only at hb
  have hc := lcap_le (Nat.pos_of_ne_zero hn)
  have hin : ∀ q, q < 8 → InRange iol (8 * lcap ios.length) (iol + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 q) :=
    fun q hq => by
      have e := tn_add2 (u := iol) (k := 8 * i) (i := q) (by omega)
      unfold InRange; rw [e]; constructor <;> omega
  refine ⟨?_, fun q hq => lx_rw hz hr (inLive_app_l ⟨_, he, hin q hq⟩)⟩
  rw [read64_congr (P := fun a => InLive (lsts adl iol ads ios) a) hm _ fun q hq => ⟨_, he, hin q hq⟩]
  exact harr i hi

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS21
/-!
# q850 Task B (vr_sec): the out-block of an io entry (`vi_out`), helpers

* `uSec_snoc`: the user ranges with one more io entry.
* `mul24`, `exec_cbnzx` (`cbnz x` taken).
* `vi_out` (not in place, `0x10032cc`-`0x10032e0`): `ldr x8, [x22, x21, lsl #3]` (`ios[i]`), `max ios[i] 1`,
  `OPENSSL_malloc` (the out-block `ob`), `mov x25, x0`, `cbnz x0` → `0x100325c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem mul24 (i : Nat) : BitVec.ofNat 64 i * BitVec.ofNat 64 24 = BitVec.ofNat 64 (24 * i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod, Nat.mul_comm]

theorem exec_cbnzx (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS28
/-!
# q850 Task B (vr_sec): the keep facts at the secret phase's end

Byte keeps from the pair `V` at `0x10032ec` (`IH` with every entry) back to the earlier pairs `W0` (after
`ia`'s allocation), `VA` (after the ads), `U` (after `aa`'s allocation) and `W` (`VT`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem blkOk_of {w : State} {u : BitVec 64} {n : Nat} {bs : Bytes}
    (hp : readLe w.mem (u - 8#64) 8 = max n 1) (hb : readBytes w.mem u n = bs) : Q850.Seal.BlkOk w u n bs := by
  have hl : bs.length = n := by rw [← hb, Q850.Seal.readBytes_len]
  exact ⟨hp, by rw [hl]; exact hb⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecG1
/-!
# q850 Task B (vr_tag): `VLoc` and `VIn` survive a change that keeps the body's blocks and the frame
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- A user range of `U` (blocks `L ++ oBlks U ++ L2`): its bytes and its prefix are in `L ++ oBlks U`. -/
theorem ur_in2 (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L L2 O' : Live}
    {U : List (BitVec 64 × Nat)} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (L ++ oBlks U ++ L2) O' Q' bb nn tt c w) {e : BitVec 64 × Nat}
    (he : e ∈ U) :
    (e.1 - 8#64).toNat + (max e.2 1 + 8) ≤ 2 ^ 48 ∧
    (∀ a, InRange (Q850.Seal.blk e.1 e.2).1 (Q850.Seal.blk e.1 e.2).2 a → InLive (L ++ oBlks U) a) ∧
    (∀ a, InRange e.1 e.2 a → InLive (L ++ oBlks U) a) ∧
    (∀ q, q < 8 → InLive (L ++ oBlks U) (e.1 - 8#64 + BitVec.ofNat 64 q)) := by
  have hm : Q850.Seal.blk e.1 e.2 ∈ L ++ oBlks U := List.mem_append_right _ (blk_mem_oBlks he)
  have hbb := (vblk_bnd hz hr (List.mem_append_left _ hm)).1
  obtain ⟨pp1, pp2⟩ := Q850.Seal.blk_parts0 hbb
  exact ⟨hbb, fun a ha => ⟨_, hm, ha⟩, fun a ha => ⟨_, hm, pp1 a ha⟩, fun q hq => ⟨_, hm, (pp2 q hq).1⟩⟩

theorem mem_uSec_in {nl : Nat} {ads ios : List Nat} {ip : Bool} {nb aa ia : BitVec 64}
    {abs ibs obs : List (BitVec 64)} (hl : ibs.length = ios.length) (hlo : obs.length = ios.length) {i : Nat}
    (hi : i < ios.length) :
    (ibs[i]'(by omega), ios[i]) ∈ uSec nl ads ios ip nb aa ia abs ibs obs ∧
    (ip = false → (obs[i]'(by omega), ios[i]) ∈ uSec nl ads ios ip nb aa ia abs ibs obs) := by
  have hx : ((ibs[i]'(by omega), obs[i]'(by omega)), ios[i]) ∈ (ibs.zip obs).zip ios :=
    List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
  unfold uSec
  refine ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hx, List.mem_cons_self ..⟩), fun hip => ?_⟩
  subst hip
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hx, by simp⟩)

/-- **`VLoc` survives a change that keeps the lists, the body's blocks and the frame**. -/
theorem vloc_congr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)}
    (hr : LR H E C env p si (s b) (Y b)
      (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++ L2) O' Q' bb nn tt c w)
    {m m' : Memory}
    (hk : ∀ a, (InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) a ∨
      VFr p a) → m'.read8 a = m.read8 a)
    (hL : VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs m) :
    VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs m' := by
  have hr' := hr
  rw [List.append_assoc] at hr'
  have fr : ∀ cc, cc + 8 ≤ 0xf0 → m'.read64 (vq p + BitVec.ofNat 64 cc) = m.read64 (vq p + BitVec.ofNat 64 cc) :=
    fun cc hc => read64_congr (P := VFr p) (fun a ha => hk a (Or.inr ha)) _ fun i hi =>
      ⟨cc + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have hkl : ∀ a, InLive (lsts adl iol ads ios) a → m'.read8 a = m.read8 a := fun a ha =>
    hk a (Or.inl (inLive_app_l ha))
  have hmA : (aa, 16 * ads.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by simp [uSec]
  have hmI : (ia, 24 * ios.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by simp [uSec]
  obtain ⟨hbA, -, hiA, -⟩ := ur_in2 hz hr hmA
  obtain ⟨hbI, -, hiI, -⟩ := ur_in2 hz hr hmI
  simp only at hbA hbI hiA hiI
  have cA : ∀ q, q + 8 ≤ 16 * ads.length →
      m'.read64 (aa + BitVec.ofNat 64 q) = m.read64 (aa + BitVec.ofNat 64 q) := fun q hq =>
    read64_congr (P := InRange aa (16 * ads.length)) (fun a ha => hk a (Or.inl (hiA a ha))) _ fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ir_self (by have := Q850.Seal.blk_bnd0 hbA; omega) (by omega)
  have cI : ∀ q, q + 8 ≤ 24 * ios.length →
      m'.read64 (ia + BitVec.ofNat 64 q) = m.read64 (ia + BitVec.ofNat 64 q) := fun q hq =>
    read64_congr (P := InRange ia (24 * ios.length)) (fun a ha => hk a (Or.inl (hiI a ha))) _ fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ir_self (by have := Q850.Seal.blk_bnd0 hbI; omega) (by omega)
  refine ⟨hL.labs, hL.libs, hL.lobs, hL.oip, (fr 0x78 (by omega)).trans hL.m78, (fr 0x70 (by omega)).trans hL.m70,
    (fr 0x68 (by omega)).trans hL.m68, (fr 0x60 (by omega)).trans hL.m60,
    fun i hi => (ah_arr hz hr' hi hkl hL.arrA).1, fun i hi => (ih_arr hz hr' hi hkl hL.arrI).1,
    (fr 0x38 (by omega)).trans hL.m38, (fr 0x30 (by omega)).trans hL.m30, (fr 0x48 (by omega)).trans hL.m48,
    (fr 0x20 (by omega)).trans hL.m20, (fr 0x28 (by omega)).trans hL.m28, (fr 0x18 (by omega)).trans hL.m18,
    ?_, fun i h => ?_, fun i h => ?_, fun e he => ?_⟩
  · rw [← hL.ipm]
    exact read32_congr (P := VFr p) (fun a ha => hk a (Or.inr ha)) _ fun i hi =>
      ⟨0x54 + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  · obtain ⟨a1, a2⟩ := hL.aEnt i h
    exact ⟨(cA _ (by omega)).trans a1, (cA _ (by omega)).trans a2⟩
  · obtain ⟨a1, a2, a3⟩ := hL.iEnt i h
    exact ⟨(cI _ (by omega)).trans a1, (cI _ (by omega)).trans a2, (cI _ (by omega)).trans a3⟩
  · have hu : e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by
      have hl1 := hL.libs
      have hl2 := hL.lobs
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at he
      rcases he with ((rfl | rfl | he) | rfl | he) | he | he
      · simp [uSec]
      · exact hmA
      · unfold uSec; simp [he]
      · exact hmI
      · simp at he
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        simp only [List.length_zip] at hi
        simp only [List.getElem_zip]
        exact (mem_uSec_in hl1 hl2 (by omega)).1
      · cases ip
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (by simpa using he)
          simp only [List.length_zip] at hi
          simp only [List.getElem_zip]
          exact (mem_uSec_in hl1 hl2 (by omega)).2 rfl
        · simp at he
    rw [← hL.pre e he]
    exact readLe_congr fun q hq => hk _ (Or.inl ((ur_in2 hz hr hu).2.2.2 q hq))

/-- **`VIn` survives a change that keeps the body's blocks**. -/
theorem vin_congr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)}
    (hr : LR H E C env p si (s b) (Y b)
      (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++ L2) O' Q' bb nn tt c w)
    (hl : ibs.length = ios.length) (hlo : obs.length = ios.length) {s0 w0 w1 : State}
    (hk : ∀ a, InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) a →
      w1.mem.read8 a = w0.mem.read8 a)
    (hI : VIn p (vs.getD 1 0) ads ios nb abs ibs s0 w0) :
    VIn p (vs.getD 1 0) ads ios nb abs ibs s0 w1 := by
  have go : ∀ {u : BitVec 64} {n off : Nat},
      (u, n) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs →
      Q850.Seal.BlkOk w0 u n (Q850.Seal.seg p s0 off n) → Q850.Seal.BlkOk w1 u n (Q850.Seal.seg p s0 off n) :=
    fun hu hb => by
      obtain ⟨hbb, hin, -, -⟩ := ur_in2 hz hr hu
      exact Q850.Seal.blkOk_congr hbb (by unfold Q850.Seal.seg; simp; omega) (fun a ha => hk a (hin a ha)) hb
  refine ⟨go (by simp [uSec]) hI.kn, fun i h h' => go ?_ (hI.ka i h h'), fun i h h' => go ?_ (hI.ki i h h')⟩
  · unfold uSec
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)))
  · exact (mem_uSec_in hl hlo h).1

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecG2
/-!
# q850 Task B (vr_tag): the refined tag state `VG`, `vr_sec_pf2` (with the remaining requests), the kind dispatch

```
22ec ldr  w8, [sp, #68]        ; kind
22f0 cbz  w8, 0x2340           ; sealv
22f4 cmp  w8, #2
22f8 b.ne 0x2394               ; openv
22fc ...                       ; openvd
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The kind dispatch** (`0x10032ec`-`0x10032f8`). -/
theorem vg_disp (hz : VEnv k H E C env p s Y kind vs j) {S : Secrets} {Lx : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State}
    (hS : ∀ a, DrvScratch p a → S.mem a)
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y S 0x10032ec#64 Lx p.O Q' bb nn tt c W)
    (h : ∀ V, VAt H E C env p (vs.getD 0 0) kind s Y S
        (if kind = 0 then 0x1003340#64 else if kind = 1 then 0x1003394#64 else 0x10032fc#64) Lx p.O Q' bb nn tt c V →
      (∀ b (r : BitVec 5), r ≠ 8#5 → (V b).regs.read r = (W b).regs.read r) → (∀ b, (V b).mem = (W b).mem) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hk := hz.hF.kle
  have hV0 := vat_pc hW (show (0x10032ec#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x22ec) by decide)
  -- ldr w8, [sp, #68]
  refine vL hz htl 0x22ec .W32 .W32 8#5 (.Offset .sp 0x44#64) (vq p + BitVec.ofNat 64 0x44)
    (BitVec.ofNat 64 kind) rfl (by decide) (by decide) (Q850.Seal.nl_29 0x22ec (by decide) (by decide)) rfl
    (by decide) hV0 (fun b => vspal hz (fun b => (hV0.r b).sp) b _) (fun b => vspea (fun b => (hV0.r b).sp) b 0x44)
    (fun b => canRead_rw fun i hi => vfrw hz hV0 b 0x44 (by decide) i (by
      have : MemWidth.W32.bytes = 4 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [show (0x44 : Nat) = 68 from rfl, hV0.kindm b]
      rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide)
    fun V1 hV1 r1 m1 => ?_
  have hx8 : ∀ b, (V1 b).regs.read 8#5 = BitVec.ofNat 64 kind := fun b => by rw [r1 b, rws]
  have hr8 : ∀ b, ((V1 b).readReg .W32 (.gpr 8#5) == 0#64) = decide (kind = 0) := fun b => by
    simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      show ((8#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false, hx8 b]
    exact cbz_kind kind hk
  have hk1 : ∀ b (r : BitVec 5), r ≠ 8#5 → (V1 b).regs.read r = (W b).regs.read r := fun b r hr => by
    rw [r1 b, rwn _ _ hr]
  -- cbz w8, 0x1003340
  by_cases h0 : kind = 0
  · refine vR hz htl 0x22f0 (.cbz .W32 false (.gpr 8#5) 0x50#64) (fun b => (V1 b).regs) 0x1003340#64
      (fun b => (V1 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x22f0 (by decide) (by decide)) hV1
      (fun b => by rw [exec_cbz32, hr8 b, hV1.pc b, decide_eq_true h0]; rfl)
      (fun i hi => hV1.xi.low.1 i hi) (fun hf => hV1.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V2 hV2 r2 m2 _ => h V2 (by rw [if_pos h0]; exact hV2) (fun b r hr => by rw [r2 b]; exact hk1 b r hr)
        (fun b => by rw [m2 b, m1 b])
  refine vR hz htl 0x22f0 (.cbz .W32 false (.gpr 8#5) 0x50#64) (fun b => (V1 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x22f0 + 4))) (fun b => (V1 b).pstate) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (Q850.Seal.nl_29 0x22f0 (by decide) (by decide)) hV1
    (fun b => by rw [exec_cbz32, hr8 b, hV1.pc b, decide_eq_false h0]; rfl)
    (fun i hi => hV1.xi.low.1 i hi) (fun hf => hV1.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V2 hV2 r2 m2 _ => ?_
  -- cmp w8, #2
  refine vR hz htl 0x22f4 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x002#12 false) (fun b => (V2 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x22f4 + 4))) (fun _ => flagsWI .SUBS (BitVec.ofNat 64 kind) 0x002#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x22f4 (by decide) (by decide)) hV2
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, r2 b, hx8 b, hV2.pc b]; rfl)
    (fun i hi => hV2.xi.low.1 i hi) (fun _ => rfl) (fun _ => rfl) fun V3 hV3 r3 m3 p3 => ?_
  -- b.ne 0x1003394
  by_cases h1 : kind = 1
  · refine vR hz htl 0x22f8 (.bCond .NE 0x9c#64) (fun b => (V3 b).regs) 0x1003394#64 (fun b => (V3 b).pstate) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x22f8 (by decide) (by decide)) hV3
      (fun b => by
        rw [exec_bcond', p3 b, ne_kind kind hk, decide_eq_true (by omega), hV3.pc b]; rfl)
      (fun i hi => hV3.xi.low.1 i hi) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V4 hV4 r4 m4 _ => h V4 (by rw [if_neg h0, if_pos h1]; exact hV4)
        (fun b r hr => by rw [r4 b, r3 b, r2 b]; exact hk1 b r hr) (fun b => by rw [m4 b, m3 b, m2 b, m1 b])
  refine vR hz htl 0x22f8 (.bCond .NE 0x9c#64) (fun b => (V3 b).regs) 0x10032fc#64 (fun b => (V3 b).pstate) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x22f8 (by decide) (by decide)) hV3
    (fun b => by
      rw [exec_bcond', p3 b, ne_kind kind hk, decide_eq_false (by omega), hV3.pc b]; rfl)
    (fun i hi => hV3.xi.low.1 i hi) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V4 hV4 r4 m4 _ => h V4 (by rw [if_neg h0, if_neg h1]; exact hV4)
      (fun b r hr => by rw [r4 b, r3 b, r2 b]; exact hk1 b r hr) (fun b => by rw [m4 b, m3 b, m2 b, m1 b])

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecG3
/-!
# q850 Task B (vr_tag): `sealv`'s tag buffer (`0x1003340`-`0x1003354`) to `VG`

```
2340 ldr   x8, [sp, #24]        ; mt
2344 cmp   x8, #1
2348 mov   x24, x8
234c csinc x0, x8, xzr, hi
2350 bl    OPENSSL_malloc
2354 cbz   x0, 0x22e4           ; dead
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem mcT0 : Q850.Seal.MalCode 0x2350 0x2dd0#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- **`sealv`'s tag buffer**. -/
theorem vg_k0 (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {W : Bool → State} (hW : VSec H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs W)
    (hcr : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
      (vtagR kind vs ios))
    (h0 : kind = 0) {V : Bool → State}
    (hV : VAt H E C env p (vs.getD 0 0) kind s Y
      (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) 0x1003340#64
      (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) p.O p.Q
      (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
      (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
      (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
      (vs.getD 1 0 + ads.sum + ios.sum) V)
    (hreg : ∀ b (r : BitVec 5), r ≠ 8#5 → (V b).regs.read r = (W b).regs.read r)
    (hmem : ∀ b, (V b).mem = (W b).mem)
    (h : ∀ tb V', VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs V' →
      TReach k (fun b => TokStop (s b)) V' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  obtain ⟨-, bt, -, -⟩ := vbnds hz hp
  simp only [maxLen] at bt
  have hV0 := vat_pc hV (show (0x1003340#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x2340) by decide)
  have hfrV : ∀ b a, VFr p a → (V b).mem.read8 a = (W b).mem.read8 a := fun b a _ => by rw [hmem b]
  -- ldr x8, [sp, #24]
  refine vL hz htl 0x2340 .W64 .X64 8#5 (.Offset .sp 0x18#64) (vq p + BitVec.ofNat 64 0x18)
    (BitVec.ofNat 64 (vs.getD 2 0)) rfl (by decide) (by decide) (Q850.Seal.nl_29 0x2340 (by decide) (by decide)) rfl
    (by decide) hV0 (fun b => vspal hz (fun b => (hV0.r b).sp) b _) (fun b => vspea (fun b => (hV0.r b).sp) b 0x18)
    (fun b => canRead_rw (vfrw hz hV0 b 0x18 (by decide)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [hmem b, (hW.loc b).m18, if_pos h0])
    fun V1 hV1 r1 m1 => ?_
  have hx8 : ∀ b, (V1 b).regs.read 8#5 = BitVec.ofNat 64 (vs.getD 2 0) := fun b => by rw [r1 b, rws]
  -- cmp x8, #1
  refine vR hz htl 0x2344 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 1#12 false) (fun b => (V1 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2344 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 (vs.getD 2 0)) ((1#12 : BitVec 12).zeroExtend 64)) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2344 (by decide) (by decide)) hV1
    (fun b => by rw [exec_cmpi _ _ _ rfl, hx8 b, hV1.pc b, pc4])
    (fun i hi => hV1.xi.low.1 i hi) (fun _ => rfl) (fun _ => rfl) fun V2 hV2 r2 m2 p2 => ?_
  -- mov x24, x8
  refine vR hz htl 0x2348 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 8#5) .LSL 0)
    (fun b => (V2 b).regs.write 24#5 (BitVec.ofNat 64 (vs.getD 2 0))) (BitVec.ofNat 64 (0x1001000 + (0x2348 + 4)))
    (fun b => (V2 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2348 (by decide) (by decide)) hV2
    (fun b => by rw [exec_movx _ _ _ rfl rfl, r2 b, hx8 b, hV2.pc b, pc4])
    (pubR (R := fun b => (V2 b).regs) (fun i hi => hV2.xi.low.1 i hi) 24#5 _)
    (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 p3 => ?_
  -- csinc x0, x8, xzr, hi
  refine vR hz htl 0x234c (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 8#5) .xzr .HI)
    (fun b => (V3 b).regs.write 0#5 (BitVec.ofNat 64 (max (vs.getD 2 0) 1)))
    (BitVec.ofNat 64 (0x1001000 + (0x234c + 4))) (fun b => (V3 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x234c (by decide) (by decide)) hV3
    (fun b => by
      have hx : (V3 b).regs.read 8#5 = BitVec.ofNat 64 (vs.getD 2 0) := by
        rw [r3 b, rwn _ _ (by decide), r2 b, hx8 b]
      rw [exec_csincz _ _ _ _ rfl rfl, p3 b, p2 b, hx, Q850.Seal.csinc_max _ (by omega), hV3.pc b, pc4])
    (pubR (R := fun b => (V3 b).regs) (fun i hi => hV3.xi.low.1 i hi) 0#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V4 hV4 r4 m4 _ => ?_
  -- bl OPENSSL_malloc
  have hcr0 : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
      [oReq (vs.getD 2 0)] := by
    have := hcr; unfold vtagR at this; rwa [if_neg (by omega)] at this
  obtain ⟨-, cP, cC, cB, cR⟩ := cr_pop hcr0 0#64
  refine vat_mal hz (M := fun a => ∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs, InRange e.1 e.2 a)
    (fun a h => secU_live hz (lr_of_vr (hV4.r false)) h) htl mcT0 hV4
    (fun b => by rw [r4 b, rws]) (by omega) ⟨cP, cC, cB, cR⟩ fun tb U hU hUf hi8 hin hie => ?_
  have hcr2 := (cr_pop hcr0 tb).1
  obtain ⟨e1, e2, e3⟩ := cost3 (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
    tb (vs.getD 2 0) p.b p.n p.t
  rw [e1, e2, e3] at hU
  have ht0 : tb ≠ 0#64 := fun e => by rw [e] at hi8; simp at hi8
  -- cbz x0 (not taken)
  refine vR hz htl 0x2354 (.cbz .W64 false (.gpr 0#5) 0xffffffffffffff90#64) (fun b => (U b).regs)
    0x1003358#64 (fun b => (U b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2354 (by decide) (by decide)) hU
    (fun b => by rw [exec_cbz64 _ _ _ rfl, (hUf b).1, if_neg ht0, hU.pc b]; rfl)
    (fun i hi => hU.xi.low.1 i hi) (fun hf => hU.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V5 hV5 r5 m5 _ => ?_
  -- the facts
  have eT : uTag kind vs tb = [(tb, vs.getD 2 0)] := by unfold uTag; rw [if_neg (by omega)]
  have eL : lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb) =
      lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
        [Q850.Seal.blk tb (vs.getD 2 0)] := by rw [eT, la_snoc]
  have hmk : ∀ b a, (InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) a ∨
      VFr p a) → (V5 b).mem.read8 a = (W b).mem.read8 a := fun b a ha => by
    rw [m5 b, (hUf b).2.2.1 a ha, m4 b, m3 b, m2 b, m1 b, hmem b]
  have hrg : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 24#5 →
      (V5 b).regs.read r = (W b).regs.read r := fun b r h1 h2 h3 => by
    rw [r5 b, (hUf b).2.1 r h1 h2, r4 b, rwn _ _ (fun e => by subst e; simp at h1), r3 b, rwn _ _ h3, r2 b, r1 b,
      rwn _ _ (fun e => by subst e; simp at h1), hreg b r (fun e => by subst e; simp at h1)]
  have hr5 : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b)
      (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
        [Q850.Seal.blk tb (vs.getD 2 0)]) _ _ _ _ _ _ (V5 b) := fun b => lr_of_vr (hV5.r b)
  have hl := (hW.loc false).libs
  have hlo := (hW.loc false).lobs
  refine h tb V5 ⟨?_, ?_, fun b => vloc_congr hz (hr5 b) (hmk b) (hW.loc b),
    fun b => vin_congr hz (hr5 b) hl hlo (fun a ha => hmk b a (Or.inl ha)) (hW.inb b),
    fun b => (hrg b 19#5 (by decide) (by decide) (by decide)).trans (hW.x19 b),
    fun b => (hrg b 20#5 (by decide) (by decide) (by decide)).trans (hW.x20 b),
    fun b => (hrg b 23#5 (by decide) (by decide) (by decide)).trans (hW.x23 b), fun b => ?_, fun b => ?_,
    fun _ b => ?_, fun h2 => absurd h2 (by omega), fun h1 => absurd h1 (by omega), fun _ => ⟨hi8, hin, hie⟩⟩
  · rw [eL, if_pos h0, if_neg (by omega), List.append_nil, if_neg (by omega), Nat.add_zero]
    exact hV5
  · rw [eL, if_neg (by omega)]; exact hcr2
  · rw [if_neg (by omega), r5 b, (hUf b).2.1 24#5 (by decide) (by decide), r4 b, rwn _ _ (by decide), r3 b, rws]
  · rw [if_pos h0, r5 b]; exact (hUf b).1
  · rw [m5 b]; exact (hUf b).2.2.2

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecG4
/-!
# q850 Task B (vr_tag): `openvd`'s tag (`0x10032fc`-`0x100333c`) and `openv`'s `mov x25, xzr` (`0x1003394`)

```
22fc cmp   x24, #1
2300 csinc x0, x24, xzr, hi
2304 bl    OPENSSL_malloc
2308 cbz   x0, 0x22e4           ; dead
230c mov   x25, x0
2310 mov   x26, x0
2314 mov   x27, x24
2318 ...   read loop (x26 cursor, x27 rest) → 0x2398, short → 0x233c b 0x221c (exit(2))
2394 mov   x25, xzr             ; openv
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem mcT2 : Q850.Seal.MalCode 0x2304 0x2e1c#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem rcT2 : VRLCode 0x2318 26#5 27#5 0x80#64 0xba60#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- **`openvd`'s tag**. -/
theorem vg_k2 (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {W : Bool → State} (hW : VSec H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs W)
    (hcr : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
      (vtagR kind vs ios))
    (h2 : kind = 2) {V : Bool → State}
    (hV : VAt H E C env p (vs.getD 0 0) kind s Y
      (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) 0x10032fc#64
      (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) p.O p.Q
      (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
      (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
      (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
      (vs.getD 1 0 + ads.sum + ios.sum) V)
    (hreg : ∀ b (r : BitVec 5), r ≠ 8#5 → (V b).regs.read r = (W b).regs.read r)
    (hmem : ∀ b, (V b).mem = (W b).mem)
    (h : ∀ tb V', VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs V' →
      TReach k (fun b => TokStop (s b)) V' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  obtain ⟨-, bt, -, -⟩ := vbnds hz hp
  simp only [maxLen] at bt
  have hV0 := vat_pc hV (show (0x10032fc#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x22fc) by decide)
  have hx24 : ∀ b, (V b).regs.read 24#5 = BitVec.ofNat 64 (vs.getD 2 0) := fun b => by
    rw [hreg b 24#5 (by decide), hW.x24 b, if_pos h2]
  -- cmp x24, #1
  refine vR hz htl 0x22fc (.addSubImm .W64 .SUBS .xzr (.gpr 24#5) 1#12 false) (fun b => (V b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x22fc + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 (vs.getD 2 0)) ((1#12 : BitVec 12).zeroExtend 64)) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x22fc (by decide) (by decide)) hV0
    (fun b => by rw [exec_cmpi _ _ _ rfl, hx24 b, hV0.pc b, pc4])
    (fun i hi => hV0.xi.low.1 i hi) (fun _ => rfl) (fun _ => rfl) fun V1 hV1 r1 m1 p1 => ?_
  -- csinc x0, x24, xzr, hi
  refine vR hz htl 0x2300 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 24#5) .xzr .HI)
    (fun b => (V1 b).regs.write 0#5 (BitVec.ofNat 64 (max (vs.getD 2 0) 1)))
    (BitVec.ofNat 64 (0x1001000 + (0x2300 + 4))) (fun b => (V1 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2300 (by decide) (by decide)) hV1
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl, p1 b, r1 b, hx24 b, Q850.Seal.csinc_max _ (by omega), hV1.pc b, pc4])
    (pubR (R := fun b => (V1 b).regs) (fun i hi => hV1.xi.low.1 i hi) 0#5 _)
    (fun hf => hV1.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V2 hV2 r2 m2 _ => ?_
  -- bl OPENSSL_malloc
  have hcr0 : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
      [oReq (vs.getD 2 0)] := by
    have := hcr; unfold vtagR at this; rwa [if_neg (by omega)] at this
  obtain ⟨-, cP, cC, cB, cR⟩ := cr_pop hcr0 0#64
  refine vat_mal hz (M := fun a => ∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs, InRange e.1 e.2 a)
    (fun a h => secU_live hz (lr_of_vr (hV2.r false)) h) htl mcT2 hV2
    (fun b => by rw [r2 b, rws]) (by omega) ⟨cP, cC, cB, cR⟩ fun tb U hU hUf hi8 hin hie => ?_
  have hcr2 := (cr_pop hcr0 tb).1
  obtain ⟨e1, e2, e3⟩ := cost3 (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
    tb (vs.getD 2 0) p.b p.n p.t
  rw [e1, e2, e3] at hU
  have ht0 : tb ≠ 0#64 := fun e => by rw [e] at hi8; simp at hi8
  have hU0 : ∀ b, (U b).regs.read 0#5 = tb := fun b => (hUf b).1
  have hUk : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → (U b).regs.read r = (V b).regs.read r :=
    fun b r h1 h2 => by
      rw [(hUf b).2.1 r h1 h2, r2 b, rwn _ _ (fun e => by subst e; simp at h1), r1 b]
  -- cbz x0 (not taken)
  refine vR hz htl 0x2308 (.cbz .W64 false (.gpr 0#5) 0xffffffffffffffdc#64) (fun b => (U b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2308 + 4))) (fun b => (U b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2308 (by decide) (by decide)) hU
    (fun b => by rw [exec_cbz64 _ _ _ rfl, hU0 b, if_neg ht0, hU.pc b, pc4])
    (fun i hi => hU.xi.low.1 i hi) (fun hf => hU.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V3 hV3 r3 m3 _ => ?_
  -- mov x25, x0
  refine vR hz htl 0x230c (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (U b).regs.write 25#5 tb) (BitVec.ofNat 64 (0x1001000 + (0x230c + 4)))
    (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x230c (by decide) (by decide)) hV3
    (fun b => by rw [exec_movx _ _ _ rfl rfl, r3 b, hU0 b, hV3.pc b, pc4])
    (pubR (R := fun b => (U b).regs) (fun i hi => hU.xi.low.1 i hi) 25#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [r3 b, rwn _ _ (by decide)]) fun V4 hV4 r4 m4 _ => ?_
  -- mov x26, x0
  refine vR hz htl 0x2310 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (V4 b).regs.write 26#5 tb) (BitVec.ofNat 64 (0x1001000 + (0x2310 + 4)))
    (fun b => (V4 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2310 (by decide) (by decide)) hV4
    (fun b => by rw [exec_movx _ _ _ rfl rfl, r4 b, rwn _ _ (by decide), hU0 b, hV4.pc b, pc4])
    (pubR (R := fun b => (V4 b).regs) (fun i hi => hV4.xi.low.1 i hi) 26#5 _)
    (fun hf => hV4.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V5 hV5 r5 m5 _ => ?_
  -- mov x27, x24
  have h24 : ∀ b, (V5 b).regs.read 24#5 = BitVec.ofNat 64 (vs.getD 2 0) := fun b => by
    rw [r5 b, rwn _ _ (by decide), r4 b, rwn _ _ (by decide), hUk b 24#5 (by decide) (by decide), hx24 b]
  refine vR hz htl 0x2314 (.logicalShift .W64 .ORR (.gpr 27#5) .xzr (.gpr 24#5) .LSL 0)
    (fun b => (V5 b).regs.write 27#5 (BitVec.ofNat 64 (vs.getD 2 0))) (BitVec.ofNat 64 (0x1001000 + 0x2318))
    (fun b => (V5 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2314 (by decide) (by decide)) hV5
    (fun b => by rw [exec_movx _ _ _ rfl rfl, h24 b, hV5.pc b, pc4])
    (pubR (R := fun b => (V5 b).regs) (fun i hi => hV5.xi.low.1 i hi) 27#5 _)
    (fun hf => hV5.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V6 hV6 r6 m6 _ => ?_
  -- the read loop
  have hbl : ∀ a, InRange tb (vs.getD 2 0) a →
      InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
        [Q850.Seal.blk tb (vs.getD 2 0)]) a :=
    fun a ha => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
      unfold Q850.Seal.blk InRange at *; simp only at *; rw [hie]; omega⟩
  refine vat_rd hz (M := fun a => ∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs, InRange e.1 e.2 a)
    (fun a h => (secU_live hz (lr_of_vr (hV.r false)) h).imp (fun h' => inLive_app_l h') id) htl rcT2
    (by decide) hin hbl hV6
    (fun b => by rw [r6 b, rwn _ _ (by decide), r5 b, rws]) (fun b => by rw [r6 b, rws]) ?_ ?_
  · intro V7 hV7 hD
    have hV7' := vat_smono
      (S' := secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [(tb, vs.getD 2 0)])) hV7
      ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha =>
        ha.elim Or.inl fun h => Or.inr (h.elim (fun ⟨e, he, hea⟩ => ⟨e, List.mem_append_left _ he, hea⟩)
          fun h' => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h'⟩)⟩
    have eT : uTag kind vs tb = [(tb, vs.getD 2 0)] := by unfold uTag; rw [if_neg (by omega)]
    have eL : lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb) =
        lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk tb (vs.getD 2 0)] := by rw [eT, la_snoc]
    have hr7 : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b)
        (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk tb (vs.getD 2 0)]) _ _ _ _ _ _ (V7 b) := fun b => lr_of_vr (hV7.r b)
    have hk7 : ∀ b a, (InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) a ∨
        VFr p a) → ¬ InRange tb (vs.getD 2 0) a ∧ ¬ stackBelow p.stackLo (vq p) a := fun b a ha => by
      rcases ha with ha | ha
      · refine ⟨fun h' => lblk_disj hz (hr7 b) ha _ (List.mem_singleton_self _) (by
          unfold Q850.Seal.blk InRange at *; simp only at *; rw [hie]; omega), fun hs => ?_⟩
        obtain ⟨e, he, hea⟩ := ha
        have hno := ((hr7 b).lx e (List.mem_append_left _ he) a hea).2.1
        exact hno ((lfv hz).2.1 _ (scr_belowV hz hs)).1
      · refine ⟨fun h' => vfr_nblk hz (hr7 b) ha (hbl a h'), fun hs => ?_⟩
        have := (vfr_facts hz ha).2.2.2
        unfold stackBelow at hs; omega
    have hmk : ∀ b a, (InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) a ∨
        VFr p a) → (V7 b).mem.read8 a = (W b).mem.read8 a := fun b a ha => by
      obtain ⟨n1, n2⟩ := hk7 b a ha
      rw [(hD b).2.2.1 a n1 n2, m6 b, m5 b, m4 b, m3 b, (hUf b).2.2.1 a ha, m2 b, m1 b, hmem b]
    have hrg : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 25#5 → r ≠ 26#5 → r ≠ 27#5 →
        (V7 b).regs.read r = (W b).regs.read r := fun b r h1 h2 h3 h4 h5 => by
      rw [(hD b).1 r h1 h2 h4 h5, r6 b, rwn _ _ h5, r5 b, rwn _ _ h4, r4 b, rwn _ _ h3, hUk b r h1 h2,
        hreg b r (fun e => by subst e; simp at h1)]
    have h25 : ∀ b, (V7 b).regs.read 25#5 = tb := fun b => by
      rw [(hD b).1 25#5 (by decide) (by decide) (by decide) (by decide), r6 b, rwn _ _ (by decide), r5 b,
        rwn _ _ (by decide), r4 b, rws]
    have hpre : ∀ b, readLe (V7 b).mem (tb - 8#64) 8 = max (vs.getD 2 0) 1 := fun b => by
      obtain ⟨hbb, hbn⟩ := vblk_bnd hz (hr7 b) (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨-, pp2⟩ := Q850.Seal.blk_parts0 hbb
      rw [← (hUf b).2.2.2]
      refine readLe_congr fun i hi => ?_
      have hp1 := pp2 i hi
      have hno := (hbn _ hp1.1).1
      rw [(hD b).2.2.1 _ hp1.2 (fun hs => hno ((lfv hz).2.1 _ (scr_belowV hz hs)).1), m6 b, m5 b, m4 b, m3 b]
    have hl := (hW.loc false).libs
    have hlo := (hW.loc false).lobs
    refine h tb V7 ⟨?_, ?_, fun b => vloc_congr hz (hr7 b) (hmk b) (hW.loc b),
      fun b => vin_congr hz (hr7 b) hl hlo (fun a ha => hmk b a (Or.inl ha)) (hW.inb b),
      fun b => (hrg b 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hW.x19 b),
      fun b => (hrg b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hW.x20 b),
      fun b => (hrg b 23#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hW.x23 b),
      fun b => ?_, fun b => ?_, fun _ b => hpre b, fun _ b => blkOk_of (hpre b) (hD b).2.2.2,
      fun h1 => absurd h1 (by omega), fun _ => ⟨hi8, hin, hie⟩⟩
    · rw [eL, if_neg (show kind ≠ 0 by omega), if_pos h2, eT, if_pos h2]
      exact vat_pc hV7' (by decide)
    · rw [eL, if_neg (show kind ≠ 1 by omega)]; exact hcr2
    · rw [if_neg (show kind ≠ 1 by omega), (hD b).1 24#5 (by decide) (by decide) (by decide) (by decide), r6 b,
        rwn _ _ (by decide)]
      exact h24 b
    · rw [if_neg (show kind ≠ 0 by omega)]; exact h25 b
  · intro d V7 hd hV7
    refine vjmp hz htl 0x233c 0xfffffffffffffee0#64 rfl (by decide) (by decide)
      (Q850.Seal.nl_29 0x233c (by decide) (by decide)) hV7 fun V' hV' => ?_
    refine vexit2 hz (M := fun a => (∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs, InRange e.1 e.2 a) ∨
      InRange tb d a) (fun a ha => ?_) (vat_pc hV' (by decide))
    rcases ha with h' | h'
    · exact (secU_live hz (lr_of_vr (hV.r false)) h').2
    · obtain ⟨e, he, hea⟩ := hbl a (by unfold InRange at *; omega)
      exact ((hV7.r false).lx e he a hea).2.2

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecG5
/-!
# q850 Task B (vr_tag): **`vr_tag_pf`** (`VSec` + the requests → `VG`)

`openv` (`kind = 1`): `2394 mov x25, xzr` → `0x1003398`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem bok_mem {w0 w1 : State} {u : BitVec 64} {m : Nat} {bs : Bytes} (h : w1.mem = w0.mem)
    (hb : Q850.Seal.BlkOk w0 u m bs) : Q850.Seal.BlkOk w1 u m bs :=
  ⟨by rw [h]; exact hb.pre, by rw [h]; exact hb.bytes⟩

theorem vin_mem {nl : Nat} {ads ios : List Nat} {nb : BitVec 64} {abs ibs : List (BitVec 64)} {s0 w0 w1 : State}
    (h : w1.mem = w0.mem) (hI : VIn p nl ads ios nb abs ibs s0 w0) : VIn p nl ads ios nb abs ibs s0 w1 :=
  ⟨bok_mem h hI.kn, fun i h1 h2 => bok_mem h (hI.ka i h1 h2), fun i h1 h2 => bok_mem h (hI.ki i h1 h2)⟩

/-- **The tag buffer** (`0x10032ec` to `0x1003358`/`0x1003398`). -/
theorem vr_tag_pf (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {W : Bool → State}
    (hW : VSec H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs W)
    (hcr : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
      (vtagR kind vs ios))
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (h : ∀ tb V, VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hk := hz.hF.kle
  refine vg_disp hz (fun a ha => Or.inl (Or.inr ha)) hW.va fun V hV hreg hmem => ?_
  by_cases h0 : kind = 0
  · rw [if_pos h0] at hV
    exact vg_k0 hz hp hW hcr h0 hV hreg hmem h
  by_cases h1 : kind = 1
  · rw [if_neg h0, if_pos h1] at hV
    have hV0 := vat_pc hV (show (0x1003394#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x2394) by decide)
    -- mov x25, xzr
    refine vR hz htl 0x2394 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr .xzr .LSL 0)
      (fun b => (V b).regs.write 25#5 0#64) 0x1003398#64 (fun b => (V b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2394 (by decide) (by decide)) hV0
      (fun b => by rw [exec_movxz _ _ rfl, hV0.pc b]; rfl)
      (pubR (R := fun b => (V b).regs) (fun i hi => hV0.xi.low.1 i hi) 25#5 _)
      (fun hf => hV0.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V1 hV1 r1 m1 _ => ?_
    have eT : uTag kind vs 0#64 = [] := by unfold uTag; rw [if_pos h1]
    have hm1 : ∀ b, (V1 b).mem = (W b).mem := fun b => by rw [m1 b, hmem b]
    have hrg : ∀ b (r : BitVec 5), r ≠ 8#5 → r ≠ 25#5 → (V1 b).regs.read r = (W b).regs.read r :=
      fun b r h8 h25 => by rw [r1 b, rwn _ _ h25, hreg b r h8]
    refine h 0#64 V1 ⟨?_, ?_, fun b => by rw [hm1 b]; exact hW.loc b, fun b => vin_mem (hm1 b) (hW.inb b),
      fun b => (hrg b 19#5 (by decide) (by decide)).trans (hW.x19 b),
      fun b => (hrg b 20#5 (by decide) (by decide)).trans (hW.x20 b),
      fun b => (hrg b 23#5 (by decide) (by decide)).trans (hW.x23 b), fun b => ?_, fun b => ?_,
      fun h' => absurd h1 h', fun h' => absurd h' (by omega), fun _ => rfl, fun h' => absurd h1 h'⟩
    · rw [eT, List.append_nil, if_neg h0, if_neg (show kind ≠ 2 by omega), List.append_nil,
        if_neg (show kind ≠ 2 by omega), Nat.add_zero]
      exact hV1
    · rw [eT, List.append_nil, if_pos h1]; exact hcr
    · rw [if_pos h1, hrg b 24#5 (by decide) (by decide), hW.x24 b, if_neg (show kind ≠ 2 by omega)]
    · rw [if_neg h0, r1 b, rws]
  · have h2 : kind = 2 := by omega
    rw [if_neg h0, if_neg h1] at hV
    exact vg_k2 hz hp hW hcr h2 hV hreg hmem h

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA1
/-!
# q850 Task B (vr_aead): the slot's context and table, and `LR` across an AEAD API call

* `vsq2`: the slot's public entry (live, not cleared).
* `vc_at`: a context represented at the token's entry is still represented at `VF`.
* `vtab`: the slot table at a body state (the table pointer, the slot's entry = the context's address).
* `vck`: contexts kept across a change confined off `p.L`'s other context objects.
* `lr_api` (GENERIC): `LR` across an API call (`HeapCallPost` whose extra footprint is in the body's
  blocks, the scratch stack, the queue's statics and blocks, or the slot's context object).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vsq2 (hz : VEnv k H E C env p s Y kind vs j) :
    ∃ y, p.slots[vs.getD 0 0]? = some (some y) ∧ y ∈ p.ctxs ∧ Q850.Seal.sq p (vs.getD 0 0) = y.q ∧
      y.zeroed = false ∧ vs.getD 0 0 < p.slots.length := by
  obtain ⟨y, hy, hc, hq⟩ := vsq hz
  have h := hz.hF.sok.2
  unfold entB at h
  rw [hy] at h
  refine ⟨y, hy, hc, hq, ?_, hz.hF.sok.1⟩
  cases e : y.zeroed
  · rfl
  · simp [e] at h

theorem slot_others (hz : VEnv k H E C env p s Y kind vs j) {a : BitVec 64} (h : slot p a) : env.others a := by
  rcases lp_facts hz (Lx := []) (ca := 0) (cn := 0) (Or.inr (Or.inr h)) with h1 | ⟨e, he, -⟩
  · exact h1.1
  · simp at he

/-- A context represented at the token's entry is still represented at `VF`. -/
theorem vc_at (hz : VEnv k H E C env p s Y kind vs j) (b : Bool) {x : SlotPub}
    (hx : x ∈ p.ctxs) {c : Ctx} (hc : C env x.q c (s b)) : C env x.q c (Y b) := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  refine hz.hC.frame env _ c (s b) (Y b) hc fun a ha => hz.hF.w.fr b a fun h => ?_
  have hno := (hLo a (hCx x hx a ha)).1
  rcases h with h | h | h
  · exact hno (hSc a h).1
  · exact hno (slot_others hz h)
  · exact hno (hSc a h).1

/-- The slot table at a body state. -/
theorem vtab (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx O' Q' bb nn tt c w) (hok : EnvOk w) {y : SlotPub}
    (hy : p.slots[vs.getD 0 0]? = some (some y)) :
    w.mem.read64 slotsAddr = p.tab ∧ w.mem.canRead slotsAddr 8 = true ∧
    w.mem.read64 (p.tab + BitVec.ofNat 64 (16 * vs.getD 0 0)) = y.q ∧
    RwN w.mem (p.tab + BitVec.ofNat 64 (16 * vs.getD 0 0)) 8 ∧ vs.getD 0 0 < 2 ^ 59 := by
  obtain ⟨y', hy', hyc, hq, -, hsi⟩ := vsq2 hz
  rw [hy] at hy'; cases hy'
  have hd := tokEntry_drvMem hz.he b
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, dLe, -, dEnt, -⟩ := tokEntry_drvMem hz.he b
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s b) dH
  have hcap : p.cap ≠ 0 := by omega
  have htb := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
  have ht48 := (hl.2 _ htb.1).1
  simp only at ht48
  have hcb := dB.2.2.2.2.1 y hyc
  have hn := Q850.Seal.bfp_not hz.hH hd (vsq_live hz b)
  have eA : ∀ j, j < 16 → p.tab + BitVec.ofNat 64 (16 * vs.getD 0 0) + BitVec.ofNat 64 j =
      p.tab + BitVec.ofNat 64 (16 * vs.getD 0 0 + j) := fun j _ => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨?_, canRead_rw fun i hi => hok.2.1 _ (wimg_slots i (by omega)), ?_, fun i hi => ?_, by omega⟩
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, ← (tokEntry_drvMem hz.he b).2.2.2.2.2.2.2.2.1]
    exact readLe_congr fun i hi => vglob hz hr _ (kept_in _ _ (by decide) _
      (inRange_off _ _ _ hi (by decide)))
  · have hey : p.slots[vs.getD 0 0]'hsi = some y := by
      rw [List.getElem?_eq_getElem hsi] at hy; exact Option.some.inj hy
    have he := dEnt (vs.getD 0 0) hsi
    rw [hey] at he
    apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, ← he.1]
    refine readLe_congr fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hin : InRange (p.tab, 16 * p.cap).1 (p.tab, 16 * p.cap).2
        (p.tab + BitVec.ofNat 64 (16 * vs.getD 0 0 + j)) :=
      inRange_off _ _ _ (by omega) (by simp only; omega)
    have hL : InLive p.L (p.tab + BitVec.ofNat 64 (16 * vs.getD 0 0 + j)) := ⟨_, htb.1, hin⟩
    refine ((vfr hz hr).1 _ ?_).2.2
    rintro (h | h)
    · exact ((lfv hz).1 _ hL).1 (slot_others hz h)
    · refine hn.2.2.1 _ hL (notInO dB hl.1 htb.1 htb.2 hin) (fun hc => ?_) h
      rw [hq] at hc
      have hne : (p.tab, 16 * p.cap) ≠ ctxBlock y := fun e => by
        have := congrArg Prod.snd e
        simp only [ctxBlock, ctxSize] at this
        omega
      exact live_disj hl.1 htb.1 hcb.1 hne _ hin (Q850.Seal.ctx_inBlock (hl.2 _ hcb.1).1 hc)
  · have hl' := hz.hH.live env _ _ _ _ _ _ hr.inv
    rw [eA i (by omega)]
    exact ((hl'.2 _ (List.mem_append_left _ htb.1)).2 _
      (inRange_off _ _ _ (by omega) (by simp only; omega))).1

/-- Contexts other than the slot's are kept across a change confined off their objects; the slot's
by `hck`. -/
theorem vck (hz : VEnv k H E C env p s Y kind vs j) (b : Bool) {w v : State}
    {X : BitVec 64 → Prop}
    (hX : ∀ a, InLive p.L a → ¬ InLive p.O a → ¬ CtxObj (Q850.Seal.sq p (vs.getD 0 0)) a → ¬ X a)
    (hkp : ∀ a, ¬ X a → v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a ∧
      v.mem.read8 a = w.mem.read8 a)
    (hck : ∀ c, C env (Q850.Seal.sq p (vs.getD 0 0)) c w → C env (Q850.Seal.sq p (vs.getD 0 0)) c v) :
    ∀ x ∈ p.ctxs, ∀ c, C env x.q c w → C env x.q c v := by
  intro x hx c hc
  obtain ⟨y, -, hyc, hq, -, -⟩ := vsq2 hz
  have hd := tokEntry_drvMem hz.he b
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s b) hd.2.2.1
  have hxo := slot_obj hz.hH hd hx
  by_cases hxy : x.q = y.q
  · rw [hxy, ← hq] at hc ⊢; exact hck c hc
  · have hyo := slot_obj hz.hH hd hyc
    refine hz.hC.frame env x.q c w v hc fun a ha => hkp a (hX a ⟨_, hxo.2.1, (hxo.2.2.2.2 a ha).1⟩
      (ctxObj_live hz.hH hd hx ha).2 ?_)
    rw [hq]
    exact ctxObj_other hl.1 hyo.2.1 hyo.2.2.2.1 hxo.2.1
      (fun e => hxy (by
        have e1 : x.q - 8#64 = y.q - 8#64 := congrArg Prod.fst e
        simpa using e1)) (hxo.2.2.2.2 a ha).1

/-- **`LR` across an API call** (GENERIC). -/
theorem lr_api (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {Lx : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {w v : State}
    (hr : LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O Q' bb nn tt c w)
    (hsp : ∀ a, stackBelow p.stackLo w.sp a → DrvScratch p a)
    {X : BitVec 64 → Prop}
    (hX : ∀ a, X a → InLive Lx a ∨ DrvScratch p a ∨ ErrStatic a ∨ InLive p.O a ∨
      CtxObj (Q850.Seal.sq p (vs.getD 0 0)) a)
    (hp : HeapCallPost env (p.L ++ Lx) p.stackLo X (fun _ => False) w v)
    {Lx' O'' : Live} {Q'' : List (BitVec 32)} {bb' nn' tt' : Nat}
    (hi : H env (p.L ++ Lx') p.R bb' nn' tt' v) (he : E env O'' Q'' v)
    (hlx : ∀ e ∈ Lx', ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a)
    (hek : EnvKept w v)
    (hck : ∀ c, C env (Q850.Seal.sq p (vs.getD 0 0)) c w → C env (Q850.Seal.sq p (vs.getD 0 0)) c v) :
    LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx' O'' Q'' bb' nn' tt' c v := by
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hFp : ∀ a, HeapCallFp env (p.L ++ Lx) p.stackLo w X a →
      Q850.Seal.BFp env p (Q850.Seal.sq p (vs.getD 0 0)) a := fun a h => by
    rcases h with h | h | h | h | h
    · exact Or.inl ⟨fun h' => h.1 (Q850.Seal.inLive_l h'), h.2.1, h.2.2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (hsp a h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hX a h with h | h | h | h | h
      · exact Or.inl ⟨(hLx a h).2.2, (hLx a h).1, (hLx a h).2.1⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hfs : v.os.fs = w.os.fs := hp.2.2.2.2.1
  refine ⟨hi, he, hlx, memFrame_mono (memFrame_trans hr.mf hp.2.1) fun a ha => ?_, ?_,
    envKept_trans hr.ek hek, fun x hx c h => ?_,
    by rw [hfs]; exact hr.stdin, by rw [hfs]; exact hr.entries, fun fd h => by rw [hfs]; exact hr.fds fd h,
    by rw [hfs]; exact hr.fd0, hr.cle, ⟨hp.2.2.2.1.trans hr.osk.1, hp.2.2.2.2.2.2.1.trans hr.osk.2.1,
      hp.2.2.2.2.2.2.2.1.trans hr.osk.2.2.1, hp.2.2.2.2.2.2.2.2.1.trans hr.osk.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · rcases ha with h | h
    · exact h
    · exact hFp a h
  · intro a ha
    have h1 := hr.pk a ha
    rcases ha with ha | ha | ha
    · have h2 := hp.2.2.1 a (Or.inl ha)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hek.2.1 a ha
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.2.2.1 a (Or.inr ⟨Q850.Seal.inLive_l ha, id⟩)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · refine vck hz b (X := HeapCallFp env (p.L ++ Lx) p.stackLo w X) (fun a hL hnO hnc hF => ?_)
      (fun a ha => hp.2.1 a ha) hck x hx c (hr.ck x hx c h)
    rcases hF with h | h | h | h | h
    · exact h.1 (Q850.Seal.inLive_l hL)
    · exact (hLo a hL).2 (heapStatic_image h)
    · exact (hLo a hL).1 (hSc a (hsp a h)).1
    · exact (hLo a hL).2 (errno_image h)
    · rcases hX a h with h | h | h | h | h
      · exact (hLx a h).2.2 hL
      · exact (hLo a hL).1 (hSc a h).1
      · exact (hLo a hL).2 (errStatic_image h)
      · exact hnO h
      · exact hnc h

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA2
/-!
# q850 Task B (vr_aead): `ldp`/`stp` in `do_vec`'s frame under `VAt`; the call's entry data

* `vLdp`: `ldp xd1, xd2, [sp, #cc]` of two values common to both runs.
* `vStp`: `stp xa, xc, [sp, #cc]` of two values common to both runs into the frame's cells.
* `vEntry kind`, `vRet kind`: the API function and the return address; `vArgs`: the argument
  list (as the shapes list them); `vMem`: the frame stores before the call (the result cell
  `[x29-56] := 0`, the stack arguments).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `ldp xd1, xd2, [sp, #cc]` of two common values under `VAt`. -/
theorem vLdp (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (htl : TokLike St) (o : Nat) (d1 d2 : BitVec 5) (cc : Nat) (v1 v2 : BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp (BitVec.ofNat 64 cc))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hd1 : (d1 == 31#5) = false) (hd2 : (d2 == 31#5) = false) (h1 : d1 ≠ 29#5) (h2 : d2 ≠ 29#5)
    (hcc : cc + 16 ≤ 0xf0)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hv1 : ∀ b, (T b).mem.read64 (vq p + BitVec.ofNat 64 cc) = v1)
    (hv2 : ∀ b, (T b).mem.read64 (vq p + BitVec.ofNat 64 (cc + 8)) = v2)
    (h : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + (o + 4))) Lx O' Q' bb nn tt c V →
      (∀ b, (V b).regs = ((T b).regs.write d1 v1).write d2 v2) → (∀ b, (V b).mem = (T b).mem) →
      TReach k St V Q) :
    TReach k St T Q := by
  have hsp : ∀ b, (T b).sp = vq p := fun b => (hW.r b).sp
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + o)) o d1 d2 _ (vq p + BitVec.ofNat 64 cc) (fun _ => v1)
    (fun _ => v2) hdec rfl ho h4 hd1 hd2 hW.xi.good hW.pc
    (fun b => not_stop htl (hW.xi.good b).2.1 (by rw [hW.pc b]; exact hnl.1) (by rw [hW.pc b]; exact hnl.2))
    (fun b => vspal hz hsp b _) (fun b => vspea hsp b cc) (fun b => vfrw hz hW b cc (by omega))
    (fun b => by rw [q_add8]; exact vfrw hz hW b (cc + 8) (by omega)) hv1
    (fun b => by rw [q_add8]; exact hv2 b) ?_
  simp only [ldpS]
  have hX := xi_regs' hW.xi (fun b => ((T b).regs.write d1 v1).write d2 v2)
    (BitVec.ofNat 64 (0x1001000 + o) + 4#64)
    (pubR (R := fun b => (T b).regs.write d1 v1) (pubR (R := fun b => (T b).regs)
      (fun i hi => hW.xi.low.1 i hi) d1 v1) d2 v2)
  have hV := vat_regs hz hW _ _ (fun b => (T b).pstate) hX (fun b => by
    rw [rwn _ _ (Ne.symm h2), rwn _ _ (Ne.symm h1)])
  exact h _ (vat_pc hV (pc4 o)) (fun _ => rfl) (fun _ => rfl)

/-- `stp xa, xc, [sp, #cc]` of two common values into the frame's cells under `VAt`. -/
theorem vStp (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (hS : ∀ a, DrvScratch p a → S.mem a)
    (htl : TokLike St) (o : Nat) (a1 a2 : BitVec 5) (cc : Nat) (v1 v2 : BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 (.gpr a1) (.gpr a2) (.Offset .sp (BitVec.ofNat 64 cc))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (ha1 : (a1 == 31#5) = false) (ha2 : (a2 == 31#5) = false)
    (hcc : cc + 16 ≤ 0x90) (hk : cc + 16 ≤ 68 ∨ 72 ≤ cc)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx p.O Q' bb nn tt c T)
    (hv1 : ∀ b, (T b).regs.read a1 = v1) (hv2 : ∀ b, (T b).regs.read a2 = v2)
    (h : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + (o + 4))) Lx p.O Q' bb nn tt c V →
      (∀ b, (V b).regs = (T b).regs) →
      (∀ b, (V b).mem = ((T b).mem.write64 (vq p + BitVec.ofNat 64 cc) v1).write64
        (vq p + BitVec.ofNat 64 (cc + 8)) v2) → TReach k St V Q) :
    TReach k St T Q := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have hsp : ∀ b, (T b).sp = vq p := fun b => (hW.r b).sp
  have hqa : ∀ b, (T b).spAligned = true := fun b => by
    show (((T b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of (vq_al16 hz)
  have hw1 : ∀ b, RwN (T b).mem (vq p + BitVec.ofNat 64 cc) 8 := fun b => vfrw hz hW b cc (by omega)
  have hw2 : ∀ b, RwN (T b).mem (vq p + BitVec.ofNat 64 cc + 8#64) 8 := fun b => by
    rw [q_add8]; exact vfrw hz hW b (cc + 8) (by omega)
  have hea : ∀ b, (T b).sp + BitVec.ofNat 64 cc = vq p + BitVec.ofNat 64 cc := fun b => by rw [hsp b]
  have hX1 := xi_store64 hW.xi (vq p + BitVec.ofNat 64 cc) (fun _ => v1) (BitVec.ofNat 64 (0x1001000 + (o + 4)))
    (fun b => storeOk_of_off (fun i hi => (lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo cc i (by omega))).1)
      (fun i hi => (lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo cc i (by omega))).2)) (Or.inl rfl)
  have hV1 := vat_store hz hW cc 8 (by omega) (by omega) (by omega) _
    (fun b x hx => read8_write64_off _ _ _ _ hx) (fun b x => write64_pv v1 (hw1 b) x) hX1
  have hr2 : ∀ b i, i < 8 → IsRw ((T b).mem.write64 (vq p + BitVec.ofNat 64 cc) v1)
      (vq p + BitVec.ofNat 64 (cc + 8) + BitVec.ofNat 64 i) ∧
      ¬ InImage (vq p + BitVec.ofNat 64 (cc + 8) + BitVec.ofNat 64 i) := fun b i hi =>
    lr_rw hz (lr_of_vr (hV1.r b)) (scr_vq hlo (cc + 8) i (by omega))
  have hX2 := xi_store64 hV1.xi (vq p + BitVec.ofNat 64 (cc + 8)) (fun _ => v2)
    (BitVec.ofNat 64 (0x1001000 + (o + 4)))
    (fun b => storeOk_of_off (fun i hi => (hr2 b i hi).1) (fun i hi => (hr2 b i hi).2)) (Or.inl rfl)
  have hV2 := vat_store hz hV1 (cc + 8) 8 (by omega) (by omega) (by omega) _
    (fun b x hx => read8_write64_off _ _ _ _ hx) (fun b x => write64_pv v2 (fun i hi => (hr2 b i hi).1) x) hX2
  refine tstep _ o _ [.memWrite (vq p + BitVec.ofNat 64 cc) 8, .memWrite (vq p + BitVec.ofNat 64 cc + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 (vq p + BitVec.ofNat 64 cc) v1).write64 (vq p + BitVec.ofNat 64 (cc + 8)) v2,
      pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) })
    hdec rfl ho h4 (by simp) hW.xi.good hW.pc
    (fun b => not_stop htl (hW.xi.good b).2.1 (by rw [hW.pc b]; exact hnl.1) (by rw [hW.pc b]; exact hnl.2))
    (fun b => by rw [exec_stp _ _ _ _ _ ha1 ha2 (hqa b) (hea b) (hw1 b) (hw2 b), q_add8, hW.pc b, hv1 b, hv2 b,
      pc4])
    (fun b => eff_stp _ _ _ _ _ _ (hW.xi.good b).2.2 (hqa b) (hea b) (hw1 b) (hw2 b))
    (clean_write2 _ _ _ _) (h _ hV2 (fun _ => rfl) (fun _ => rfl))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA3
/-!
# q850 Task B (vr_aead): the call's entry `VCall`, and `sealv`'s arguments (`va_k0`)

```
2358 ldp  x7, x8, [sp, #32]     ; nl, slot
235c mov  x25, x0               ; tag
2360 ldr  x9, [x19, #8]         ; the slot table
2364 stur xzr, [x29, #-56]      ; out_tag_len = 0
2368 sub  x4, x29, #56
236c ldr  x1, [sp, #72]         ; ia
2370 mov  x2, x23               ; nio
2374 mov  x3, x25               ; tag
2378 lsl  x8, x8, #4
237c mov  x5, x24               ; mt
2380 ldr  x0, [x9, x8]          ; ctx
2384 ldp  x8, x6, [sp, #48]     ; aa, nonce
2388 stp  x8, x20, [sp]         ; stack arguments aa, nad
238c bl   EVP_AEAD_CTX_sealv
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vg_va {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64}
    {abs ibs obs : List (BitVec 64)} {W : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W) {pc : BitVec 64}
    (hpc : (if kind = 0 then 0x1003358#64 else 0x1003398#64) = pc) :
    VAt H E C env p (vs.getD 0 0) kind s Y (vSG p kind vs ads ios ip nb aa ia tb abs ibs obs) pc
      (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) p.O p.Q
      (p.b - Q850.Seal.costP (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs))
      (p.n - Q850.Seal.costC (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs))
      (p.t - Q850.Seal.costB (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs)) (vcG kind vs ads ios) W :=
  vat_pc hW.va hpc

theorem vsg_scr {ads ios : List Nat} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    (a : BitVec 64) (h : DrvScratch p a) : (vSG p kind vs ads ios ip nb aa ia tb abs ibs obs).mem a :=
  Or.inl (Or.inr h)

/-- The final register-file read through a chain of writes, for `x19`-`x29`. -/
theorem rd_hi {R : RegFile} {d : BitVec 5} {v : BitVec 64} {i : BitVec 5} (hd : d.toNat < 19 ∨ d.toNat = 30 ∨ d = 25#5)
    (h1 : 19 ≤ i.toNat) (h2 : i.toNat ≤ 29) (h3 : i ≠ 25#5) : (R.write d v).read i = R.read i := by
  refine rwn _ _ fun e => ?_
  subst e
  rcases hd with hd | hd | hd
  · omega
  · omega
  · exact h3 hd

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA4
/-!
# q850 Task B (vr_aead): `sealv`'s arguments (`va_k0`, `0x1003358`-`0x100338c`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem va_k0 (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {W : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W) (h0 : kind = 0)
    {Q : (Bool → State) → Prop}
    (h : ∀ T0, VCall H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W T0 →
      TReach k (fun b => TokStop (s b)) T0 Q) :
    TReach k (fun b => TokStop (s b)) W Q := by
  have htl := Q786.tokLike_tokStop s
  obtain ⟨y, hy, hyc, hq, -, -⟩ := vsq2 hz
  have hV0 := vg_va hW (pc := BitVec.ofNat 64 (0x1001000 + 0x2358)) (by rw [if_pos h0])
  have hS := fun a ha => vsg_scr (p := p) (kind := kind) (vs := vs) (ads := ads) (ios := ios) (ip := ip)
    (nb := nb) (aa := aa) (ia := ia) (tb := tb) (abs := abs) (ibs := ibs) (obs := obs) a ha
  -- ldp x7, x8, [sp, #32]
  refine vLdp hz htl 0x2358 7#5 8#5 0x20 (BitVec.ofNat 64 (vs.getD 1 0)) (BitVec.ofNat 64 (vs.getD 0 0)) rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x2358 (by decide) (by decide)) rfl rfl (by decide) (by decide)
    (by decide) hV0 (fun b => (hW.loc b).m20) (fun b => (hW.loc b).m28) fun V1 hV1 r1 m1 => ?_
  -- mov x25, x0
  have hx0 : ∀ b, (V1 b).regs.read 0#5 = tb := fun b => by
    rw [r1 b, rwn _ _ (by decide), rwn _ _ (by decide)]; have := hW.xt b; rwa [if_pos h0] at this
  refine vR hz htl 0x235c (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (V1 b).regs.write 25#5 tb) (BitVec.ofNat 64 (0x1001000 + (0x235c + 4)))
    (fun b => (V1 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x235c (by decide) (by decide)) hV1
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hx0 b, hV1.pc b, pc4])
    (pubR (R := fun b => (V1 b).regs) (fun i hi => hV1.xi.low.1 i hi) 25#5 _)
    (fun hf => hV1.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V2 hV2 r2 m2 _ => ?_
  -- ldr x9, [x19, #8]
  have hx19 : ∀ b, (V2 b).regs.read 19#5 = 0x1011000#64 := fun b => by
    rw [r2 b, rwn _ _ (by decide), r1 b, rwn _ _ (by decide), rwn _ _ (by decide)]; exact hW.x19 b
  have hT := fun b => vtab hz (lr_of_vr (hV2.r b)) (hV2.xi.envok b) hy
  have hsi := (hT false).2.2.2.2
  refine vL hz htl 0x2360 .W64 .X64 9#5 (.Offset (.gpr 19#5) 8#64) slotsAddr p.tab rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x2360 (by decide) (by decide)) rfl (by decide) hV2
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [hx19 b]; rfl)
    (fun b => (hT b).2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hT b).1) fun V3 hV3 r3 m3 => ?_
  -- stur xzr, [x29, #-56]
  have h29 : ∀ b, (V3 b).regs.read 29#5 = vq p + 0x90#64 := fun b => hV3.x29 b
  refine vSf hz hS htl 0x2364 .xzr (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) 0x58 (fun _ => 0#64) rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x2364 (by decide) (by decide)) (by decide) (by decide) hV3
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea h29 b 0x58 _ (by decide)) (fun b => rfl) fun V4 hV4 r4 m4 => ?_
  -- sub x4, x29, #56
  refine vR hz htl 0x2368 (.addSubImm .W64 .SUB (.gpr 4#5) (.gpr 29#5) 0x38#12 false)
    (fun b => (V4 b).regs.write 4#5 (vq p + BitVec.ofNat 64 0x58)) (BitVec.ofNat 64 (0x1001000 + (0x2368 + 4)))
    (fun b => (V4 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2368 (by decide) (by decide)) hV4
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl, r4 b, h29 b, hV4.pc b, pc4,
        show vq p + 0x90#64 - (0x38#12 : BitVec 12).zeroExtend 64 = vq p + BitVec.ofNat 64 0x58 by
          bv_omega])
    (pubR (R := fun b => (V4 b).regs) (fun i hi => hV4.xi.low.1 i hi) 4#5 _)
    (fun hf => hV4.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V5 hV5 r5 m5 _ => ?_
  -- ldr x1, [sp, #72]
  have hm5 : ∀ b, (V5 b).mem = ((W b).mem.write64 (vq p + BitVec.ofNat 64 0x58) 0#64) := fun b => by
    rw [m5 b, m4 b, m3 b, m2 b, m1 b]
  refine vL hz htl 0x236c .W64 .X64 1#5 (.Offset .sp 0x48#64) (vq p + BitVec.ofNat 64 0x48) ia rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x236c (by decide) (by decide)) rfl (by decide) hV5
    (fun b => vspal hz (fun b => (hV5.r b).sp) b _) (fun b => vspea (fun b => (hV5.r b).sp) b 0x48)
    (fun b => canRead_rw (vfrw hz hV5 b 0x48 (by decide)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [hm5 b, rd_w64 _ 0x58 0x48 _ (by decide) (by decide) (by decide)]; exact (hW.loc b).m48)
    fun V6 hV6 r6 m6 => ?_
  -- mov x2, x23
  have hx23 : ∀ b, (V6 b).regs.read 23#5 = BitVec.ofNat 64 ios.length := fun b => by
    rw [r6 b, rwn _ _ (by decide), r5 b, rwn _ _ (by decide), r4 b, r3 b, rwn _ _ (by decide), r2 b,
      rwn _ _ (by decide), r1 b, rwn _ _ (by decide), rwn _ _ (by decide)]; exact hW.x23 b
  refine vR hz htl 0x2370 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 23#5) .LSL 0)
    (fun b => (V6 b).regs.write 2#5 (BitVec.ofNat 64 ios.length)) (BitVec.ofNat 64 (0x1001000 + (0x2370 + 4)))
    (fun b => (V6 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2370 (by decide) (by decide)) hV6
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hx23 b, hV6.pc b, pc4])
    (pubR (R := fun b => (V6 b).regs) (fun i hi => hV6.xi.low.1 i hi) 2#5 _)
    (fun hf => hV6.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V7 hV7 r7 m7 _ => ?_
  -- mov x3, x25
  have hx25 : ∀ b, (V7 b).regs.read 25#5 = tb := fun b => by
    rw [r7 b, rwn _ _ (by decide), r6 b, rwn _ _ (by decide), r5 b, rwn _ _ (by decide), r4 b, r3 b,
      rwn _ _ (by decide), r2 b, rws]
  refine vR hz htl 0x2374 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 25#5) .LSL 0)
    (fun b => (V7 b).regs.write 3#5 tb) (BitVec.ofNat 64 (0x1001000 + (0x2374 + 4)))
    (fun b => (V7 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2374 (by decide) (by decide)) hV7
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hx25 b, hV7.pc b, pc4])
    (pubR (R := fun b => (V7 b).regs) (fun i hi => hV7.xi.low.1 i hi) 3#5 _)
    (fun hf => hV7.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V8 hV8 r8 m8 _ => ?_
  -- lsl x8, x8, #4
  have hx8 : ∀ b, (V8 b).regs.read 8#5 = BitVec.ofNat 64 (vs.getD 0 0) := fun b => by
    rw [r8 b, rwn _ _ (by decide), r7 b, rwn _ _ (by decide), r6 b, rwn _ _ (by decide), r5 b,
      rwn _ _ (by decide), r4 b, r3 b, rwn _ _ (by decide), r2 b, rwn _ _ (by decide), r1 b, rws]
  refine vR hz htl 0x2378 (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 8#5) 60 59)
    (fun b => (V8 b).regs.write 8#5 (BitVec.ofNat 64 (16 * vs.getD 0 0)))
    (BitVec.ofNat 64 (0x1001000 + (0x2378 + 4)))
    (fun b => (V8 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2378 (by decide) (by decide)) hV8
    (fun b => by rw [exec_lsl4 _ _ _ rfl rfl, hx8 b, shl4' _ hsi, hV8.pc b, pc4])
    (pubR (R := fun b => (V8 b).regs) (fun i hi => hV8.xi.low.1 i hi) 8#5 _)
    (fun hf => hV8.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V9 hV9 r9 m9 _ => ?_
  -- mov x5, x24
  have hx24 : ∀ b, (V9 b).regs.read 24#5 = BitVec.ofNat 64 (vs.getD 2 0) := fun b => by
    rw [r9 b, rwn _ _ (by decide), r8 b, rwn _ _ (by decide), r7 b, rwn _ _ (by decide), r6 b, rwn _ _ (by decide),
      r5 b, rwn _ _ (by decide), r4 b, r3 b, rwn _ _ (by decide), r2 b, rwn _ _ (by decide), r1 b,
      rwn _ _ (by decide), rwn _ _ (by decide)]
    have := hW.x24 b; rwa [if_neg (by omega)] at this
  refine vR hz htl 0x237c (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 24#5) .LSL 0)
    (fun b => (V9 b).regs.write 5#5 (BitVec.ofNat 64 (vs.getD 2 0))) (BitVec.ofNat 64 (0x1001000 + (0x237c + 4)))
    (fun b => (V9 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x237c (by decide) (by decide)) hV9
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hx24 b, hV9.pc b, pc4])
    (pubR (R := fun b => (V9 b).regs) (fun i hi => hV9.xi.low.1 i hi) 5#5 _)
    (fun hf => hV9.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V10 hV10 r10 m10 _ => ?_
  -- ldr x0, [x9, x8]
  have hx9 : ∀ b, (V10 b).regs.read 9#5 = p.tab := fun b => by
    rw [r10 b, rwn _ _ (by decide), r9 b, rwn _ _ (by decide), r8 b, rwn _ _ (by decide), r7 b,
      rwn _ _ (by decide), r6 b, rwn _ _ (by decide), r5 b, rwn _ _ (by decide), r4 b, r3 b, rws]
  have hx8' : ∀ b, (V10 b).regs.read 8#5 = BitVec.ofNat 64 (16 * vs.getD 0 0) := fun b => by
    rw [r10 b, rwn _ _ (by decide), r9 b, rws]
  have hm10 : ∀ b, (V10 b).mem = (V2 b).mem.write64 (vq p + BitVec.ofNat 64 0x58) 0#64 := fun b => by
    rw [m10 b, m9 b, m8 b, m7 b, m6 b, m5 b, m4 b, m3 b]
  have hT10 := fun b => vtab hz (lr_of_vr (hV10.r b)) (hV10.xi.envok b) hy
  refine vL hz htl 0x2380 .W64 .X64 0#5 (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 0)
    (p.tab + BitVec.ofNat 64 (16 * vs.getD 0 0)) y.q rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x2380 (by decide) (by decide)) rfl (by decide) hV10
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, extendVal, CpuState.readReg64,
        show ((8#5 : BitVec 5) == 31#5) = false from rfl, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [hx9 b, hx8' b]; simp)
    (fun b => canRead_rw (hT10 b).2.2.2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hT10 b).2.2.1)
    fun V11 hV11 r11 m11 => ?_
  -- ldp x8, x6, [sp, #48]
  have hm11 : ∀ b, (V11 b).mem = ((W b).mem.write64 (vq p + BitVec.ofNat 64 0x58) 0#64) := fun b => by
    rw [m11 b, hm10 b, m2 b, m1 b]
  refine vLdp hz htl 0x2384 8#5 6#5 0x30 aa nb rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x2384 (by decide) (by decide)) rfl rfl (by decide) (by decide)
    (by decide) hV11
    (fun b => by rw [hm11 b, rd_w64 _ 0x58 0x30 _ (by decide) (by decide) (by decide)]; exact (hW.loc b).m30)
    (fun b => by rw [hm11 b, rd_w64 _ 0x58 0x38 _ (by decide) (by decide) (by decide)]; exact (hW.loc b).m38)
    fun V12 hV12 r12 m12 => ?_
  -- stp x8, x20, [sp]
  have hx20 : ∀ b, (V12 b).regs.read 20#5 = BitVec.ofNat 64 ads.length := fun b => by
    rw [r12 b, rwn _ _ (by decide), rwn _ _ (by decide), r11 b, rwn _ _ (by decide), r10 b, rwn _ _ (by decide),
      r9 b, rwn _ _ (by decide), r8 b, rwn _ _ (by decide), r7 b, rwn _ _ (by decide), r6 b, rwn _ _ (by decide),
      r5 b, rwn _ _ (by decide), r4 b, r3 b, rwn _ _ (by decide), r2 b, rwn _ _ (by decide), r1 b,
      rwn _ _ (by decide), rwn _ _ (by decide)]; exact hW.x20 b
  refine vStp hz hS htl 0x2388 8#5 20#5 0 aa (BitVec.ofNat 64 ads.length) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x2388 (by decide) (by decide)) rfl rfl (by decide) (by decide) hV12
    (fun b => by rw [r12 b, rwn _ _ (by decide), rws]) hx20 fun V13 hV13 r13 m13 => ?_
  -- bl EVP_AEAD_CTX_sealv
  refine vR hz htl 0x238c (.bl 0x214c#64) (fun b => (V13 b).regs.write 30#5 (vRet kind)) (vEntry kind)
    (fun b => (V13 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x238c (by decide) (by decide)) hV13
    (fun b => by
      rw [exec_bl, hV13.pc b, vRet, vEntry, if_pos h0, if_pos h0]; rfl)
    (pubR (R := fun b => (V13 b).regs) (fun i hi => hV13.xi.low.1 i hi) 30#5 _)
    (fun hf => hV13.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V14 hV14 r14 m14 _ => ?_
  have hR : ∀ b, (V14 b).regs = ((((((((((((((W b).regs.write 7#5 (BitVec.ofNat 64 (vs.getD 1 0))).write 8#5
      (BitVec.ofNat 64 (vs.getD 0 0))).write 25#5 tb).write 9#5 p.tab).write 4#5
      (vq p + BitVec.ofNat 64 0x58)).write 1#5 ia).write 2#5 (BitVec.ofNat 64 ios.length)).write 3#5 tb).write 8#5
      (BitVec.ofNat 64 (16 * vs.getD 0 0))).write 5#5 (BitVec.ofNat 64 (vs.getD 2 0))).write 0#5 y.q).write 8#5
      aa).write 6#5 nb).write 30#5 (vRet kind) := fun b => by
    rw [r14 b, r13 b, r12 b, r11 b, r10 b, r9 b, r8 b, r7 b, r6 b, r5 b, r4 b, r3 b, r2 b, r1 b]
  refine h V14 ⟨hV14, fun b => by rw [r14 b, rws], fun b i hi h8 => ?_, fun b i h1 h2 h3 => ?_,
    fun b => by simp only [hR b, rd_write]; simp, fun b => ?_⟩
  · simp only [vArgs, if_pos h0, List.length_cons, List.length_nil] at hi ⊢
    rw [hR b, ← hq]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rd_write, len64]
  · rw [hR b]
    repeat rw [rd_hi (by decide) h1 h2 h3]
  · rw [m14 b, m13 b, m12 b, hm11 b, vMem, if_pos h0]; rfl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA5
/-!
# q850 Task B (vr_aead): `openv`'s and `openvd`'s arguments (`va_k12`, `0x1003398`-`0x10033f4`)

```
2398 ldr  x8, [sp, #40]  ; slot          23b8 ldp x6, x4, [sp, #48] ; aa, nonce (openv)
239c ldr  x9, [x19, #8]                  23bc sub x3, x29, #56; 23c0 ldr x1, [sp, #72]; 23c4 ldr x5, [sp, #32]
23a0 stur xzr, [x29, #-56]               23c8 mov x2, x23; 23cc mov x7, x20; 23d0 bl EVP_AEAD_CTX_openv
23a4 lsl  x8, x8, #4                     23d8 ldp x7, x3, [sp, #48] (openvd); 23dc mov x2, x23
23a8 ldr  x0, [x9, x8]                   23e0 ldr x1, [sp, #72]; 23e4 ldr x4, [sp, #32]; 23e8 mov x5, x25
23ac ldr  w8, [sp, #68]; 23b0 cmp w8, #1 23ec mov x6, x24; 23f0 str x20, [sp]
23b4 b.ne 0x23d8                         23f4 bl EVP_AEAD_CTX_openv_detached
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem ne1_kind (kind : Nat) (hk : kind ≤ 2) :
    ConditionHolds .NE (flagsWI .SUBS (BitVec.ofNat 64 kind) 0x001#12) = decide (kind ≠ 1) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide

theorem va_k12 (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {W : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W) (h0 : kind ≠ 0)
    {Q : (Bool → State) → Prop}
    (h : ∀ T0, VCall H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W T0 →
      TReach k (fun b => TokStop (s b)) T0 Q) :
    TReach k (fun b => TokStop (s b)) W Q := by
  have htl := Q786.tokLike_tokStop s
  have hk := hz.hF.kle
  obtain ⟨y, hy, hyc, hq, -, -⟩ := vsq2 hz
  have hV0 := vg_va hW (pc := BitVec.ofNat 64 (0x1001000 + 0x2398)) (by rw [if_neg h0])
  have hS := fun a ha => vsg_scr (p := p) (kind := kind) (vs := vs) (ads := ads) (ios := ios) (ip := ip)
    (nb := nb) (aa := aa) (ia := ia) (tb := tb) (abs := abs) (ibs := ibs) (obs := obs) a ha
  have hx25 : ∀ b, (W b).regs.read 25#5 = tb := fun b => by have := hW.xt b; rwa [if_neg h0] at this
  -- ldr x8, [sp, #40]
  refine vL hz htl 0x2398 .W64 .X64 8#5 (.Offset .sp 0x28#64) (vq p + BitVec.ofNat 64 0x28)
    (BitVec.ofNat 64 (vs.getD 0 0)) rfl (by decide) (by decide) (Q850.Seal.nl_29 0x2398 (by decide) (by decide))
    rfl (by decide) hV0 (fun b => vspal hz (fun b => (hV0.r b).sp) b _) (fun b => vspea (fun b => (hV0.r b).sp) b 0x28)
    (fun b => canRead_rw (vfrw hz hV0 b 0x28 (by decide)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact (hW.loc b).m28) fun V1 hV1 r1 m1 => ?_
  -- ldr x9, [x19, #8]
  have hT := fun b => vtab hz (lr_of_vr (hV1.r b)) (hV1.xi.envok b) hy
  have hsi := (hT false).2.2.2.2
  refine vL hz htl 0x239c .W64 .X64 9#5 (.Offset (.gpr 19#5) 8#64) slotsAddr p.tab rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x239c (by decide) (by decide)) rfl (by decide) hV1
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [r1 b, rwn _ _ (by decide), hW.x19 b]; rfl)
    (fun b => (hT b).2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hT b).1) fun V2 hV2 r2 m2 => ?_
  -- stur xzr, [x29, #-56]
  refine vSf hz hS htl 0x23a0 .xzr (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) 0x58 (fun _ => 0#64) rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x23a0 (by decide) (by decide)) (by decide) (by decide) hV2
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV2.x29 b) b 0x58 _ (by decide)) (fun b => rfl) fun V3 hV3 r3 m3 => ?_
  -- lsl x8, x8, #4
  refine vR hz htl 0x23a4 (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 8#5) 60 59)
    (fun b => (V3 b).regs.write 8#5 (BitVec.ofNat 64 (16 * vs.getD 0 0)))
    (BitVec.ofNat 64 (0x1001000 + (0x23a4 + 4)))
    (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x23a4 (by decide) (by decide)) hV3
    (fun b => by rw [exec_lsl4 _ _ _ rfl rfl, r3 b, r2 b, rwn _ _ (by decide), r1 b, rws, shl4' _ hsi, hV3.pc b, pc4])
    (pubR (R := fun b => (V3 b).regs) (fun i hi => hV3.xi.low.1 i hi) 8#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V4 hV4 r4 m4 _ => ?_
  -- ldr x0, [x9, x8]
  have hT4 := fun b => vtab hz (lr_of_vr (hV4.r b)) (hV4.xi.envok b) hy
  refine vL hz htl 0x23a8 .W64 .X64 0#5 (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 0)
    (p.tab + BitVec.ofNat 64 (16 * vs.getD 0 0)) y.q rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x23a8 (by decide) (by decide)) rfl (by decide) hV4
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, extendVal, CpuState.readReg64,
        show ((8#5 : BitVec 5) == 31#5) = false from rfl, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [r4 b, rws, rwn _ _ (by decide), r3 b, r2 b, rws]; simp)
    (fun b => canRead_rw (hT4 b).2.2.2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hT4 b).2.2.1)
    fun V5 hV5 r5 m5 => ?_
  -- ldr w8, [sp, #68]
  refine vL hz htl 0x23ac .W32 .W32 8#5 (.Offset .sp 0x44#64) (vq p + BitVec.ofNat 64 0x44)
    (BitVec.ofNat 64 kind) rfl (by decide) (by decide) (Q850.Seal.nl_29 0x23ac (by decide) (by decide)) rfl
    (by decide) hV5 (fun b => vspal hz (fun b => (hV5.r b).sp) b _) (fun b => vspea (fun b => (hV5.r b).sp) b 0x44)
    (fun b => canRead_rw fun i hi => vfrw hz hV5 b 0x44 (by decide) i (by
      have : MemWidth.W32.bytes = 4 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [show (0x44 : Nat) = 68 from rfl, hV5.kindm b]
      rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide)
    fun V6 hV6 r6 m6 => ?_
  have hx8 : ∀ b, (V6 b).regs.read 8#5 = BitVec.ofNat 64 kind := fun b => by rw [r6 b, rws]
  -- cmp w8, #1
  refine vR hz htl 0x23b0 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x001#12 false) (fun b => (V6 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x23b0 + 4))) (fun _ => flagsWI .SUBS (BitVec.ofNat 64 kind) 0x001#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x23b0 (by decide) (by decide)) hV6
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hx8 b, hV6.pc b]; rfl)
    (fun i hi => hV6.xi.low.1 i hi) (fun _ => rfl) (fun _ => rfl) fun V7 hV7 r7 m7 p7 => ?_
  have hm7 : ∀ b, (V7 b).mem = (W b).mem.write64 (vq p + BitVec.ofNat 64 0x58) 0#64 := fun b => by
    rw [m7 b, m6 b, m5 b, m4 b, m3 b, m2 b, m1 b]
  have hR7 : ∀ b, (V7 b).regs = (((((W b).regs.write 8#5 (BitVec.ofNat 64 (vs.getD 0 0))).write 9#5 p.tab).write
      8#5 (BitVec.ofNat 64 (16 * vs.getD 0 0))).write 0#5 y.q).write 8#5 (BitVec.ofNat 64 kind) := fun b => by
    rw [r7 b, r6 b, r5 b, r4 b, r3 b, r2 b, r1 b]
  have hreg7 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V7 b).regs.read i = (W b).regs.read i :=
    fun b i h1 h2 => by
      rw [hR7 b]; repeat rw [rwn _ _ (fun e => by subst e; simp at h1)]
  have hrd : ∀ b (cc : Nat), cc + 8 ≤ 0x58 → (V7 b).mem.read64 (vq p + BitVec.ofNat 64 cc) =
      (W b).mem.read64 (vq p + BitVec.ofNat 64 cc) := fun b cc hc => by
    rw [hm7 b, rd_w64 _ 0x58 cc _ (by decide) (by omega) (by omega)]
  by_cases h1 : kind = 1
  · -- b.ne (not taken): openv
    refine vR hz htl 0x23b4 (.bCond .NE 0x24#64) (fun b => (V7 b).regs)
      (BitVec.ofNat 64 (0x1001000 + (0x23b4 + 4))) (fun b => (V7 b).pstate) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x23b4 (by decide) (by decide)) hV7
      (fun b => by rw [exec_bcond', p7 b, ne1_kind kind hk, decide_eq_false (by omega), hV7.pc b]; rfl)
      (fun i hi => hV7.xi.low.1 i hi) (fun hf => hV7.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V8 hV8 r8 m8 _ => ?_
    -- ldp x6, x4, [sp, #48]
    refine vLdp hz htl 0x23b8 6#5 4#5 0x30 aa nb rfl
      (by decide) (by decide) (Q850.Seal.nl_29 0x23b8 (by decide) (by decide)) rfl rfl (by decide) (by decide)
      (by decide) hV8
      (fun b => by rw [m8 b, hrd b 0x30 (by decide)]; exact (hW.loc b).m30)
      (fun b => by rw [m8 b, hrd b 0x38 (by decide)]; exact (hW.loc b).m38)
      fun V9 hV9 r9 m9 => ?_
    -- sub x3, x29, #56
    refine vR hz htl 0x23bc (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 29#5) 0x38#12 false)
      (fun b => (V9 b).regs.write 3#5 (vq p + BitVec.ofNat 64 0x58)) (BitVec.ofNat 64 (0x1001000 + (0x23bc + 4)))
      (fun b => (V9 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x23bc (by decide) (by decide)) hV9
      (fun b => by
        rw [exec_subi96 _ _ _ _ rfl rfl, hV9.x29 b, hV9.pc b, pc4,
          show vq p + 0x90#64 - (0x38#12 : BitVec 12).zeroExtend 64 = vq p + BitVec.ofNat 64 0x58 by bv_omega])
      (pubR (R := fun b => (V9 b).regs) (fun i hi => hV9.xi.low.1 i hi) 3#5 _)
      (fun hf => hV9.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V10 hV10 r10 m10 _ => ?_
    -- ldr x1, [sp, #72]
    refine vL hz htl 0x23c0 .W64 .X64 1#5 (.Offset .sp 0x48#64) (vq p + BitVec.ofNat 64 0x48) ia rfl
      (by decide) (by decide) (Q850.Seal.nl_29 0x23c0 (by decide) (by decide)) rfl (by decide) hV10
      (fun b => vspal hz (fun b => (hV10.r b).sp) b _) (fun b => vspea (fun b => (hV10.r b).sp) b 0x48)
      (fun b => canRead_rw (vfrw hz hV10 b 0x48 (by decide)))
      (fun b => by
        simp only [ldVal, Mem.readSized]
        rw [m10 b, m9 b, m8 b, hrd b 0x48 (by decide)]; exact (hW.loc b).m48)
      fun V11 hV11 r11 m11 => ?_
    -- ldr x5, [sp, #32]
    refine vL hz htl 0x23c4 .W64 .X64 5#5 (.Offset .sp 0x20#64) (vq p + BitVec.ofNat 64 0x20)
      (BitVec.ofNat 64 (vs.getD 1 0)) rfl
      (by decide) (by decide) (Q850.Seal.nl_29 0x23c4 (by decide) (by decide)) rfl (by decide) hV11
      (fun b => vspal hz (fun b => (hV11.r b).sp) b _) (fun b => vspea (fun b => (hV11.r b).sp) b 0x20)
      (fun b => canRead_rw (vfrw hz hV11 b 0x20 (by decide)))
      (fun b => by
        simp only [ldVal, Mem.readSized]
        rw [m11 b, m10 b, m9 b, m8 b, hrd b 0x20 (by decide)]; exact (hW.loc b).m20)
      fun V12 hV12 r12 m12 => ?_
    have hR12 : ∀ b, (V12 b).regs = (((((V7 b).regs.write 6#5 aa).write 4#5 nb).write 3#5
        (vq p + BitVec.ofNat 64 0x58)).write 1#5 ia).write 5#5 (BitVec.ofNat 64 (vs.getD 1 0)) := fun b => by
      rw [r12 b, r11 b, r10 b, r9 b, r8 b]
    -- mov x2, x23
    refine vR hz htl 0x23c8 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 23#5) .LSL 0)
      (fun b => (V12 b).regs.write 2#5 (BitVec.ofNat 64 ios.length)) (BitVec.ofNat 64 (0x1001000 + (0x23c8 + 4)))
      (fun b => (V12 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x23c8 (by decide) (by decide)) hV12
      (fun b => by
        rw [exec_movx _ _ _ rfl rfl, hR12 b]; repeat rw [rwn _ _ (by decide)]
        rw [hreg7 b 23#5 (by decide) (by decide), hW.x23 b, hV12.pc b, pc4])
      (pubR (R := fun b => (V12 b).regs) (fun i hi => hV12.xi.low.1 i hi) 2#5 _)
      (fun hf => hV12.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V13 hV13 r13 m13 _ => ?_
    -- mov x7, x20
    refine vR hz htl 0x23cc (.logicalShift .W64 .ORR (.gpr 7#5) .xzr (.gpr 20#5) .LSL 0)
      (fun b => (V13 b).regs.write 7#5 (BitVec.ofNat 64 ads.length)) (BitVec.ofNat 64 (0x1001000 + (0x23cc + 4)))
      (fun b => (V13 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x23cc (by decide) (by decide)) hV13
      (fun b => by
        rw [exec_movx _ _ _ rfl rfl, r13 b, hR12 b]; repeat rw [rwn _ _ (by decide)]
        rw [hreg7 b 20#5 (by decide) (by decide), hW.x20 b, hV13.pc b, pc4])
      (pubR (R := fun b => (V13 b).regs) (fun i hi => hV13.xi.low.1 i hi) 7#5 _)
      (fun hf => hV13.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V14 hV14 r14 m14 _ => ?_
    -- bl EVP_AEAD_CTX_openv
    refine vR hz htl 0x23d0 (.bl 0x26b4#64) (fun b => (V14 b).regs.write 30#5 (vRet kind)) (vEntry kind)
      (fun b => (V14 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x23d0 (by decide) (by decide)) hV14
      (fun b => by
        rw [exec_bl, hV14.pc b, vRet, vEntry, if_neg h0, if_neg h0, if_pos h1, if_pos h1]; rfl)
      (pubR (R := fun b => (V14 b).regs) (fun i hi => hV14.xi.low.1 i hi) 30#5 _)
      (fun hf => hV14.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V15 hV15 r15 m15 _ => ?_
    have hR : ∀ b, (V15 b).regs = (((((V12 b).regs).write 2#5 (BitVec.ofNat 64 ios.length)).write 7#5
        (BitVec.ofNat 64 ads.length)).write 30#5 (vRet kind)) := fun b => by rw [r15 b, r14 b, r13 b]
    refine h V15 ⟨hV15, fun b => by rw [r15 b, rws], fun b i hi h8 => ?_, fun b i h1 h2 h3 => ?_,
      fun b => ?_, fun b => ?_⟩
    · simp only [vArgs, if_neg h0, if_pos h1, List.length_cons, List.length_nil] at hi ⊢
      rw [hR b, hR12 b, hR7 b, ← hq]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rd_write, len64]
    · rw [hR b, hR12 b, ← hreg7 b i h1 h2]
      repeat rw [rd_hi (by decide) h1 h2 h3]
    · rw [hR b, hR12 b]; repeat rw [rwn _ _ (by decide)]
      rw [hreg7 b 25#5 (by decide) (by decide), hx25 b]
    · rw [m15 b, m14 b, m13 b, m12 b, m11 b, m10 b, m9 b, m8 b, hm7 b, vMem, if_neg h0, if_pos h1]
  · have h2 : kind = 2 := by omega
    refine vR hz htl 0x23b4 (.bCond .NE 0x24#64) (fun b => (V7 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x23d8)) (fun b => (V7 b).pstate) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x23b4 (by decide) (by decide)) hV7
      (fun b => by rw [exec_bcond', p7 b, ne1_kind kind hk, decide_eq_true (by omega), hV7.pc b]; rfl)
      (fun i hi => hV7.xi.low.1 i hi) (fun hf => hV7.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V8 hV8 r8 m8 _ => ?_
    -- ldp x7, x3, [sp, #48]
    refine vLdp hz htl 0x23d8 7#5 3#5 0x30 aa nb rfl
      (by decide) (by decide) (Q850.Seal.nl_29 0x23d8 (by decide) (by decide)) rfl rfl (by decide) (by decide)
      (by decide) hV8
      (fun b => by rw [m8 b, hrd b 0x30 (by decide)]; exact (hW.loc b).m30)
      (fun b => by rw [m8 b, hrd b 0x38 (by decide)]; exact (hW.loc b).m38)
      fun V9 hV9 r9 m9 => ?_
    -- mov x2, x23
    refine vR hz htl 0x23dc (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 23#5) .LSL 0)
      (fun b => (V9 b).regs.write 2#5 (BitVec.ofNat 64 ios.length)) (BitVec.ofNat 64 (0x1001000 + (0x23dc + 4)))
      (fun b => (V9 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x23dc (by decide) (by decide)) hV9
      (fun b => by
        rw [exec_movx _ _ _ rfl rfl, r9 b, r8 b]; repeat rw [rwn _ _ (by decide)]
        rw [hreg7 b 23#5 (by decide) (by decide), hW.x23 b, hV9.pc b, pc4])
      (pubR (R := fun b => (V9 b).regs) (fun i hi => hV9.xi.low.1 i hi) 2#5 _)
      (fun hf => hV9.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V10 hV10 r10 m10 _ => ?_
    -- ldr x1, [sp, #72]
    refine vL hz htl 0x23e0 .W64 .X64 1#5 (.Offset .sp 0x48#64) (vq p + BitVec.ofNat 64 0x48) ia rfl
      (by decide) (by decide) (Q850.Seal.nl_29 0x23e0 (by decide) (by decide)) rfl (by decide) hV10
      (fun b => vspal hz (fun b => (hV10.r b).sp) b _) (fun b => vspea (fun b => (hV10.r b).sp) b 0x48)
      (fun b => canRead_rw (vfrw hz hV10 b 0x48 (by decide)))
      (fun b => by
        simp only [ldVal, Mem.readSized]
        rw [m10 b, m9 b, m8 b, hrd b 0x48 (by decide)]; exact (hW.loc b).m48)
      fun V11 hV11 r11 m11 => ?_
    -- ldr x4, [sp, #32]
    refine vL hz htl 0x23e4 .W64 .X64 4#5 (.Offset .sp 0x20#64) (vq p + BitVec.ofNat 64 0x20)
      (BitVec.ofNat 64 (vs.getD 1 0)) rfl
      (by decide) (by decide) (Q850.Seal.nl_29 0x23e4 (by decide) (by decide)) rfl (by decide) hV11
      (fun b => vspal hz (fun b => (hV11.r b).sp) b _) (fun b => vspea (fun b => (hV11.r b).sp) b 0x20)
      (fun b => canRead_rw (vfrw hz hV11 b 0x20 (by decide)))
      (fun b => by
        simp only [ldVal, Mem.readSized]
        rw [m11 b, m10 b, m9 b, m8 b, hrd b 0x20 (by decide)]; exact (hW.loc b).m20)
      fun V12 hV12 r12 m12 => ?_
    have hR12 : ∀ b, (V12 b).regs = (((((V7 b).regs.write 7#5 aa).write 3#5 nb).write 2#5
        (BitVec.ofNat 64 ios.length)).write 1#5 ia).write 4#5 (BitVec.ofNat 64 (vs.getD 1 0)) := fun b => by
      rw [r12 b, r11 b, r10 b, r9 b, r8 b]
    -- mov x5, x25
    refine vR hz htl 0x23e8 (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 25#5) .LSL 0)
      (fun b => (V12 b).regs.write 5#5 tb) (BitVec.ofNat 64 (0x1001000 + (0x23e8 + 4)))
      (fun b => (V12 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x23e8 (by decide) (by decide)) hV12
      (fun b => by
        rw [exec_movx _ _ _ rfl rfl, hR12 b]; repeat rw [rwn _ _ (by decide)]
        rw [hreg7 b 25#5 (by decide) (by decide), hx25 b, hV12.pc b, pc4])
      (pubR (R := fun b => (V12 b).regs) (fun i hi => hV12.xi.low.1 i hi) 5#5 _)
      (fun hf => hV12.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V13 hV13 r13 m13 _ => ?_
    -- mov x6, x24
    refine vR hz htl 0x23ec (.logicalShift .W64 .ORR (.gpr 6#5) .xzr (.gpr 24#5) .LSL 0)
      (fun b => (V13 b).regs.write 6#5 (BitVec.ofNat 64 (vs.getD 2 0))) (BitVec.ofNat 64 (0x1001000 + (0x23ec + 4)))
      (fun b => (V13 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x23ec (by decide) (by decide)) hV13
      (fun b => by
        rw [exec_movx _ _ _ rfl rfl, r13 b, hR12 b]; repeat rw [rwn _ _ (by decide)]
        rw [hreg7 b 24#5 (by decide) (by decide), hW.x24 b, if_neg h1, hV13.pc b, pc4])
      (pubR (R := fun b => (V13 b).regs) (fun i hi => hV13.xi.low.1 i hi) 6#5 _)
      (fun hf => hV13.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V14 hV14 r14 m14 _ => ?_
    -- str x20, [sp]
    have hx20 : ∀ b, (V14 b).regs.read 20#5 = BitVec.ofNat 64 ads.length := fun b => by
      rw [r14 b, r13 b, hR12 b]; repeat rw [rwn _ _ (by decide)]
      rw [hreg7 b 20#5 (by decide) (by decide), hW.x20 b]
    refine vSf hz hS htl 0x23f0 (.gpr 20#5) (.Offset .sp 0#64) 0 (fun _ => BitVec.ofNat 64 ads.length) rfl
      (by decide) (by decide) (Q850.Seal.nl_29 0x23f0 (by decide) (by decide)) (by decide) (by decide) hV14
      (fun b => vspal hz (fun b => (hV14.r b).sp) b _) (fun b => vspea (fun b => (hV14.r b).sp) b 0)
      (fun b => by simp only [CpuState.readReg64, show ((20#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]; exact hx20 b) fun V15 hV15 r15 m15 => ?_
    -- bl EVP_AEAD_CTX_openv_detached
    refine vR hz htl 0x23f4 (.bl 0x24e8#64) (fun b => (V15 b).regs.write 30#5 (vRet kind)) (vEntry kind)
      (fun b => (V15 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x23f4 (by decide) (by decide)) hV15
      (fun b => by
        rw [exec_bl, hV15.pc b, vRet, vEntry, if_neg h0, if_neg h0, if_neg h1, if_neg h1]; rfl)
      (pubR (R := fun b => (V15 b).regs) (fun i hi => hV15.xi.low.1 i hi) 30#5 _)
      (fun hf => hV15.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V16 hV16 r16 m16 _ => ?_
    have hR : ∀ b, (V16 b).regs = (((((V12 b).regs).write 5#5 tb).write 6#5
        (BitVec.ofNat 64 (vs.getD 2 0))).write 30#5 (vRet kind)) := fun b => by rw [r16 b, r15 b, r14 b, r13 b]
    refine h V16 ⟨hV16, fun b => by rw [r16 b, rws], fun b i hi h8 => ?_, fun b i h1 h2 h3 => ?_,
      fun b => ?_, fun b => ?_⟩
    · simp only [vArgs, if_neg h0, if_neg h1, List.length_cons, List.length_nil] at hi ⊢
      rw [hR b, hR12 b, hR7 b, ← hq]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rd_write, len64]
    · rw [hR b, hR12 b, ← hreg7 b i h1 h2]
      repeat rw [rd_hi (by decide) h1 h2 h3]
    · rw [hR b, hR12 b]; repeat rw [rwn _ _ (by decide)]
      rw [hreg7 b 25#5 (by decide) (by decide), hx25 b]
    · rw [m16 b, m15 b, m14 b, m13 b, m12 b, m11 b, m10 b, m9 b, m8 b, hm7 b, vMem, if_neg h0, if_neg h1]; rfl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA6
/-!
# q850 Task B (vr_aead): the body's user ranges are pairwise disjoint (`vU_pw`), in a canonical order

* `UD x y`: the user ranges `x`, `y` share no byte (symmetric).
* `vU_pw`: `vU …` is `UD`-pairwise (from the allocator's live blocks).
* `vLc …`: the canonical order (nonce, ad chunks, in-blocks, out-blocks unless in place, tag, then the two
  iovec arrays); `vU_perm`: `vU … ~ vLc …`; `vLc_pw`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem ud_symm {x y : BitVec 64 × Nat} (h : UD x y) : UD y x := fun a hy hx => h a hx hy

theorem pw_cross {X Z : List (BitVec 64 × Nat)} (h : (X ++ Z).Pairwise UD) {x y : BitVec 64 × Nat}
    (hx : x ∈ X) (hy : y ∈ Z) : UD x y :=
  (List.pairwise_append.1 h).2.2 x hx y hy

theorem pw_perm {X Z : List (BitVec 64 × Nat)} (hp : X.Perm Z) (h : X.Pairwise UD) : Z.Pairwise UD :=
  (List.Perm.pairwise_iff (fun h => ud_symm h) hp).1 h

theorem zip3_fst : ∀ (xs ys : List (BitVec 64)) (zs : List Nat), xs.length = zs.length → ys.length = zs.length →
    ((xs.zip ys).zip zs).map (fun e => (e.1.1, e.2)) = xs.zip zs
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, _ :: _, [], h1, _ => by simp at h1
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact zip3_fst xs ys zs (by simpa using h1) (by simpa using h2)

theorem zip3_snd : ∀ (xs ys : List (BitVec 64)) (zs : List Nat), xs.length = zs.length → ys.length = zs.length →
    ((xs.zip ys).zip zs).map (fun e => (e.1.2, e.2)) = ys.zip zs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, [], _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, _ :: _, [], h1, _ => by simp at h1
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact zip3_snd xs ys zs (by simpa using h1) (by simpa using h2)

theorem flat_perm {α : Type} (g h : α → BitVec 64 × Nat) :
    ∀ l : List α, (l.flatMap fun e => [g e, h e]).Perm (l.map g ++ l.map h)
  | [] => List.Perm.refl _
  | a :: l => by
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.singleton_append]
    refine List.Perm.cons _ ?_
    exact ((flat_perm g h l).cons _).trans List.perm_middle.symm

theorem uIO_perm {ip : Bool} {ibs obs : List (BitVec 64)} {ios : List Nat}
    (hl : ibs.length = ios.length) (hlo : obs.length = ios.length) :
    (uIO ip ibs obs ios).Perm (ibs.zip ios ++ vOB ip obs ios) := by
  unfold uIO vOB
  cases ip
  · simp only [Bool.false_eq_true, if_false]
    have := flat_perm (fun e : (BitVec 64 × BitVec 64) × Nat => (e.1.1, e.2)) (fun e => (e.1.2, e.2))
      ((ibs.zip obs).zip ios)
    rwa [zip3_fst _ _ _ hl hlo, zip3_snd _ _ _ hl hlo] at this
  · simp only [if_true, List.append_nil]
    have e : (((ibs.zip obs).zip ios).flatMap fun e => [(e.1.1, e.2)]) =
        ((ibs.zip obs).zip ios).map (fun e => (e.1.1, e.2)) := by
      induction ((ibs.zip obs).zip ios) with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [e, zip3_fst _ _ _ hl hlo]

theorem vU_perm {ads ios : List Nat} {ip : Bool} {nb aa ia tb : BitVec 64}
    {abs ibs obs : List (BitVec 64)} (hl : ibs.length = ios.length) (hlo : obs.length = ios.length) :
    (vU kind vs ads ios ip nb aa ia tb abs ibs obs).Perm (vLc kind vs ads ios ip nb aa ia tb abs ibs obs) := by
  unfold vU vLc
  rw [uSec_eq, uA]
  have h := uIO_perm (ip := ip) hl hlo
  have e : [(nb, vs.getD 1 0), (aa, 16 * ads.length)] ++ abs.zip ads ++ [(ia, 24 * ios.length)] ++
      uIO ip ibs obs ios ++ uTag kind vs tb = ([(nb, vs.getD 1 0), (aa, 16 * ads.length)] ++ abs.zip ads ++
      [(ia, 24 * ios.length)]) ++ (uIO ip ibs obs ios ++ uTag kind vs tb) := by simp
  rw [e]
  refine List.Perm.trans ((h.append_right (uTag kind vs tb)).append_left _) ?_
  refine List.perm_iff_count.2 fun x => ?_
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

/-- The body's user ranges are pairwise disjoint. -/
theorem oU_pw (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L L2 O' : Live}
    {U : List (BitVec 64 × Nat)} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (L ++ oBlks U ++ L2) O' Q' bb nn tt c w) : U.Pairwise UD := by
  have hl := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  have hs : List.Sublist (oBlks U) (p.L ++ (L ++ oBlks U ++ L2)) := by
    rw [List.append_assoc]
    exact ((List.sublist_append_left _ L2).trans (List.sublist_append_right L _)).trans
      (List.sublist_append_right p.L _)
  have h2 := hl.sublist hs
  unfold oBlks at h2
  rw [List.pairwise_map] at h2
  refine h2.imp_of_mem fun {x y} hx hy hxy a ha hb => hxy a ?_ ?_
  · exact (Q850.Seal.blk_parts0 (ur_in2 hz hr hx).1).1 a ha
  · exact (Q850.Seal.blk_parts0 (ur_in2 hz hr hy).1).1 a hb

theorem vLc_pw (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) O' Q' bb nn tt c w)
    (hl : ibs.length = ios.length) (hlo : obs.length = ios.length) :
    (vLc kind vs ads ios ip nb aa ia tb abs ibs obs).Pairwise UD := by
  unfold vLG at hr
  rw [← List.append_nil (_ ++ _)] at hr
  exact pw_perm (vU_perm hl hlo) (oU_pw hz hr)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA7
/-!
# q850 Task B (vr_aead): aliasing of the vectored calls' buffers (list lemmas)

`ins = X ++ B ++ Z1`, `outs = O ++ Z2`:
* `alias_np` (not in place): `UD` across all of `ins ++ outs` gives every pair disjoint.
* `alias_ip` (in place, `O = B`): every pair disjoint except output `j` and input `|X| + j`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

theorem alias_np {X B Z1 O Z2 : List UB} (h : (X ++ B ++ Z1 ++ (O ++ Z2)).Pairwise UD)
    (j : Nat) (hj : j < (O ++ Z2).length) (k : Nat) (hk : k < (X ++ B ++ Z1).length) :
    UD (O ++ Z2)[j] (X ++ B ++ Z1)[k] :=
  ud_symm (pw_cross h (List.getElem_mem hk) (List.getElem_mem hj))

theorem alias_ip {X B Z1 Z2 : List UB} (h : (X ++ B ++ Z1 ++ Z2).Pairwise UD)
    (j : Nat) (hj : j < (B ++ Z2).length) (k : Nat) (hk : k < (X ++ B ++ Z1).length) :
    UD (B ++ Z2)[j] (X ++ B ++ Z1)[k] ∨ (j < B.length ∧ k = X.length + j ∧ (B ++ Z2)[j] = (X ++ B ++ Z1)[k]) := by
  have hXB := List.pairwise_append.1 (List.pairwise_append.1 (List.pairwise_append.1 h).1).1
  by_cases hjB : j < B.length
  · have ej : (B ++ Z2)[j] = B[j] := List.getElem_append_left hjB
    rw [ej]
    by_cases hkX : k < X.length
    · have ek : (X ++ B ++ Z1)[k] = X[k] := by
        rw [List.getElem_append_left (by simp; omega)]; exact List.getElem_append_left hkX
      rw [ek]; exact Or.inl (ud_symm (hXB.2.2 _ (List.getElem_mem hkX) _ (List.getElem_mem hjB)))
    by_cases hkB : k < X.length + B.length
    · have ek : (X ++ B ++ Z1)[k] = B[k - X.length] := by
        rw [List.getElem_append_left (by simp; omega)]; exact List.getElem_append_right (by omega)
      rw [ek]
      by_cases e : k = X.length + j
      · right; refine ⟨hjB, e, ?_⟩; congr 1; omega
      · left
        have hB := hXB.2.1
        rcases Nat.lt_or_gt_of_ne (show j ≠ k - X.length by omega) with hl | hl
        · exact List.pairwise_iff_getElem.1 hB _ _ hjB (by omega) hl
        · exact ud_symm (List.pairwise_iff_getElem.1 hB _ _ (by omega) hjB hl)
    · have hk1 : k - (X.length + B.length) < Z1.length := by simp at hk; omega
      have hk2 : k - (X ++ B).length < Z1.length := by simp; omega
      have ek : (X ++ B ++ Z1)[k] = Z1[k - (X ++ B).length] := List.getElem_append_right (by simp; omega)
      rw [ek]
      have h3 := List.pairwise_append.1 (List.pairwise_append.1 h).1
      exact Or.inl (h3.2.2 _ (List.mem_append_right _ (List.getElem_mem hjB)) _ (List.getElem_mem _))
  · have hj2 : j - B.length < Z2.length := by simp at hj; omega
    have ej : (B ++ Z2)[j] = Z2[j - B.length] := List.getElem_append_right (by omega)
    rw [ej]
    left
    exact ud_symm ((List.pairwise_append.1 h).2.2 _ (List.getElem_mem hk) _ (List.getElem_mem _))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA8
/-!
# q850 Task B (vr_aead): the vectored call's parameter `vPP`, its secrets `vSecC`, and the body's buffers (`vbuf`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- Equal doublewords have equal bytes. -/
theorem r8_of_r64 {m1 m2 : Memory} {x : BitVec 64} (h : m1.read64 x = m2.read64 x) :
    ∀ q, q < 8 → m1.read8 (x + BitVec.ofNat 64 q) = m2.read8 (x + BitVec.ofNat 64 q) := by
  have h' := congrArg BitVec.toNat h
  rw [readLe_read64, readLe_read64] at h'
  simp only [readLe, BitVec.add_assoc] at h'
  have e : ∀ (m : Memory) (q : Nat), (m.read8 (x + BitVec.ofNat 64 q)).toNat < 256 := fun m q => (m.read8 _).isLt
  have a1 := e m1 0; have a2 := e m1 1; have a3 := e m1 2; have a4 := e m1 3
  have a5 := e m1 4; have a6 := e m1 5; have a7 := e m1 6; have a8 := e m1 7
  have c1 := e m2 0; have c2 := e m2 1; have c3 := e m2 2; have c4 := e m2 3
  have c5 := e m2 4; have c6 := e m2 5; have c7 := e m2 6; have c8 := e m2 7
  simp only [BitVec.add_zero] at a1 c1
  have n : ∀ (m : Memory), (m.read8 x).toNat + 256 * ((m.read8 (x + 1#64)).toNat + 256 * ((m.read8 (x + (1#64 + 1#64))).toNat + 256 * ((m.read8 (x + (1#64 + (1#64 + 1#64)))).toNat + 256 * ((m.read8 (x + (1#64 + (1#64 + (1#64 + 1#64))))).toNat + 256 * ((m.read8 (x + (1#64 + (1#64 + (1#64 + (1#64 + 1#64)))))).toNat + 256 * ((m.read8 (x + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + 1#64))))))).toNat + 256 * ((m.read8 (x + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + 1#64)))))))).toNat + 256 * 0))))))) = (m.read8 x).toNat + 256 * ((m.read8 (x + BitVec.ofNat 64 1)).toNat + 256 * ((m.read8 (x + BitVec.ofNat 64 2)).toNat + 256 * ((m.read8 (x + BitVec.ofNat 64 3)).toNat + 256 * ((m.read8 (x + BitVec.ofNat 64 4)).toNat + 256 * ((m.read8 (x + BitVec.ofNat 64 5)).toNat + 256 * ((m.read8 (x + BitVec.ofNat 64 6)).toNat + 256 * ((m.read8 (x + BitVec.ofNat 64 7)).toNat))))))) := fun m => by
    simp
  rw [n, n] at h'
  intro q hq
  apply BitVec.eq_of_toNat_eq
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [BitVec.add_zero]; omega
  all_goals omega

theorem iov_out (obs ibs : List (BitVec 64)) (ios : List Nat) (hl : ibs.length = ios.length) :
    (obs.zip (ibs.zip ios)).map Iovec.outBuf = obs.zip ios := by
  induction obs generalizing ibs ios with
  | nil => rfl
  | cons o os ih =>
    cases ibs with
    | nil => cases ios with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons i is => cases ios with
      | nil => simp at hl
      | cons l ls =>
        simp only [List.zip_cons_cons, List.map_cons, Iovec.outBuf]
        rw [ih is ls (by simpa using hl)]

theorem iov_in (obs ibs : List (BitVec 64)) (ios : List Nat) (hl : ibs.length = ios.length)
    (hlo : obs.length = ios.length) :
    (obs.zip (ibs.zip ios)).map Iovec.inBuf = ibs.zip ios := by
  induction obs generalizing ibs ios with
  | nil => cases ios with
    | nil => cases ibs <;> simp_all
    | cons _ _ => simp at hlo
  | cons o os ih =>
    cases ibs with
    | nil => cases ios with
      | nil => simp at hlo
      | cons _ _ => simp at hl
    | cons i is => cases ios with
      | nil => simp at hl
      | cons l ls =>
        simp only [List.zip_cons_cons, List.map_cons, Iovec.inBuf]
        rw [ih is ls (by simpa using hl) (by simpa using hlo)]

theorem iov_len (obs ibs : List (BitVec 64)) (ios : List Nat) (hl : ibs.length = ios.length)
    (hlo : obs.length = ios.length) : (obs.zip (ibs.zip ios)).length = ios.length := by
  simp [List.length_zip, hl, hlo]

/-- **The body's buffers** at a body state. -/
theorem vbuf (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) O' Q' bb nn tt c w)
    (hl : ibs.length = ios.length) (hlo : obs.length = ios.length) {x : BitVec 64 × Nat}
    (hx : x ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs) :
    x.1.toNat + x.2 ≤ 2 ^ 48 ∧ ∀ a, InRange x.1 x.2 a →
      IsRw w.mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ ¬ InLive p.O a ∧
      InLive (p.L ++ vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) a := by
  have hxU : x ∈ vU kind vs ads ios ip nb aa ia tb abs ibs obs := (vU_perm hl hlo).mem_iff.2 hx
  have hr' := hr
  unfold vLG at hr'
  rw [← List.append_nil (_ ++ _)] at hr'
  obtain ⟨hb, -, hin, -⟩ := ur_in2 hz hr' hxU
  obtain ⟨-, b1, -⟩ := Q850.Seal.blk_in (n := x.2) hb (Nat.le_refl _)
  refine ⟨b1, fun a ha => ?_⟩
  have hL : InLive (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) a := by
    unfold vLG; exact hin a ha
  obtain ⟨e, he, hea⟩ := hL
  have h2 := hr.lx e he a hea
  exact ⟨lx_rw hz hr ⟨e, he, hea⟩, h2.2.1, h2.2.2, h2.1, fun h => h2.1 ((lfv hz).2.2.2 a h),
    ⟨e, List.mem_append_right _ he, hea⟩⟩

/-- A range in the first `0xf0` bytes of `do_vec`'s frame is scratch. -/
theorem vq_scr (hz : VEnv k H E C env p s Y kind vs j) {c n : Nat} (hcn : c + n ≤ 0xf0) {a : BitVec 64}
    (h : InRange (vq p + BitVec.ofNat 64 c) n a) : DrvScratch p a := by
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  simp only [drvStackNeed, mainFrameSize] at hlo h48
  unfold InRange at h
  rw [toNat_add_ofNat _ _ (by omega)] at h
  unfold DrvScratch stackBelow; omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA9
/-!
# q850 Task B (vr_aead): the vectored call's buffers, membership and aliasing (`vpre_mem`, `vpre_alias`)

`vPre … = [nonce] ++ ads ++ ins ++ outs (unless in place) ++ tag`: `vLc = vPre ++ [ad array, iovec array]`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vLc_eq (kind : Nat) (vs ads ios : List Nat) (ip : Bool) (nb aa ia tb : BitVec 64)
    (abs ibs obs : List (BitVec 64)) :
    vLc kind vs ads ios ip nb aa ia tb abs ibs obs =
      vPre kind vs ads ios ip nb tb abs ibs obs ++ [(aa, 16 * ads.length), (ia, 24 * ios.length)] := by
  simp [vLc, vPre, List.append_assoc]

theorem vpre_pw (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) O' Q' bb nn tt c w)
    (hl : ibs.length = ios.length) (hlo : obs.length = ios.length) :
    (vPre kind vs ads ios ip nb tb abs ibs obs).Pairwise UD ∧
      ∀ x ∈ vPre kind vs ads ios ip nb tb abs ibs obs, ∀ y ∈ [(aa, 16 * ads.length), (ia, 24 * ios.length)],
        UD x y := by
  have h := vLc_pw hz hr hl hlo
  rw [vLc_eq] at h
  exact ⟨(List.pairwise_append.1 h).1, (List.pairwise_append.1 h).2.2⟩

/-- Every input and output of the call is in `vPre`. -/
theorem vpre_mem {ads ios : List Nat} {ip : Bool} {nb tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    (hip : ip = true → obs = ibs) {Z1 Z2 : List (BitVec 64 × Nat)} (hZ : Z1 ++ Z2 = uTag kind vs tb) :
    ∀ x ∈ ([(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ Z1) ++ (obs.zip ios ++ Z2),
      x ∈ vPre kind vs ads ios ip nb tb abs ibs obs := by
  intro x hx
  have hT : ∀ x, x ∈ Z1 ∨ x ∈ Z2 → x ∈ uTag kind vs tb := fun x h => by
    rw [← hZ]; exact List.mem_append.2 h
  unfold vPre
  simp only [List.mem_append] at hx ⊢
  rcases hx with (((h | h) | h) | h) | (h | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr (hT x (Or.inl h))
  · cases ip
    · exact Or.inl (Or.inr (by simpa [vOB] using h))
    · rw [hip rfl] at h; exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr (hT x (Or.inr h))

theorem vpre_sub {kind : Nat} {vs ads ios : List Nat} {ip : Bool} {nb aa ia tb : BitVec 64}
    {abs ibs obs : List (BitVec 64)} {x : BitVec 64 × Nat} (h : x ∈ vPre kind vs ads ios ip nb tb abs ibs obs) :
    x ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs := by
  rw [vLc_eq]; exact List.mem_append_left _ h

/-- The arrays are in `vLc`. -/
theorem varr_mem {kind : Nat} {vs ads ios : List Nat} {ip : Bool} {nb aa ia tb : BitVec 64}
    {abs ibs obs : List (BitVec 64)} {x : BitVec 64 × Nat} (h : x ∈ [(ia, 24 * ios.length), (aa, 16 * ads.length)]) :
    x ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs := by
  rw [vLc_eq]
  refine List.mem_append_right _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢
  exact h.symm

/-- The aliasing of the call's outputs and inputs. -/
theorem vpre_alias {ads ios : List Nat} {ip : Bool} {nb tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    (hla : abs.length = ads.length) (hl : ibs.length = ios.length)
    (hip : ip = true → obs = ibs) {Z1 Z2 : List (BitVec 64 × Nat)} (hZ : Z1 ++ Z2 = uTag kind vs tb)
    (hpw : (vPre kind vs ads ios ip nb tb abs ibs obs).Pairwise UD) :
    (obs.zip ios ++ Z2).Pairwise UD ∧
    ∀ (j : Nat) (hj : j < (obs.zip ios ++ Z2).length) (k : Nat)
      (hk : k < ([(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ Z1).length),
      UD (obs.zip ios ++ Z2)[j] ([(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ Z1)[k] ∨
        ((j, k) ∈ (List.range ios.length).map (fun j => (j, 1 + ads.length + j)) ∧
          (obs.zip ios ++ Z2)[j].1 = ([(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ Z1)[k].1) := by
  cases ip
  · have e : vPre kind vs ads ios false nb tb abs ibs obs =
        [(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ obs.zip ios ++ (Z1 ++ Z2) := by
      rw [hZ]; simp [vPre, vOB]
    rw [e] at hpw
    have hp : (([(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ Z1) ++ (obs.zip ios ++ Z2)).Pairwise UD := by
      refine pw_perm ?_ hpw
      refine List.perm_iff_count.2 fun x => ?_
      simp only [List.count_append]
      omega
    refine ⟨(List.pairwise_append.1 hp).2.1, fun j hj k hk => Or.inl (alias_np hp j hj k hk)⟩
  · have e := hip rfl
    subst e
    have e2 : vPre kind vs ads ios true nb tb abs obs obs =
        [(nb, vs.getD 1 0)] ++ abs.zip ads ++ obs.zip ios ++ Z1 ++ Z2 := by
      rw [List.append_assoc _ Z1 Z2, hZ]; simp [vPre, vOB]
    rw [e2] at hpw
    have hsub : List.Sublist (obs.zip ios ++ Z2) ([(nb, vs.getD 1 0)] ++ abs.zip ads ++ obs.zip ios ++ Z1 ++ Z2) := by
      rw [List.append_assoc, List.append_assoc]
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      exact List.Sublist.append_left (List.sublist_append_right Z1 Z2) _
    refine ⟨hpw.sublist hsub, fun j hj k hk => ?_⟩
    rcases alias_ip hpw j hj k hk with h | ⟨hjB, hkj, heq⟩
    · exact Or.inl h
    · refine Or.inr ⟨List.mem_map.2 ⟨j, List.mem_range.2 (by simp at hjB; omega), ?_⟩, congrArg Prod.fst heq⟩
      simp only [List.length_append, List.length_singleton, List.length_zip] at hkj
      rw [hkj, hla]; simp

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA10
/-!
# q850 Task B (vr_aead): `ApiPre` and `ObjOk` of the vectored call, for any shape of its form (`v_apiPre`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vNst_le (kind : Nat) : vNst kind ≤ 2 := by
  unfold vNst; split <;> (try split) <;> omega

theorem v_apiPre (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {pc : BitVec 64} {cc : Nat} {T0 : Bool → State}
    (hV : VAt H E C env p (vs.getD 0 0) kind s Y (vSG p kind vs ads ios ip nb aa ia tb abs ibs obs) pc
      (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) p.O p.Q
      (p.b - Q850.Seal.costP (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs))
      (p.n - Q850.Seal.costC (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs))
      (p.t - Q850.Seal.costB (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs)) cc T0)
    (hla : abs.length = ads.length) (hl : ibs.length = ios.length) (hlo : obs.length = ios.length)
    (hip : ip = true → obs = ibs) {y : SlotPub} (hy : y ∈ p.ctxs)
    {args : List (BitVec 64)} {Z1 Z2 : List (BitVec 64 × Nat)} {cells : List (BitVec 64)} {allocs : List Nat}
    (hZ : Z1 ++ Z2 = uTag kind vs tb)
    (hcells : cells = [] ∨ cells = [vq p + BitVec.ofNat 64 0x58])
    (hnst : args.length - 8 = vNst kind)
    (hargs : ∀ b (i : Nat) (h : i < args.length), i < 8 → (T0 b).regs.read (BitVec.ofNat 5 i) = args[i])
    (hstk : ∀ b (j : Nat) (h : 8 + j < args.length),
      readLe (T0 b).mem (vq p + BitVec.ofNat 64 (8 * j)) 8 = (args[8 + j]).toNat)
    (hcr : apiFirst (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y) * errFirstPhys +
        (allocs.map mallocPhysCost).sum ≤ p.b - Q850.Seal.costP (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) ∧
      apiFirst (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y) * errFirstCount +
        (allocs.map mapCountCost).sum ≤ p.n - Q850.Seal.costC (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) ∧
      apiFirst (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y) * errFirstBytes +
        (allocs.map mapByteCost).sum ≤ p.t - Q850.Seal.costB (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) ∧
      ∀ r ∈ allocs, r ≤ p.R)
    (b : Bool) :
    ApiPre H E env (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)
      { args := args, ins := [(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ Z1,
        outs := obs.zip ios ++ Z2, cells := cells, arrays := [(ia, 24 * ios.length), (aa, 16 * ads.length)],
        allocs := allocs, inplace := (List.range ios.length).map fun j => (j, 1 + ads.length + j) } (T0 b) ∧
    ObjOk (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y) := by
  have hr := lr_of_vr (hV.r b)
  have hsp : (T0 b).sp = vq p := (hV.r b).sp
  have hd := tokEntry_drvMem hz.he b
  obtain ⟨hLo, hSc, hCx, hOLa⟩ := lfv hz
  have hobj := slot_obj hz.hH hd hy
  have hOL : ∀ e ∈ p.O, e ∈ p.L := fun e he => (tokEntry_drvMem hz.he false).2.2.2.2.1.2.2.1 e he
  obtain ⟨hslo, h48, hq, -⟩ := vq_facts hz
  simp only [drvStackNeed, mainFrameSize] at hslo h48
  have hB := fun x (hx : x ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs) => vbuf hz hr hl hlo hx
  have hpw := vpre_pw hz hr hl hlo
  have hal := vpre_alias hla hl hip hZ hpw.1
  have hM := vpre_mem (ads := ads) (ios := ios) (nb := nb) (abs := abs) hip hZ
  -- the cell
  have hc58 : ∀ a, InRange (vq p + BitVec.ofNat 64 0x58) 8 a →
      DrvScratch p a ∧ env.others a ∧ (vq p).toNat + 0x58 ≤ a.toNat := fun a ha => by
    have h1 := vq_scr hz (c := 0x58) (n := 8) (by omega) ha
    refine ⟨h1, (hSc a h1).1, ?_⟩
    unfold InRange at ha; rw [toNat_add_ofNat _ _ (by omega)] at ha; omega
  have hcm : ∀ c ∈ cells, c = vq p + BitVec.ofNat 64 0x58 := fun c hc => by
    rcases hcells with rfl | rfl
    · simp at hc
    · simpa using hc
  -- every buffer, cell and array byte
  have hIO : ∀ x ∈ ([(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ Z1) ++ (obs.zip ios ++ Z2) ++
      [(ia, 24 * ios.length), (aa, 16 * ads.length)], x ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs :=
    fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · exact vpre_sub (hM x h)
      · exact varr_mem h
  have hnS : ∀ a, InRange (vq p) (8 * (args.length - 8)) a → DrvScratch p a := fun a ha => by
    rw [hnst] at ha
    have := vNst_le kind
    exact vq_scr hz (c := 0) (n := 8 * vNst kind) (by omega) (by simpa using ha)
  have hAll : ∀ x ∈ ([(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ Z1) ++ (obs.zip ios ++ Z2) ++
      [(ia, 24 * ios.length), (aa, 16 * ads.length)], ∀ a, InBuf x a →
      CallerMem env (p.L ++ vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) p.O a ∧
      ¬ stackBelow p.stackLo (T0 b).sp a ∧ ¬ StackArgBytes (T0 b) (args.length - 8) a ∧ ¬ CtxObj y.q a :=
    fun x hx a ha => by
      obtain ⟨-, h2, -, h4, h5, h6⟩ := (hB x (hIO x hx)).2 a ha
      refine ⟨Or.inl ⟨h6, h5⟩, fun h => h2 (hSc a (scr_belowV hz (by rw [← hsp]; exact h))).1,
        fun h => h2 (hSc a (hnS a (by rw [← hsp]; exact h))).1, fun h => h4 (hCx y hy a h)⟩
  refine ⟨?_, hobj.1, ctxBlock y, List.mem_append_left _ hobj.2.1, hobj.2.2.1,
    fun a h => (hobj.2.2.2.2 a h).1⟩
  unfold ApiPre
  refine ⟨hr.inv, hr.einv, fun e he => List.mem_append_left _ (hOL e he), hcr.1, hcr.2.1,
    hcr.2.2.1, (hz.he.2.2.2.2.1 false).2.2.2.2.1, hcr.2.2.2, vhooks hz hr, ?_, ?_, ?_, ?_, ?_,
    (hal.1.imp fun h => h), fun j hj k hk => hal.2 j hj k hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- arguments
    refine ⟨fun i hi h8 _ => hargs b i hi h8, fun j hj => ?_⟩
    rw [hsp]; exact hstk b j hj
  · -- bounds
    intro x hx
    unfold Shape.all at hx
    rcases List.mem_append.1 hx with hx | h
    rotate_left
    · exact (hB x (hIO x (List.mem_append_right _ h))).1
    rcases List.mem_append.1 hx with hx | h
    rotate_left
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      rw [hcm c hc]; show (vq p + BitVec.ofNat 64 0x58).toNat + 8 ≤ 2 ^ 48
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    rcases List.mem_append.1 hx with h | h
    · exact (hB x (hIO x (List.mem_append_left _ (List.mem_append_left _ h)))).1
    · exact (hB x (hIO x (List.mem_append_left _ (List.mem_append_right _ h)))).1
  · -- readable
    intro x hx a ha
    rcases List.mem_append.1 hx with h | h
    · exact isReadable_of_rw ((hB x (hIO x (List.mem_append_left _ (List.mem_append_left _ h)))).2 a ha).1
    · exact isReadable_of_rw ((hB x (hIO x (List.mem_append_right _ h))).2 a ha).1
  · -- writable
    intro x hx a ha
    rcases List.mem_append.1 hx with h | h
    · exact ((hB x (hIO x (List.mem_append_left _ (List.mem_append_right _ h)))).2 a ha).1
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      rw [hcm c hc] at ha
      exact (lr_rw hz hr (hc58 a ha).1).1
  · -- per byte
    intro x hx a ha
    unfold Shape.all at hx
    rcases List.mem_append.1 hx with hx | h
    rotate_left
    · exact hAll x (List.mem_append_right _ h) a ha
    rcases List.mem_append.1 hx with hx | h
    rotate_left
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      rw [hcm c hc] at ha
      obtain ⟨-, ho, hge⟩ := hc58 a ha
      refine ⟨Or.inr ho, fun h => ?_, fun h => ?_, fun h => (hLo a (hCx y hy a h)).1 ho⟩
      · rw [hsp] at h; unfold stackBelow at h; omega
      · unfold StackArgBytes InRange at h; rw [hsp, hnst] at h; have := vNst_le kind; omega
    rcases List.mem_append.1 hx with h | h
    · exact hAll x (List.mem_append_left _ (List.mem_append_left _ h)) a ha
    · exact hAll x (List.mem_append_left _ (List.mem_append_right _ h)) a ha
  · -- outputs and inputs vs cells and arrays
    intro o ho x hx a hoa hxa
    have hoP : o ∈ vPre kind vs ads ios ip nb tb abs ibs obs := by
      rcases List.mem_append.1 ho with h | h
      · exact hM o (List.mem_append_right _ h)
      · exact hM o (List.mem_append_left _ h)
    have hoB := (hB o (vpre_sub hoP)).2 a hoa
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      rw [hcm c hc] at hxa
      exact hoB.2.1 (hc58 a hxa).2.1
    · have : x ∈ [(aa, 16 * ads.length), (ia, 24 * ios.length)] := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; exact h.symm
      exact hpw.2 o hoP x this a hoa hxa
  · -- cells pairwise
    rcases hcells with rfl | rfl
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
  · -- cells vs arrays
    intro c hc x hx a hca hxa
    rw [hcm c hc] at hca
    exact ((hB x (hIO x (List.mem_append_right _ hx))).2 a hxa).2.1 (hc58 a hca).2.1
  · -- secrets in caller memory
    intro a ha
    rcases ha.1 with (⟨x, hx, hqx⟩ | hs) | ⟨e, he, hea⟩
    · have := ctxObj_live hz.hH hd hx hqx
      exact Or.inl ⟨inLive_app_l this.1, this.2⟩
    · exact Or.inr (hSc a hs).1
    · have heU : e ∈ vU kind vs ads ios ip nb aa ia tb abs ibs obs := by
        unfold vU
        rcases List.mem_append.1 he with h | h
        · exact List.mem_append_left _ h
        · split at h
          · exact List.mem_append_right _ h
          · simp at h
      have := (hB e ((vU_perm hl hlo).mem_iff.1 heU)).2 a hea
      exact Or.inl ⟨this.2.2.2.2.2, this.2.2.2.2.1⟩
  · -- cells and arrays hold no secret
    intro x hx a hxa hs
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      rw [hcm c hc] at hxa
      exact hs.2.2.1 hxa
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact hs.2.2.2.2 hxa
      · exact hs.2.2.2.1 hxa
  · -- stack arguments
    intro a ha
    have ha' : InRange (vq p) (8 * (args.length - 8)) a := by
      unfold StackArgBytes at ha; rw [hsp] at ha; exact ha
    refine ⟨fun hs => hs.2.1 (by rw [← hnst]; exact ha'), isReadable_of_rw (lr_rw hz hr (hnS a ha')).1⟩
  · intro i hi _ h; exact h.2 (Or.inl (by omega))
  · intro h; exact h.2 (Or.inr rfl)
  · -- the stack
    refine ⟨?_, ?_, fun a ha => ?_⟩
    · show p.stackLo.toNat + ctxStackNeed ≤ (T0 b).sp.toNat
      rw [hsp, hq]; simp only [ctxStackNeed]; omega
    · show (T0 b).sp.toNat ≤ 2 ^ 48
      rw [hsp, hq]; omega
    · exact lr_rw hz hr (scr_belowV hz (by rw [← hsp]; exact ha))
  · intro a ha
    exact (hSc a (scr_belowV hz (by rw [← hsp]; exact ha))).1

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA11
/-!
# q850 Task B (vr_aead): the three shapes as `v_apiPre` instances, the stack arguments and the credits
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vArgs_len (kind : Nat) (q ia tb cl nb aa : BitVec 64) (nio tg nl nad : Nat) :
    (vArgs kind q ia tb cl nb aa nio tg nl nad).length - 8 = vNst kind := by
  unfold vArgs vNst; split <;> (try split) <;> rfl

/-- The stack arguments `vMem` stores. -/
theorem vstk (kind : Nat) (q ia tb cl nb aa : BitVec 64) (nio tg nl nad : Nat) (m : Memory) (j : Nat)
    (h : 8 + j < (vArgs kind q ia tb cl nb aa nio tg nl nad).length) :
    readLe (vMem p kind aa nad m) (vq p + BitVec.ofNat 64 (8 * j)) 8 =
      ((vArgs kind q ia tb cl nb aa nio tg nl nad)[8 + j]).toNat := by
  rw [← readLe_read64]
  congr 1
  unfold vMem
  by_cases h0 : kind = 0
  · have hj : j = 0 ∨ j = 1 := by simp [vArgs, h0] at h; omega
    simp only [vArgs, h0, if_true] at h ⊢
    rcases hj with rfl | rfl
    · rw [read64_write64_apart _ _ _ _ (vq_ap 0 8 (by decide) (by decide) (by decide))]
      exact read64_write64_same _ _ _
    · exact read64_write64_same _ _ _
  · by_cases h1 : kind = 1
    · simp [vArgs, h1] at h; omega
    · have hj : j = 0 := by simp [vArgs, h0, h1] at h; omega
      subst hj
      simp only [vArgs, h0, h1, if_false]
      exact read64_write64_same _ _ _

/-- The credits of the call. -/
theorem v_cr {A : Live} {ios : List Nat} (hcr : CR p A (if kind = 1 then vtagR kind vs ios else []))
    {P : ApiArgs} (hO : P.O = p.O) (allocs : List Nat)
    (hal : allocs = if kind = 1 ∧ 16 < ios.length then [24 * ios.length + 8] else []) :
    apiFirst P * errFirstPhys + (allocs.map mallocPhysCost).sum ≤ p.b - Q850.Seal.costP A ∧
    apiFirst P * errFirstCount + (allocs.map mapCountCost).sum ≤ p.n - Q850.Seal.costC A ∧
    apiFirst P * errFirstBytes + (allocs.map mapByteCost).sum ≤ p.t - Q850.Seal.costB A ∧
    ∀ r ∈ allocs, r ≤ p.R := by
  obtain ⟨c1, c2, c3, c4⟩ := hcr
  unfold apiFirst; rw [hO]
  unfold errIfFirst at c1 c2 c3
  subst hal
  by_cases h1 : kind = 1 ∧ 16 < ios.length
  · rw [if_pos h1]
    rw [if_pos h1.1] at c1 c2 c3 c4
    have e : vtagR kind vs ios = [oReq (24 * ios.length)] := by
      unfold vtagR; rw [if_pos h1.1, if_pos h1.2]
    rw [e] at c1 c2 c3 c4
    have em : max (24 * ios.length) 1 + 8 = 24 * ios.length + 8 := by omega
    simp only [reqsPhys, reqsCount, reqsBytes, oReq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, em, Bool.false_eq_true, if_false] at c1 c2 c3 c4 ⊢
    refine ⟨by split <;> split at c1 <;> simp_all <;> omega, by split <;> split at c2 <;> simp_all <;> omega,
      by split <;> split at c3 <;> simp_all <;> omega, ?_⟩
    intro r hr; simp at hr; subst hr; exact c4 _ (List.mem_singleton_self _)
  · rw [if_neg h1]
    have e : reqsPhys (if kind = 1 then vtagR kind vs ios else []) = 0 ∨ True := Or.inr trivial
    clear e
    have z1 : 0 ≤ reqsPhys (if kind = 1 then vtagR kind vs ios else []) := Nat.zero_le _
    have z2 : 0 ≤ reqsCount (if kind = 1 then vtagR kind vs ios else []) := Nat.zero_le _
    have z3 : 0 ≤ reqsBytes (if kind = 1 then vtagR kind vs ios else []) := Nat.zero_le _
    simp only [List.map_nil, List.sum_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨by split <;> split at c1 <;> simp_all <;> omega, by split <;> split at c2 <;> simp_all <;> omega,
      by split <;> split at c3 <;> simp_all <;> omega⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA12
/-!
# q850 Task B (vr_aead): `ApiPre` and `ObjOk` of each kind's call at the callee's entry (`v_api`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

section
variable {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64}
  {abs ibs obs : List (BitVec 64)} {y : SlotPub}

theorem vShape_eq (hk : kind ≤ 2) (hla : abs.length = ads.length) (hl : ibs.length = ios.length)
    (hlo : obs.length = ios.length) :
    vShape kind (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y) =
      { args := vArgs kind y.q ia tb (vq p + BitVec.ofNat 64 0x58) nb aa ios.length (vs.getD 2 0) (vs.getD 1 0)
          ads.length,
        ins := [(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ (if kind = 2 then uTag kind vs tb else []),
        outs := obs.zip ios ++ (if kind = 0 then uTag kind vs tb else []),
        cells := if kind = 2 then [] else [vq p + BitVec.ofNat 64 0x58],
        arrays := [(ia, 24 * ios.length), (aa, 16 * ads.length)],
        allocs := if kind = 1 ∧ 16 < ios.length then [24 * ios.length + 8] else [],
        inplace := (List.range ios.length).map fun j => (j, 1 + ads.length + j) } := by
  have e1 := iov_in obs ibs ios hl hlo
  have e2 := iov_out obs ibs ios hl
  have e3 := iov_len obs ibs ios hl hlo
  have e4 : (abs.zip ads).length = ads.length := by simp [hla]
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · simp only [vShape, sealvShape, vPP, vecArrays, iovInplace, vArgs, uTag, if_true, e1, e2, e3, e4]
    simp
  · simp only [vShape, openvShape, vPP, vecArrays, iovInplace, vArgs, uTag, e1, e2, e3, e4]
    simp
  · simp only [vShape, openvdShape, vPP, vecArrays, iovInplace, vArgs, uTag, e1, e2, e3, e4]
    simp

end

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA13
/-!
# q850 Task B (vr_aead): `ApiPre` and `ObjOk` of the call at `VCall` (`v_api`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem v_api (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {W T0 : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W)
    (hC : VCall H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W T0)
    {y : SlotPub} (hy : y ∈ p.ctxs) (hq : Q850.Seal.sq p (vs.getD 0 0) = y.q) (b : Bool) :
    ApiPre H E env (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)
      (vShape kind (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)) (T0 b) ∧
    ObjOk (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y) := by
  have hk : kind ≤ 2 := hz.hF.kle
  have hloc := hW.loc b
  rw [vShape_eq hk hloc.labs hloc.libs hloc.lobs]
  refine v_apiPre hz hC.va hloc.labs hloc.libs hloc.lobs hloc.oip hy ?_ ?_ (vArgs_len _ _ _ _ _ _ _ _ _ _ _)
    ?_ ?_ (v_cr hW.cr rfl _ rfl) b
  · rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> simp [uTag]
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro b' i hi h8
    have := hC.args b' i (by rw [hq]; exact hi) h8
    rw [this]
    simp only [hq]
  · intro b' j hj
    rw [hC.mem b']
    exact vstk kind _ _ _ _ _ _ _ _ _ _ _ j hj

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA14
/-!
# q850 Task B (vr_aead): the call's low inputs (`v_low`)

`vSecC` drops from `vSG` the argument registers, `x30`, the stack arguments, the result cell and the two
argument arrays: all hold the same values in both runs.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vArgs_len8 (kind : Nat) (q ia tb cl nb aa : BitVec 64) (nio tg nl nad : Nat) :
    8 ≤ (vArgs kind q ia tb cl nb aa nio tg nl nad).length := by
  unfold vArgs; split <;> (try split) <;> simp

/-- Equal doublewords at every aligned offset give equal bytes. -/
theorem bytes_of_words {m1 m2 : Memory} {base : BitVec 64} {N : Nat} (hb : base.toNat + N < 2 ^ 64)
    (h : ∀ c, c % 8 = 0 → c + 8 ≤ N → m1.read64 (base + BitVec.ofNat 64 c) = m2.read64 (base + BitVec.ofNat 64 c))
    (h8 : N % 8 = 0) : ∀ a, InRange base N a → m1.read8 a = m2.read8 a := by
  intro a ha
  unfold InRange at ha
  have e : a = base + BitVec.ofNat 64 ((a.toNat - base.toNat) - (a.toNat - base.toNat) % 8) +
      BitVec.ofNat 64 ((a.toNat - base.toNat) % 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e]
  exact r8_of_r64 (h _ (by omega) (by omega)) _ (by omega)

theorem vq_off {a : BitVec 64} (hq : (vq p).toNat + 0x60 ≤ 2 ^ 64) (ha : ¬ InRange (vq p) 0x60 a) (c : Nat)
    (hc : c + 8 ≤ 0x60) : Off a (vq p + BitVec.ofNat 64 c) 8 := by
  unfold InRange at ha; unfold Off
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `vMem` keeps the bytes off `[vq, vq + 0x60)`. -/
theorem vMem_off {kind : Nat} {aa : BitVec 64} {nad : Nat} (m : Memory) (hq : (vq p).toNat + 0x60 ≤ 2 ^ 64)
    {a : BitVec 64} (ha : ¬ InRange (vq p) 0x60 a) : (vMem p kind aa nad m).read8 a = m.read8 a := by
  unfold vMem
  have h0 := vq_off hq ha 0 (by omega)
  have h8 := vq_off hq ha 8 (by omega)
  have h58 := vq_off hq ha 0x58 (by omega)
  split
  · rw [read8_write64_off _ _ _ _ h8, read8_write64_off _ _ _ _ h0, read8_write64_off _ _ _ _ h58]
  · split
    · rw [read8_write64_off _ _ _ _ h58]
    · rw [read8_write64_off _ _ _ _ h0, read8_write64_off _ _ _ _ h58]

theorem vMem_58 (kind : Nat) (aa : BitVec 64) (nad : Nat) (m : Memory) :
    (vMem p kind aa nad m).read64 (vq p + BitVec.ofNat 64 0x58) = 0#64 := by
  unfold vMem
  have a0 := vq_ap (p := p) 0x58 0 (by decide) (by decide) (by decide)
  have a8 := vq_ap (p := p) 0x58 8 (by decide) (by decide) (by decide)
  split
  · rw [read64_write64_apart _ _ _ _ a8, read64_write64_apart _ _ _ _ a0, read64_write64_same]
  · split
    · rw [read64_write64_same]
    · rw [read64_write64_apart _ _ _ _ a0, read64_write64_same]

theorem v_low (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {W T0 : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W)
    (hC : VCall H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W T0) (y : SlotPub) :
    LowEq (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y).sec (T0 false) (T0 true) := by
  have hk : kind ≤ 2 := hz.hF.kle
  obtain ⟨hslo, h48, hq, -⟩ := vq_facts hz
  simp only [drvStackNeed, mainFrameSize] at hslo h48
  have hq60 : (vq p).toNat + 0x60 ≤ 2 ^ 64 := by omega
  obtain ⟨hr, hl, hh, hf, hp, hv, hm, rest⟩ := hC.va.xi.low
  have hlA := (hW.loc false).labs
  have hlI := (hW.loc false).libs
  have hlO := (hW.loc false).lobs
  -- the array bytes
  have hbA : (vLc kind vs ads ios ip nb aa ia tb abs ibs obs).Pairwise UD := vLc_pw hz (lr_of_vr (hC.va.r false)) hlI hlO
  have hoff : ∀ x ∈ [(ia, 24 * ios.length), (aa, 16 * ads.length)], ∀ a, InRange x.1 x.2 a →
      ¬ InRange (vq p) 0x60 a ∧ x.1.toNat + x.2 ≤ 2 ^ 48 := fun x hx a ha => by
    have hB := vbuf hz (lr_of_vr (hC.va.r false)) hlI hlO (varr_mem hx)
    refine ⟨fun h => (hB.2 a ha).2.1 ((lfv hz).2.1 a (vq_scr hz (c := 0) (n := 0x60) (by omega) (by simpa using h))).1, hB.1⟩
  have hTW : ∀ b a, ¬ InRange (vq p) 0x60 a → (T0 b).mem.read8 a = (W b).mem.read8 a := fun b a ha => by
    rw [hC.mem b]; exact vMem_off _ hq60 ha
  have hAr : ∀ a, InRange aa (16 * ads.length) a → (T0 false).mem.read8 a = (T0 true).mem.read8 a := fun a ha => by
    obtain ⟨ho, hb⟩ := hoff (aa, 16 * ads.length) (by simp) a ha
    rw [hTW false a ho, hTW true a ho]
    refine bytes_of_words (by simp only at hb; omega) (fun c hc8 hcN => ?_) (by omega) a ha
    have hi : c / 16 < ads.length := by omega
    rcases Nat.lt_or_ge (c % 16) 8 with h1 | h1
    · have e : c = 16 * (c / 16) := by omega
      rw [e, ((hW.loc false).aEnt _ hi).1, ((hW.loc true).aEnt _ hi).1]
    · have e : c = 16 * (c / 16) + 8 := by omega
      rw [e, ((hW.loc false).aEnt _ hi).2, ((hW.loc true).aEnt _ hi).2]
  have hIr : ∀ a, InRange ia (24 * ios.length) a → (T0 false).mem.read8 a = (T0 true).mem.read8 a := fun a ha => by
    obtain ⟨ho, hb⟩ := hoff (ia, 24 * ios.length) (by simp) a ha
    rw [hTW false a ho, hTW true a ho]
    refine bytes_of_words (by simp only at hb; omega) (fun c hc8 hcN => ?_) (by omega) a ha
    have hi : c / 24 < ios.length := by omega
    rcases (show c % 24 = 0 ∨ c % 24 = 8 ∨ c % 24 = 16 by omega) with h1 | h1 | h1
    · have e : c = 24 * (c / 24) := by omega
      rw [e, ((hW.loc false).iEnt _ hi).1, ((hW.loc true).iEnt _ hi).1]
    · have e : c = 24 * (c / 24) + 8 := by omega
      rw [e, ((hW.loc false).iEnt _ hi).2.1, ((hW.loc true).iEnt _ hi).2.1]
    · have e : c = 24 * (c / 24) + 16 := by omega
      rw [e, ((hW.loc false).iEnt _ hi).2.2, ((hW.loc true).iEnt _ hi).2.2]
  have hCl : ∀ a, InRange (vq p + BitVec.ofNat 64 0x58) 8 a → (T0 false).mem.read8 a = (T0 true).mem.read8 a :=
    fun a ha => by
      refine bytes_of_words (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (fun c hc8 hcN => ?_) (by omega) a ha
      have e : c = 0 := by omega
      subst e
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [hC.mem false, hC.mem true, vMem_58, vMem_58]
  have hSt : ∀ a, InRange (vq p) (8 * vNst kind) a → (T0 false).mem.read8 a = (T0 true).mem.read8 a :=
    fun a ha => by
      have := vNst_le kind
      refine bytes_of_words (by omega) (fun c hc8 hcN => ?_) (by omega) a ha
      have hj : 8 + c / 8 < (vArgs kind (Q850.Seal.sq p (vs.getD 0 0)) ia tb (vq p + BitVec.ofNat 64 0x58) nb aa
          ios.length (vs.getD 2 0) (vs.getD 1 0) ads.length).length := by
        have := vArgs_len kind (Q850.Seal.sq p (vs.getD 0 0)) ia tb (vq p + BitVec.ofNat 64 0x58) nb aa
          ios.length (vs.getD 2 0) (vs.getD 1 0) ads.length
        omega
      have e : c = 8 * (c / 8) := by omega
      apply BitVec.eq_of_toNat_eq
      rw [e, readLe_read64, readLe_read64, hC.mem false, hC.mem true, vstk _ _ _ _ _ _ _ _ _ _ _ _ _ hj,
        vstk _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
  refine ⟨fun i hi => ?_, hl, hh, hf, hp, hv, fun a ha => ?_, rest⟩
  · by_cases h : i.toNat < 8 ∨ i = 30#5
    · rcases h with h | h
      · have hlen : i.toNat < (vArgs kind (Q850.Seal.sq p (vs.getD 0 0)) ia tb (vq p + BitVec.ofNat 64 0x58) nb aa
            ios.length (vs.getD 2 0) (vs.getD 1 0) ads.length).length := by
          have := vArgs_len8 kind (Q850.Seal.sq p (vs.getD 0 0)) ia tb (vq p + BitVec.ofNat 64 0x58) nb aa
            ios.length (vs.getD 2 0) (vs.getD 1 0) ads.length
          omega
        have e : i = BitVec.ofNat 5 i.toNat := by simp
        rw [e, hC.args false _ hlen h, hC.args true _ hlen h]
      · subst h; rw [hC.r30 false, hC.r30 true]
    · exact hr i fun hs => hi ⟨hs, h⟩
  · by_cases h1 : InRange (vq p) (8 * vNst kind) a
    · exact hSt a h1
    by_cases h2 : InRange (vq p + BitVec.ofNat 64 0x58) 8 a
    · exact hCl a h2
    by_cases h3 : InRange aa (16 * ads.length) a
    · exact hAr a h3
    by_cases h4 : InRange ia (24 * ios.length) a
    · exact hIr a h4
    exact hm a fun hs => ha ⟨hs, h1, h2, h3, h4⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA15
/-!
# q850 Task B (vr_aead): the verdict of `openv`/`openvd` on the bytes read (`segs`, `openv_verdict`, `openvd_verdict`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New
namespace Q850.Vec

theorem segs_append (sd : Bytes) : ∀ (o : Nat) (A B : List Nat), segs sd o (A ++ B) = segs sd o A ++ segs sd (o + A.sum) B
  | o, [], B => by simp [segs]
  | o, n :: A, B => by
    simp only [List.cons_append, segs, List.sum_cons, segs_append sd (o + n) A B, Nat.add_assoc]

theorem takeAll_segs (sd : Bytes) : ∀ (ns : List Nat) (st : St), st.pos + ns.sum ≤ sd.length →
    takeAll sd st ns = some (segs sd st.pos ns, { st with pos := st.pos + ns.sum })
  | [], st, _ => by simp [takeAll, segs]
  | n :: ns, st, h => by
    simp only [List.sum_cons] at h
    rw [takeAll]
    unfold take?
    rw [if_pos (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [takeAll_segs sd ns _ (by simp only; omega)]
    simp [segs, Nat.add_assoc]

theorem openv_verdict {p : DrvArgs} {s0 : State} {st : St} {c : Ctx} {vs ads ios : List Nat} {ip : Bool}
    (hpos : st.pos = p.pos)
    (hv : tokVerdict s0.os.fs.stdin st p.tok = p.v)
    (htok : parseTok p.tok = some (vtok 1 vs ads ios ip))
    (hc : st.slots[vs.getD 0 0]? = some (some c)) (hz : c.zeroed = false)
    (hle : p.pos + (vs.getD 1 0 + ads.sum + ios.sum) ≤ s0.os.fs.stdin.length) :
    p.v = some (openvOk c ((s0.os.fs.stdin.drop p.pos).take (vs.getD 1 0))
      (segs s0.os.fs.stdin (p.pos + vs.getD 1 0) ads) (segs s0.os.fs.stdin (p.pos + vs.getD 1 0 + ads.sum) ios)) := by
  rw [← hv]
  unfold tokVerdict tokStep
  rw [htok]
  simp only [vtok, Option.bind, stepTok, slot?, hc, hz, Bool.not_false, Bool.true_or, if_true]
  rw [takeAll_segs _ _ _ (by simp only [List.sum_append, List.sum_cons, List.sum_nil, hpos]; omega)]
  simp only [segs_append, hpos]
  have hd : ∀ (x : Bytes) (A B : List Bytes), A.length = ads.length → List.drop (1 + ads.length) (x :: (A ++ B)) = B := by
    intro x A B h; rw [Nat.add_comm, List.drop_succ_cons, ← h, List.drop_left]
  simp [segs, segs_len, Nat.add_assoc, hd]

theorem openvd_verdict {p : DrvArgs} {s0 : State} {st : St} {c : Ctx} {vs ads ios : List Nat} {ip : Bool}
    (hpos : st.pos = p.pos)
    (hv : tokVerdict s0.os.fs.stdin st p.tok = p.v)
    (htok : parseTok p.tok = some (vtok 2 vs ads ios ip))
    (hc : st.slots[vs.getD 0 0]? = some (some c)) (hz : c.zeroed = false)
    (hle : p.pos + (vs.getD 1 0 + ads.sum + ios.sum + vs.getD 2 0) ≤ s0.os.fs.stdin.length) :
    p.v = some (openvdOk c ((s0.os.fs.stdin.drop p.pos).take (vs.getD 1 0))
      (segs s0.os.fs.stdin (p.pos + vs.getD 1 0) ads) (segs s0.os.fs.stdin (p.pos + vs.getD 1 0 + ads.sum) ios)
      ((s0.os.fs.stdin.drop (p.pos + vs.getD 1 0 + ads.sum + ios.sum)).take (vs.getD 2 0))) := by
  rw [← hv]
  unfold tokVerdict tokStep
  rw [htok]
  simp only [vtok, Option.bind, stepTok, slot?, hc, hz, Bool.not_false, Bool.true_or, if_true]
  rw [takeAll_segs _ _ _ (by simp only [List.sum_append, List.sum_cons, List.sum_nil, hpos]; omega)]
  simp only [segs_append, hpos]
  have hd : ∀ (x : Bytes) (A B : List Bytes), A.length = ads.length →
      List.drop (1 + ads.length) (x :: (A ++ B)) = B := by
    intro x A B h; rw [Nat.add_comm, List.drop_succ_cons, ← h, List.drop_left]
  have ht : ∀ (B T : List Bytes), B.length = ios.length → List.take ios.length (B ++ T) = B := by
    intro B T h; rw [← h, List.take_left]
  have hd2 : ∀ (x : Bytes) (A B T : List Bytes), A.length = ads.length → B.length = ios.length →
      List.drop (1 + ads.length + ios.length) (x :: (A ++ B ++ T)) = T := by
    intro x A B T h1 h2
    rw [show 1 + ads.length + ios.length = (A ++ B).length + 1 by simp [h1, h2]; omega, List.drop_succ_cons,
      List.drop_left]
  have hg : ∀ (x : Bytes) (A B : List Bytes) (t : Bytes), A.length = ads.length → B.length = ios.length →
      (x :: (A ++ (B ++ [t])))[1 + (ads.length + ios.length)]? = some t := by
    intro x A B t h1 h2
    rw [show x :: (A ++ (B ++ [t])) = (x :: (A ++ B)) ++ [t] by simp,
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_append, h1, h2]
    rw [show 1 + (ads.length + ios.length) - (ads.length + ios.length + 1) = 0 by omega]; rfl
  simp [segs, segs_len, Nat.add_assoc, hd, ht, hg]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA16
/-!
# q850 Task B (vr_aead): the bytes the call reads, at the callee's entry (`v_bytes`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem segs_get (sd : Bytes) : ∀ (a o : Nat) (ns : List Nat) (i : Nat) (h : i < ns.length),
    (segs sd (a + o) ns)[i]'(by rw [segs_len]; exact h) =
      (sd.drop (a + (offs o ns)[i]?.getD 0)).take ns[i]
  | a, o, [], i, h => by simp at h
  | a, o, n :: ns, 0, _ => by simp [segs, offs]
  | a, o, n :: ns, i + 1, h => by
    simp only [segs, offs, List.getElem_cons_succ, List.getElem?_cons_succ]
    have := segs_get sd a (o + n) ns i (by simpa using h)
    rw [← this]
    simp only [Nat.add_assoc]

theorem offs_le2 : ∀ (o : Nat) (ns : List Nat) (i : Nat) (h : i < ns.length),
    (offs o ns)[i]?.getD 0 + ns[i] ≤ o + ns.sum
  | o, [], i, h => by simp at h
  | o, n :: ns, 0, _ => by simp [offs]
  | o, n :: ns, i + 1, h => by
    simp only [offs, List.getElem_cons_succ, List.getElem?_cons_succ, List.sum_cons]
    have := offs_le2 (o + n) ns i (by simpa using h)
    omega

/-- Chunks in blocks: their bytes are the run's standard input. -/
theorem zip_bytes {m : Memory} {sd : Bytes} {o : Nat} {us : List (BitVec 64)} {ns : List Nat}
    (hl : us.length = ns.length)
    (hb : ∀ i (h : i < ns.length) (h' : i < us.length), bufBytes m (us[i], ns[i]) =
      (sd.drop (p.pos + (offs o ns)[i]?.getD 0)).take ns[i]) :
    (us.zip ns).map (bufBytes m) = segs sd (p.pos + o) ns := by
  apply List.ext_getElem
  · simp [segs_len, hl]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zip]
    have hi : i < ns.length := by simp [segs_len] at h2; exact h2
    exact (hb i hi (by simp at h1; omega)).trans (segs_get sd p.pos o ns i hi).symm

/-- A chunk's bytes at the callee's entry. -/
theorem v_chunk (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {W T0 : Bool → State}
    (hC : VCall H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W T0) (b : Bool)
    (hl : ibs.length = ios.length) (hlo : obs.length = ios.length)
    {u : BitVec 64} {n off : Nat} (hx : (u, n) ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs)
    (hok : Q850.Seal.BlkOk (W b) u n (Q850.Seal.seg p (s b) off n))
    (hle : p.pos + off + n ≤ (s b).os.fs.stdin.length) :
    bufBytes (T0 b).mem (u, n) = ((s b).os.fs.stdin.drop (p.pos + off)).take n := by
  obtain ⟨hslo, h48, hq, -⟩ := vq_facts hz
  simp only [drvStackNeed, mainFrameSize] at hslo h48
  have hB := vbuf hz (lr_of_vr (hC.va.r b)) hl hlo hx
  have h4 := hok.bytes
  rw [Q850.Seal.seg_len hle] at h4
  unfold bufBytes
  simp only
  rw [hC.mem b]
  refine (readBytes_congr fun i hi => ?_).trans h4
  have ha := inRange_off u n i hi (by have := hB.1; simp only at this; omega)
  refine vMem_off _ (by omega) fun h => (hB.2 _ ha).2.1 ?_
  exact ((lfv hz).2.1 _ (vq_scr hz (c := 0) (n := 0x60) (by omega) (by simpa using h))).1

theorem v_bytes (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {W T0 : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W)
    (hC : VCall H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W T0) (b : Bool) :
    bufBytes (T0 b).mem (nb, vs.getD 1 0) = ((s b).os.fs.stdin.drop p.pos).take (vs.getD 1 0) ∧
    (abs.zip ads).map (bufBytes (T0 b).mem) = segs (s b).os.fs.stdin (p.pos + vs.getD 1 0) ads ∧
    (obs.zip (ibs.zip ios)).map (fun v : Iovec => bufBytes (T0 b).mem v.inBuf) =
      segs (s b).os.fs.stdin (p.pos + vs.getD 1 0 + ads.sum) ios ∧
    (kind = 2 → bufBytes (T0 b).mem (tb, vs.getD 2 0) =
      ((s b).os.fs.stdin.drop (p.pos + vs.getD 1 0 + ads.sum + ios.sum)).take (vs.getD 2 0)) := by
  have hloc := hW.loc b
  have hin := hW.inb b
  have hcle := (hC.va.r b).cle
  rw [hz.hF.w.os b] at hcle
  unfold vcG at hcle
  have hle0 : p.pos + vs.getD 1 0 + ads.sum + ios.sum ≤ (s b).os.fs.stdin.length := by split at hcle <;> omega
  refine ⟨?_, ?_, ?_, fun h2 => ?_⟩
  · have := v_chunk hz hC b hloc.libs hloc.lobs (u := nb) (n := vs.getD 1 0) (off := 0) (by simp [vLc]) hin.kn
      (by omega)
    simpa using this
  · refine zip_bytes hloc.labs fun i h h' => ?_
    have hm : (abs[i], ads[i]) ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs := by
      unfold vLc
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_iff_getElem.2
        ⟨i, by simp; omega, by simp⟩))
    have := offs_le2 (vs.getD 1 0) ads i h
    exact v_chunk hz hC b hloc.libs hloc.lobs hm (hin.ka i h h') (by omega)
  · rw [show (obs.zip (ibs.zip ios)).map (fun v : Iovec => bufBytes (T0 b).mem v.inBuf) =
        ((obs.zip (ibs.zip ios)).map Iovec.inBuf).map (bufBytes (T0 b).mem) by simp,
      iov_in obs ibs ios hloc.libs hloc.lobs, Nat.add_assoc]
    refine zip_bytes hloc.libs fun i h h' => ?_
    have hm : (ibs[i], ios[i]) ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs := by
      unfold vLc
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_iff_getElem.2
        ⟨i, by simp; omega, by simp⟩)))
    have := offs_le2 (vs.getD 1 0 + ads.sum) ios i h
    exact v_chunk hz hC b hloc.libs hloc.lobs hm (hin.ki i h h') (by omega)
  · have hm : (tb, vs.getD 2 0) ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs := by
      unfold vLc uTag
      rw [if_neg (by omega)]
      simp
    have hle : p.pos + (vs.getD 1 0 + ads.sum + ios.sum) + vs.getD 2 0 ≤ (s b).os.fs.stdin.length := by
      rw [if_pos h2] at hcle; omega
    have := v_chunk hz hC b hloc.libs hloc.lobs hm (hW.kt2 h2 b) hle
    simpa [Nat.add_assoc] using this

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA17
/-!
# q850 Task B (vr_aead): the context and the verdict (`v_ctx`), the argument arrays (`v_vecs`) at the callee's entry
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem v_ctx (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {W T0 : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W)
    (hC : VCall H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W T0)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    {y : SlotPub} (hy : p.slots[vs.getD 0 0]? = some (some y)) (hyc : y ∈ p.ctxs) (hzy : y.zeroed = false)
    (b : Bool) :
    ∃ c, CtxHolds C env (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y) c (T0 b) ∧
      (kind = 1 → openvOk c (bufBytes (T0 b).mem (nb, vs.getD 1 0)) ((abs.zip ads).map (bufBytes (T0 b).mem))
        ((obs.zip (ibs.zip ios)).map fun v : Iovec => bufBytes (T0 b).mem v.inBuf) = p.v.getD false) ∧
      (kind = 2 → openvdOk c (bufBytes (T0 b).mem (nb, vs.getD 1 0)) ((abs.zip ads).map (bufBytes (T0 b).mem))
        ((obs.zip (ibs.zip ios)).map fun v : Iovec => bufBytes (T0 b).mem v.inBuf)
        (bufBytes (T0 b).mem (tb, vs.getD 2 0)) = p.v.getD false) := by
  obtain ⟨st, hst, hv⟩ := (hz.he.2.2.2.2.1 b).2.2.2.2.2.2
  obtain ⟨c, hcs, hc, ha, ht, hzc⟩ := Q804.Slotop.drvRep_slot' hst hy
  have hcT : C env y.q c (T0 b) := (hC.va.r b).ck y hyc c (vc_at hz b hyc hc)
  obtain ⟨e1, e2, e3, e4⟩ := v_bytes hz hW hC b
  have hcle := (hC.va.r b).cle
  rw [hz.hF.w.os b] at hcle
  unfold vcG at hcle
  have hzc' : c.zeroed = false := by rw [hzc]; exact hzy
  refine ⟨c, ⟨hcT, ha, ht, hzc⟩, fun h1 => ?_, fun h2 => ?_⟩
  · subst h1
    have hv' := openv_verdict hst.1 hv hp hcs hzc' (by simpa using hcle)
    rw [hv', e1, e2, e3]; rfl
  · subst h2
    have hv' := openvd_verdict hst.1 hv hp hcs hzc' (by simpa [Nat.add_assoc] using hcle)
    rw [hv', e1, e2, e3, e4 rfl]; rfl

theorem v_vecs (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {W T0 : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W)
    (hC : VCall H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W T0) (b : Bool) :
    IovecsAt (T0 b).mem ia (obs.zip (ibs.zip ios)) ∧ IvecsAt (T0 b).mem aa (abs.zip ads) := by
  have hloc := hW.loc b
  obtain ⟨hslo, h48, hq, -⟩ := vq_facts hz
  simp only [drvStackNeed, mainFrameSize] at hslo h48
  have hr := lr_of_vr (hC.va.r b)
  have hB := fun x (hx : x ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs) => vbuf hz hr hloc.libs hloc.lobs hx
  -- reads in an array agree with `W`'s
  have hrd : ∀ (u : BitVec 64) (n c : Nat), (u, n) ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs → c + 8 ≤ n →
      (T0 b).mem.read64 (u + BitVec.ofNat 64 c) = (W b).mem.read64 (u + BitVec.ofNat 64 c) := by
    intro u n c hm hc
    have hb := (hB _ hm).1
    simp only at hb
    refine read64_congr (P := fun a => ¬ InRange (vq p) 0x60 a) (fun a ha => by rw [hC.mem b]; exact vMem_off _ (by omega) ha) _
      fun q hq h => ?_
    have hin : InRange u n (u + BitVec.ofNat 64 c + BitVec.ofNat 64 q) := by
      unfold InRange
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    exact ((hB _ hm).2 _ hin).2.1 ((lfv hz).2.1 _ (vq_scr hz (c := 0) (n := 0x60) (by omega) (by simpa using h))).1
  have hmI : (ia, 24 * ios.length) ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs := varr_mem (by simp)
  have hmA : (aa, 16 * ads.length) ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs := varr_mem (by simp)
  refine ⟨fun i h => ?_, fun i h => ?_⟩
  · have hi : i < ios.length := by simp at h; omega
    have hio : (ibs[i]'(by rw [hloc.libs]; exact hi), ios[i]) ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs := by
      unfold vLc
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_iff_getElem.2
        ⟨i, by simp [hloc.libs]; omega, by simp⟩)))
    have hbd := (hB _ hio).1
    simp only at hbd
    obtain ⟨i1, i2, i3⟩ := hloc.iEnt i hi
    simp only [List.getElem_zip]
    refine ⟨?_, ?_, ?_⟩
    · rw [← readLe_read64, hrd ia _ _ hmI (by omega), i1]
    · rw [← readLe_read64, hrd ia _ _ hmI (by omega), i2]
    · rw [← readLe_read64, hrd ia _ _ hmI (by omega), i3, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
  · have hi : i < ads.length := by simp at h; omega
    have had : (abs[i]'(by rw [hloc.labs]; exact hi), ads[i]) ∈ vLc kind vs ads ios ip nb aa ia tb abs ibs obs := by
      unfold vLc
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_iff_getElem.2
        ⟨i, by simp [hloc.labs]; exact hi, by simp⟩))
    have hbd := (hB _ had).1
    simp only at hbd
    obtain ⟨a1, a2⟩ := hloc.aEnt i hi
    simp only [List.getElem_zip]
    refine ⟨?_, ?_⟩
    · rw [← readLe_read64, hrd aa _ _ hmA (by omega), a1]
    · rw [← readLe_read64, hrd aa _ _ hmA (by omega), a2, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA18
/-!
# q850 Task B (vr_aead): `VLoc` and `VAt` across the call, which changes the result cell and (before it) the
stack arguments (`vloc_congr2`, `vat_of2`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vk2_of (hz : VEnv k H E C env p s Y kind vs j) {c : Nat}
    (hc : c < 0xf0 ∨ (0x160 ≤ c ∧ c < 0x168)) (h1 : 0x10 ≤ c) (h2 : c < 0x58 ∨ 0x60 ≤ c) :
    VK2 p (vq p + BitVec.ofNat 64 c) := by
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  simp only [drvStackNeed, mainFrameSize] at hlo h48
  refine ⟨⟨c, hc, rfl⟩, fun h => ?_, fun h => ?_⟩
  · unfold InRange at h; rw [toNat_add_ofNat _ _ (by omega)] at h; omega
  · unfold InRange at h; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega

theorem vk2_add (hz : VEnv k H E C env p s Y kind vs j) {c i : Nat}
    (hc : c + i < 0xf0 ∨ (0x160 ≤ c + i ∧ c + i < 0x168)) (h1 : 0x10 ≤ c + i) (h2 : c + i < 0x58 ∨ 0x60 ≤ c + i) :
    VK2 p (vq p + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact vk2_of hz hc h1 h2

/-- **`VLoc` survives a change that keeps the lists, the body's blocks and the frame but the stack arguments
and the result cell**. -/
theorem vloc_congr2 (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)}
    (hr : LR H E C env p si (s b) (Y b)
      (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++ L2) O' Q' bb nn tt c w)
    {m m' : Memory}
    (hk : ∀ a, (InLive (lsts adl iol ads ios) a ∨ InRange aa (16 * ads.length) a ∨ InRange ia (24 * ios.length) a ∨
      (∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs, InRange (e.1 - 8#64) 8 a) ∨
      VK2 p a) → m'.read8 a = m.read8 a)
    (hL : VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs m) :
    VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs m' := by
  have hr' := hr
  rw [List.append_assoc] at hr'
  have fr : ∀ cc, cc + 8 ≤ 0x58 ∨ (0x60 ≤ cc ∧ cc + 8 ≤ 0xf0) → 0x10 ≤ cc →
      m'.read64 (vq p + BitVec.ofNat 64 cc) = m.read64 (vq p + BitVec.ofNat 64 cc) :=
    fun cc hc h1 => read64_congr (P := VK2 p) (fun a ha => hk a (Or.inr (Or.inr (Or.inr (Or.inr ha))))) _ fun i hi =>
      vk2_add hz (by omega) (by omega) (by omega)
  have hkl : ∀ a, InLive (lsts adl iol ads ios) a → m'.read8 a = m.read8 a := fun a ha =>
    hk a (Or.inl ha)
  have hmA : (aa, 16 * ads.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by simp [uSec]
  have hmI : (ia, 24 * ios.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by simp [uSec]
  obtain ⟨hbA, -, hiA, -⟩ := ur_in2 hz hr hmA
  obtain ⟨hbI, -, hiI, -⟩ := ur_in2 hz hr hmI
  simp only at hbA hbI hiA hiI
  have cA : ∀ q, q + 8 ≤ 16 * ads.length →
      m'.read64 (aa + BitVec.ofNat 64 q) = m.read64 (aa + BitVec.ofNat 64 q) := fun q hq =>
    read64_congr (P := InRange aa (16 * ads.length)) (fun a ha => hk a (Or.inr (Or.inl ha))) _ fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ir_self (by have := Q850.Seal.blk_bnd0 hbA; omega) (by omega)
  have cI : ∀ q, q + 8 ≤ 24 * ios.length →
      m'.read64 (ia + BitVec.ofNat 64 q) = m.read64 (ia + BitVec.ofNat 64 q) := fun q hq =>
    read64_congr (P := InRange ia (24 * ios.length)) (fun a ha => hk a (Or.inr (Or.inr (Or.inl ha)))) _ fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ir_self (by have := Q850.Seal.blk_bnd0 hbI; omega) (by omega)
  refine ⟨hL.labs, hL.libs, hL.lobs, hL.oip, (fr 0x78 (by omega) (by omega)).trans hL.m78,
    (fr 0x70 (by omega) (by omega)).trans hL.m70,
    (fr 0x68 (by omega) (by omega)).trans hL.m68, (fr 0x60 (by omega) (by omega)).trans hL.m60,
    fun i hi => (ah_arr hz hr' hi hkl hL.arrA).1, fun i hi => (ih_arr hz hr' hi hkl hL.arrI).1,
    (fr 0x38 (by omega) (by omega)).trans hL.m38, (fr 0x30 (by omega) (by omega)).trans hL.m30,
    (fr 0x48 (by omega) (by omega)).trans hL.m48,
    (fr 0x20 (by omega) (by omega)).trans hL.m20, (fr 0x28 (by omega) (by omega)).trans hL.m28,
    (fr 0x18 (by omega) (by omega)).trans hL.m18,
    ?_, fun i h => ?_, fun i h => ?_, fun e he => ?_⟩
  · rw [← hL.ipm]
    exact read32_congr (P := VK2 p) (fun a ha => hk a (Or.inr (Or.inr (Or.inr (Or.inr ha))))) _ fun i hi =>
      vk2_add hz (by omega) (by omega) (by omega)
  · obtain ⟨a1, a2⟩ := hL.aEnt i h
    exact ⟨(cA _ (by omega)).trans a1, (cA _ (by omega)).trans a2⟩
  · obtain ⟨a1, a2, a3⟩ := hL.iEnt i h
    exact ⟨(cI _ (by omega)).trans a1, (cI _ (by omega)).trans a2, (cI _ (by omega)).trans a3⟩
  · have hu : e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by
      have hl1 := hL.libs
      have hl2 := hL.lobs
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at he
      rcases he with ((rfl | rfl | he) | rfl | he) | he | he
      · simp [uSec]
      · exact hmA
      · unfold uSec; simp [he]
      · exact hmI
      · simp at he
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        simp only [List.length_zip] at hi
        simp only [List.getElem_zip]
        exact (mem_uSec_in hl1 hl2 (by omega)).1
      · cases ip
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (by simpa using he)
          simp only [List.length_zip] at hi
          simp only [List.getElem_zip]
          exact (mem_uSec_in hl1 hl2 (by omega)).2 rfl
        · simp at he
    rw [← hL.pre e he]
    have hb := (ur_in2 hz hr hu).1
    exact readLe_congr fun q hq => hk _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hu,
      inRange_off _ 8 q hq (by omega)⟩))))

/-- **`VAt` at a later pair** from `VAt` at `U`, the stack arguments and the result cell changed. -/
theorem vat_of2 (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S S' : Secrets} {pc pc' : BitVec 64}
    {Lx Lx' O' O'' : Live}
    {Q' Q'' : List (BitVec 32)} {bb nn tt c bb' nn' tt' c' : Nat} {U V : Bool → State}
    (hU : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c U)
    (hX : XI S' V) (hpc : ∀ b, (V b).pc = pc')
    (hr : ∀ b, VR H E C env p si (s b) (Y b) Lx' O'' Q'' bb' nn' tt' c' (V b))
    (h29 : ∀ b, (V b).regs.read 29#5 = (U b).regs.read 29#5)
    (hfr : ∀ b a, VK2 p a → (V b).mem.read8 a = (U b).mem.read8 a) :
    VAt H E C env p si kind s Y S' pc' Lx' O'' Q'' bb' nn' tt' c' V := by
  have h64 : ∀ b c, (0x90 ≤ c ∧ c + 8 ≤ 0xf0) ∨ (0x160 ≤ c ∧ c + 8 ≤ 0x168) →
      (V b).mem.read64 (vq p + BitVec.ofNat 64 c) = (U b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
    fun b c hc => read64_congr (P := VK2 p) (fun a ha => hfr b a ha) _ (fun i hi =>
      vk2_add hz (by omega) (by omega) (by omega))
  refine ⟨hX, hpc, hr, vsaved_frame hU.sv fun b c h1 h2 => h64 b c (Or.inl ⟨h1, h2⟩), fun b => ?_,
    fun b => ?_, fun b => (h29 b).trans (hU.x29 b)⟩
  · rw [sp70_vq, h64 b 0x160 (Or.inr ⟨by omega, by omega⟩), ← sp70_vq]; exact hU.slotv b
  · rw [← hU.kindm b]
    exact read32_congr (P := VK2 p) (fun a ha => hfr b a ha) _ (fun i hi =>
      vk2_add hz (by omega) (by omega) (by omega))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA19
/-!
# q850 Task B (vr_aead): the bytes `VLoc` reads are off the call's outputs (`vout_off`), off the stores before it
(`vMem_k2`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem pw_mem2 {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → ∀ {x y : α}, x ∈ l → y ∈ l →
    x = y ∨ R x y ∨ R y x
  | [], _, _, _, hx, _ => by simp at hx
  | a :: l, h, x, y, hx, hy => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx'
    · rcases List.mem_cons.1 hy with rfl | hy'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (h.1 y hy'))
    · rcases List.mem_cons.1 hy with rfl | hy'
      · exact Or.inr (Or.inr (h.1 x hx'))
      · exact pw_mem2 h.2 hx' hy'

/-- The call's outputs avoid the bytes `VLoc` reads. -/
theorem vout_off (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) O' Q' bb nn tt c w)
    (hl : ibs.length = ios.length) (hlo : obs.length = ios.length)
    {x : BitVec 64 × Nat} (hx : x ∈ vPre kind vs ads ios ip nb tb abs ibs obs) {a : BitVec 64}
    (ha : InRange x.1 x.2 a) : ¬ VLB kind vs ads ios adl iol ip nb aa ia tb abs ibs obs a := by
  have hxU : x ∈ vU kind vs ads ios ip nb aa ia tb abs ibs obs := (vU_perm hl hlo).mem_iff.2 (vpre_sub hx)
  have hr' := hr
  unfold vLG at hr'
  rw [← List.append_nil (_ ++ _)] at hr'
  have hlive := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  have hpw : (lsts adl iol ads ios ++ oBlks (vU kind vs ads ios ip nb aa ia tb abs ibs obs)).Pairwise
      (fun e f => ∀ a, InRange e.1 e.2 a → InRange f.1 f.2 a → False) := by
    unfold vLG at hlive
    exact (List.pairwise_append.1 hlive).2.1
  obtain ⟨hbx, -, -, -⟩ := ur_in2 hz hr' hxU
  have hxb := (Q850.Seal.blk_parts0 hbx).1 a ha
  have hxm : Q850.Seal.blk x.1 x.2 ∈ oBlks (vU kind vs ads ios ip nb aa ia tb abs ibs obs) := blk_mem_oBlks hxU
  rintro (⟨L0, hL0, haL⟩ | h | h | ⟨e, he, hea⟩)
  · exact (List.pairwise_append.1 hpw).2.2 L0 hL0 _ hxm a haL hxb
  · exact (vpre_pw hz hr hl hlo).2 x hx (aa, 16 * ads.length) (by simp) a ha h
  · exact (vpre_pw hz hr hl hlo).2 x hx (ia, 24 * ios.length) (by simp) a ha h
  · have heU : e ∈ vU kind vs ads ios ip nb aa ia tb abs ibs obs := he
    obtain ⟨hbe, -, -, -⟩ := ur_in2 hz hr' heU
    have hem : Q850.Seal.blk e.1 e.2 ∈ oBlks (vU kind vs ads ios ip nb aa ia tb abs ibs obs) := blk_mem_oBlks heU
    have hea' : InRange (Q850.Seal.blk e.1 e.2).1 (Q850.Seal.blk e.1 e.2).2 a := by
      unfold Q850.Seal.blk InRange at *; simp only at *; omega
    rcases pw_mem2 (List.pairwise_append.1 hpw).2.1 hem hxm with e1 | h | h
    · have e2 : e.1 - 8#64 = x.1 - 8#64 := congrArg Prod.fst e1
      obtain ⟨hx8, -, -⟩ := Q850.Seal.blk_in (n := 0) hbx (Nat.zero_le _)
      rw [e2] at hea
      unfold InRange at hea ha; omega
    · exact h a hea' hxb
    · exact h a hxb hea'

theorem vq_offc {a : BitVec 64} (hq : (vq p).toNat + 0x60 ≤ 2 ^ 64) {c : Nat} (hc : c + 8 ≤ 0x60)
    (ha : ¬ InRange (vq p + BitVec.ofNat 64 c) 8 a) : Off a (vq p + BitVec.ofNat 64 c) 8 := by
  unfold InRange at ha; unfold Off
  have := a.isLt
  rw [toNat_add_ofNat _ _ (by omega)] at ha
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `vMem` keeps every byte off the stack arguments and the cell. -/
theorem vMem_k2 {kind : Nat} {aa : BitVec 64} {nad : Nat} (m : Memory) (hq : (vq p).toNat + 0x60 ≤ 2 ^ 64)
    {a : BitVec 64} (h1 : ¬ InRange (vq p) 0x10 a) (h2 : ¬ InRange (vq p + BitVec.ofNat 64 0x58) 8 a) :
    (vMem p kind aa nad m).read8 a = m.read8 a := by
  unfold vMem
  have h0 : Off a (vq p + BitVec.ofNat 64 0) 8 := vq_offc (a := a) hq (by omega)
    (fun h => h1 (by unfold InRange at h ⊢; rw [toNat_add_ofNat _ _ (by omega)] at h; omega))
  have h8 : Off a (vq p + BitVec.ofNat 64 (0 + 8)) 8 := vq_offc (a := a) hq (by omega)
    (fun h => h1 (by unfold InRange at h ⊢; rw [toNat_add_ofNat _ _ (by omega)] at h; omega))
  have h58 : Off a (vq p + BitVec.ofNat 64 0x58) 8 := vq_offc (a := a) hq (by omega) h2
  split
  · rw [read8_write64_off _ _ _ _ h8, read8_write64_off _ _ _ _ h0, read8_write64_off _ _ _ _ h58]
  · split
    · rw [read8_write64_off _ _ _ _ h58]
    · rw [read8_write64_off _ _ _ _ h0, read8_write64_off _ _ _ _ h58]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA20
/-!
# q850 Task B (vr_aead): the secrets after the call (`v_sub`, `v_xiU`), `LR` across a `pc` change (`lr_pc`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem lr_pc (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {s0 y : State} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si s0 y Lx O' Q' bb nn tt c w) (pc' : BitVec 64) :
    LR H E C env p si s0 y Lx O' Q' bb nn tt c { w with pc := pc' } :=
  ⟨hz.hH.frame env _ _ _ _ _ w _ hr.inv ⟨fun a => ⟨rfl, rfl⟩, fun a _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    hz.hE.frame env _ _ w _ hr.einv ⟨fun a _ => ⟨rfl, rfl, rfl⟩, rfl⟩, hr.lx, hr.mf, hr.pk, hr.ek,
    fun x hx c h => hz.hC.frame env x.q c w _ (hr.ck x hx c h) fun a _ => ⟨rfl, rfl, rfl⟩,
    hr.stdin, hr.entries, hr.fds, hr.fd0, hr.cle, hr.osk⟩

/-- The call's outputs are in the body's user ranges; its cells are scratch. -/
theorem v_outs (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {y : SlotPub}
    (hla : abs.length = ads.length) (hl : ibs.length = ios.length) (hlo : obs.length = ios.length)
    (hip : ip = true → obs = ibs) {x : Buf} :
    (x ∈ (vShape kind (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)).outs →
      x ∈ vPre kind vs ads ios ip nb tb abs ibs obs) ∧
    (x ∈ (vShape kind (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)).cells.map cellBuf →
      x = (vq p + BitVec.ofNat 64 0x58, 8)) := by
  have hk : kind ≤ 2 := hz.hF.kle
  rw [vShape_eq hk hla hl hlo]
  refine ⟨fun hx => vpre_mem hip (Z1 := if kind = 2 then uTag kind vs tb else []) ?_ x
    (List.mem_append_right _ hx), fun hx => ?_⟩
  · rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> simp [uTag]
  · simp only at hx
    split at hx
    · simp at hx
    · simpa [cellBuf] using hx

/-- The secrets after the call are within `secU p vU`. -/
theorem v_sub (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {y : SlotPub} (hyc : y ∈ p.ctxs)
    (hla : abs.length = ads.length) (hl : ibs.length = ios.length) (hlo : obs.length = ios.length)
    (hip : ip = true → obs = ibs) {T0 : State} (hsp : T0.sp = vq p) :
    (apiSecOut (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)
      (vShape kind (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)) (fun _ => False) T0).Sub
      (secU p (vU kind vs ads ios ip nb aa ia tb abs ibs obs)) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun a ha => ?_⟩
  · rcases hi with h | h
    · exact h.1
    · exact ⟨h.1, by simp⟩
  · rcases hi with h | h
    · exact h
    · exact h
  · rcases ha with h | h | h | h | h
    · rcases h.1 with h1 | ⟨e, he, hea⟩
      · exact Or.inl h1
      · refine Or.inr ⟨e, ?_, hea⟩
        unfold vU
        rcases List.mem_append.1 he with h2 | h2
        · exact List.mem_append_left _ h2
        · split at h2
          · exact List.mem_append_right _ h2
          · simp at h2
    · obtain ⟨x, hx, hxa⟩ := h
      exact Or.inr ⟨x, (vU_perm hl hlo).mem_iff.2 (vpre_sub ((v_outs hz (y := y) hla hl hlo hip).1 hx)), hxa⟩
    · rw [hsp] at h
      exact Or.inl (Or.inr (scr_belowV hz h))
    · exact Or.inl (Or.inl ⟨y, hyc, h⟩)
    · exact h.elim

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA21
/-!
# q850 Task B (vr_aead): `VC` at `0x10033f8` after the call (`v_ret`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `VLoc`'s bytes are in the body's blocks. -/
theorem vlb_live (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) O' Q' bb nn tt c w)
    (hl : ibs.length = ios.length) (hlo : obs.length = ios.length) {a : BitVec 64}
    (h : VLB kind vs ads ios adl iol ip nb aa ia tb abs ibs obs a) :
    InLive (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) a := by
  rcases h with h | h | h | ⟨e, he, hea⟩
  · unfold vLG; exact inLive_app_l h
  · have := (vbuf hz hr hl hlo (varr_mem (x := (aa, 16 * ads.length)) (by simp))).2 a h
    obtain ⟨e, he, hea⟩ := this.2.2.2.2.2
    rcases List.mem_append.1 he with h1 | h1
    · exact absurd ⟨e, h1, hea⟩ this.2.2.2.1
    · exact ⟨e, h1, hea⟩
  · have := (vbuf hz hr hl hlo (varr_mem (x := (ia, 24 * ios.length)) (by simp))).2 a h
    obtain ⟨e, he, hea⟩ := this.2.2.2.2.2
    rcases List.mem_append.1 he with h1 | h1
    · exact absurd ⟨e, h1, hea⟩ this.2.2.2.1
    · exact ⟨e, h1, hea⟩
  · have hr' := hr
    unfold vLG at hr'
    rw [← List.append_nil (_ ++ _)] at hr'
    obtain ⟨hb, -, -, hq⟩ := ur_in2 hz hr' he
    have e1 : a = e.1 - 8#64 + BitVec.ofNat 64 (a.toNat - (e.1 - 8#64).toNat) := by
      apply BitVec.eq_of_toNat_eq
      unfold InRange at hea
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    unfold InRange at hea
    rw [e1]; unfold vLG; exact hq _ (by omega)

theorem v_ret (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} {W T0 : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W)
    (hC : VCall H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W T0)
    {y : SlotPub} (hyc : y ∈ p.ctxs) (hq : Q850.Seal.sq p (vs.getD 0 0) = y.q)
    {w : Live × List (BitVec 32)} {U : Bool → State}
    (hlowU : LowEq (apiSecOut (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)
      (vShape kind (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)) (fun _ => False) (T0 false))
      (U false) (U true))
    (hpost : ∀ b, EnvKept (T0 b) (U b) ∧
      ApiPost H E env (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)
        (vShape kind (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)) [] w (T0 b) (U b) ∧
      CtxKept C env (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y) (T0 b) (U b))
    (hctl : kind = 0 → ∀ b, retInt (U b) ≠ 0#32 → readLe (U b).mem (vq p + BitVec.ofNat 64 0x58) 8 ≤ vs.getD 2 0)
    {V : Bool → State} (hV : ∀ b, V b = { U b with pc := 0x10033f8#64 })
    (hXV : XI (secU p (vU kind vs ads ios ip nb aa ia tb abs ibs obs)) V) :
    VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs
      (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb) w.1 w.2 0x10033f8#64 V := by
  have hloc0 := hW.loc false
  have hla := hloc0.labs
  have hl := hloc0.libs
  have hlo := hloc0.lobs
  have hip := hloc0.oip
  obtain ⟨hslo, h48, hqv, -⟩ := vq_facts hz
  simp only [drvStackNeed, mainFrameSize] at hslo h48
  obtain ⟨hLo, hSc, hCx, hOL⟩ := lfv hz
  -- not in the call's footprint
  have hnotFp : ∀ b a, ((env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ (vq p).toNat ≤ a.toNat ∧
      ¬ InRange (vq p + BitVec.ofNat 64 0x58) 8 a) ∨
      (InLive (p.L ++ vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) a ∧ ¬ env.others a ∧
        ¬ InImage a ∧ ¬ InLive p.L a ∧ VLB kind vs ads ios adl iol ip nb aa ia tb abs ibs obs a)) →
      (U b).mem.read8 a = (T0 b).mem.read8 a := fun b a ha => by
    have hap := (hpost b).2.1
    refine (hap.1.2.1 a fun hf => ?_).2.2
    have hsp0 : (T0 b).sp = vq p := (hC.va.r b).sp
    rcases hf with h | h | h | h | h
    · rcases ha with ha | ha
      · exact h.2.1 ha.1
      · exact h.1 ha.1
    · rcases ha with ha | ha
      · exact ha.2.1 (heapStatic_image h)
      · exact ha.2.2.1 (heapStatic_image h)
    · rw [hsp0] at h
      rcases ha with ha | ha
      · unfold stackBelow at h; omega
      · exact ha.2.1 (hSc a (scr_belowV hz h)).1
    · rcases ha with ha | ha
      · exact ha.2.1 (errno_image h)
      · exact ha.2.2.1 (errno_image h)
    · rcases h with h | h | h | ⟨x, hx, hxa⟩
      · rcases ha with ha | ha
        · exact ha.2.1 (errStatic_image h)
        · exact ha.2.2.1 (errStatic_image h)
      · rcases ha with ha | ha
        · exact ha.2.2.1 (hOL a h)
        · exact ha.2.2.2.1 (hOL a h)
      · rcases ha with ha | ha
        · exact ha.2.2.1 (hCx y hyc a h)
        · exact ha.2.2.2.1 (hCx y hyc a h)
      · rcases List.mem_append.1 hx with h1 | h1
        · have hxP := (v_outs hz (y := y) hla hl hlo hip).1 h1
          rcases ha with ha | ha
          · exact ((vbuf hz (lr_of_vr (hC.va.r b)) hl hlo (vpre_sub hxP)).2 a hxa).2.1 ha.1
          · exact vout_off hz (lr_of_vr (hC.va.r b)) hl hlo hxP hxa ha.2.2.2.2
        · have e := (v_outs hz (y := y) hla hl hlo hip).2 h1
          subst e
          rcases ha with ha | ha
          · exact ha.2.2.2.2 hxa
          · exact ha.2.1 (hSc a (vq_scr hz (c := 0x58) (n := 8) (by omega) hxa)).1
  have hVLB : ∀ b a, VLB kind vs ads ios adl iol ip nb aa ia tb abs ibs obs a →
      InLive (p.L ++ vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) a ∧ ¬ env.others a ∧
        ¬ InImage a ∧ ¬ InLive p.L a ∧ ¬ InRange (vq p) 0x60 a := fun b a h => by
    obtain ⟨e, he, hea⟩ := vlb_live hz (lr_of_vr (hC.va.r b)) hl hlo h
    have h1 := (hC.va.r b).lx e he a hea
    refine ⟨⟨e, List.mem_append_right _ he, hea⟩, h1.2.1, h1.2.2, h1.1, fun hv => h1.2.1 ?_⟩
    exact (hSc a (vq_scr hz (c := 0) (n := 0x60) (by omega) (by simpa using hv))).1
  -- LR after the call
  have hrU : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b)
      (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs ++ w.1) (p.O ++ w.1) w.2
      (p.b - Q850.Seal.costP (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) - firstOf w.1 * errFirstPhys)
      (p.n - Q850.Seal.costC (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) - firstOf w.1 * errFirstCount)
      (p.t - Q850.Seal.costB (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) - firstOf w.1 * errFirstBytes)
      (vcG kind vs ads ios) (U b) := fun b => by
    have hap := (hpost b).2.1
    have hr0 := lr_of_vr (hC.va.r b)
    have hsp0 : (T0 b).sp = vq p := (hC.va.r b).sp
    have hi := hap.2.2.2.1
    have e1 : (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y).L ++ w.1 ++ [] =
        p.L ++ (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs ++ w.1) := by simp [vPP]
    have e2 : ∀ (x c : Nat), x - (apiNFirst w.1 * c + (([] : Live).map fun e => mallocPhysCost e.2).sum) =
        x - firstOf w.1 * c := fun x c => by simp [apiNFirst, firstOf]
    have e3 : ∀ (x c : Nat), x - (apiNFirst w.1 * c + (([] : Live).map fun e => mapCountCost e.2).sum) =
        x - firstOf w.1 * c := fun x c => by simp [apiNFirst, firstOf]
    have e4 : ∀ (x c : Nat), x - (apiNFirst w.1 * c + (([] : Live).map fun e => mapByteCost e.2).sum) =
        x - firstOf w.1 * c := fun x c => by simp [apiNFirst, firstOf]
    simp only [apiKeptPhys, apiKeptCount, apiKeptBytes] at hi
    rw [e1, e2, e3, e4] at hi
    refine lr_api hz hr0 (fun a h => scr_belowV hz (by rw [← hsp0]; exact h)) (fun a h => ?_) hap.1 hi
      hap.2.2.2.2 (fun e he a hea => ?_) (hpost b).1 (fun c h => ?_)
    · rcases h with h | h | h | ⟨x, hx, hxa⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [hq]; exact h))))
      · rcases List.mem_append.1 hx with h1 | h1
        · have hxP := (v_outs hz (y := y) hla hl hlo hip).1 h1
          have := (vbuf hz hr0 hl hlo (vpre_sub hxP)).2 a hxa
          obtain ⟨e, he, hea⟩ := this.2.2.2.2.2
          rcases List.mem_append.1 he with h2 | h2
          · exact absurd ⟨e, h2, hea⟩ this.2.2.2.1
          · exact Or.inl ⟨e, h2, hea⟩
        · have e := (v_outs hz (y := y) hla hl hlo hip).2 h1
          subst e
          exact Or.inr (Or.inl (vq_scr hz (c := 0x58) (n := 8) (by omega) hxa))
    · rcases List.mem_append.1 he with h1 | h1
      · exact hr0.lx e h1 a hea
      · have hf := (hap.2.2.1 e (List.mem_append_left _ h1)).2.2.2.2 a hea
        exact ⟨fun h => hf.2.1 (inLive_app_l h), hf.2.2.1, hf.2.2.2⟩
    · rw [hq] at h ⊢; exact (hpost b).2.2 c h
  have hVR : ∀ b, VR H E C env p (vs.getD 0 0) (s b) (Y b)
      (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs ++ w.1) (p.O ++ w.1) w.2
      (p.b - Q850.Seal.costP (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) - firstOf w.1 * errFirstPhys)
      (p.n - Q850.Seal.costC (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) - firstOf w.1 * errFirstCount)
      (p.t - Q850.Seal.costB (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) - firstOf w.1 * errFirstBytes)
      (vcG kind vs ads ios) (V b) := fun b => by
    rw [hV b]
    exact vr_of_lr (lr_pc hz (hrU b) _) (((hpost b).2.1.1.1.2.2.1).trans (hC.va.r b).sp)
  have hregs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (T0 b).regs.read i :=
    fun b i h1 h2 => by rw [hV b]; exact (hpost b).2.1.1.1.2.2.2.1 i h1 h2
  -- the bytes `VLoc` reads at `T0`, at `V`
  have hkT : ∀ b a, VLB kind vs ads ios adl iol ip nb aa ia tb abs ibs obs a ∨ VK2 p a →
      (T0 b).mem.read8 a = (W b).mem.read8 a := fun b a h => by
    rw [hC.mem b]
    rcases h with h | h
    · have := (hVLB b a h).2.2.2.2
      exact vMem_k2 _ (by omega) (fun h' => this (by unfold InRange at h' ⊢; omega))
        (fun h' => this (by unfold InRange at h' ⊢; rw [toNat_add_ofNat _ _ (by omega)] at h'; omega))
    · exact vMem_k2 _ (by omega) h.2.1 h.2.2
  have hkV : ∀ b a, VLB kind vs ads ios adl iol ip nb aa ia tb abs ibs obs a ∨ VK2 p a →
      (V b).mem.read8 a = (T0 b).mem.read8 a := fun b a h => by
    rw [hV b]
    refine hnotFp b a ?_
    rcases h with h | h
    · have := hVLB b a h
      exact Or.inr ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, h⟩
    · have := vfr_facts hz h.1
      exact Or.inl ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, h.2.2⟩
  have hsub : ∀ a, (InLive (lsts adl iol ads ios) a ∨ InRange aa (16 * ads.length) a ∨
      InRange ia (24 * ios.length) a ∨
      (∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs, InRange (e.1 - 8#64) 8 a) ∨ VK2 p a) →
      VLB kind vs ads ios adl iol ip nb aa ia tb abs ibs obs a ∨ VK2 p a := fun a h => by
    rcases h with h | h | h | ⟨e, he, hea⟩ | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨e, List.mem_append_left _ he, hea⟩)))
    · exact Or.inr h
  have hrX : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b)
      (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
        oBlks (uTag kind vs tb)) p.O p.Q
      (p.b - Q850.Seal.costP (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs))
      (p.n - Q850.Seal.costC (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs))
      (p.t - Q850.Seal.costB (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs)) (vcG kind vs ads ios)
      (T0 b) := fun b => by
    have key : ∀ {bb nn tt : Nat}, LR H E C env p (vs.getD 0 0) (s b) (Y b)
        (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) p.O p.Q bb nn tt (vcG kind vs ads ios) (T0 b) →
        LR H E C env p (vs.getD 0 0) (s b) (Y b)
        (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          oBlks (uTag kind vs tb)) p.O p.Q bb nn tt (vcG kind vs ads ios) (T0 b) := fun h => by
      unfold vLG vU at h
      rwa [oBlks_app, ← List.append_assoc] at h
    exact key (lr_of_vr (hC.va.r b))
  have hlocV : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (V b).mem := fun b =>
    vloc_congr2 hz (hrX b) (fun a h => hkV b a (hsub a h))
      (vloc_congr2 hz (hrX b) (fun a h => hkT b a (hsub a h)) (hW.loc b))
  refine ⟨rfl, vat_of2 hz hC.va hXV (fun b => by rw [hV b]) hVR
      (fun b => hregs b 29#5 (by decide) (by decide)) fun b a h => hkV b a (Or.inr h),
    (hpost false).2.1.2.1, hlocV, fun b => ?_, fun b => ?_, fun b => ?_, fun h1 b => ?_, hW.t0, fun _ b => ?_,
    fun _ h0 b h => ?_, fun e he => ((hpost false).2.1.2.2.1 e (List.mem_append_left _ he)).2.1⟩
  · rw [hregs b 25#5 (by decide) (by decide)]; exact hC.x25 b
  · rw [hregs b 20#5 (by decide) (by decide), hC.cs b 20#5 (by decide) (by decide) (by decide)]; exact hW.x20 b
  · rw [hregs b 23#5 (by decide) (by decide), hC.cs b 23#5 (by decide) (by decide) (by decide)]; exact hW.x23 b
  · rw [← hW.kt h1 b]
    have hte : (tb, vs.getD 2 0) ∈ vU kind vs ads ios ip nb aa ia tb abs ibs obs := by
      unfold vU uTag; rw [if_neg h1]; simp
    have hr' := lr_of_vr (hC.va.r b)
    unfold vLG at hr'
    rw [← List.append_nil (_ ++ _)] at hr'
    have hb := (ur_in2 hz hr' hte).1
    refine readLe_congr fun q hq => ?_
    have hpre : VLB kind vs ads ios adl iol ip nb aa ia tb abs ibs obs (tb - 8#64 + BitVec.ofNat 64 q) :=
      Or.inr (Or.inr (Or.inr ⟨_, hte, inRange_off _ 8 q hq (by omega)⟩))
    exact (hkV b _ (Or.inl hpre)).trans (hkT b _ (Or.inl hpre))
  · cases b
    · rfl
    · refine read64_congr (P := InRange (vq p + BitVec.ofNat 64 0x58) 8) (fun a ha => ?_) _
        fun i hi => inRange_off _ 8 i hi (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      rw [hV true, hV false]
      refine (hlowU.2.2.2.2.2.2.1 a fun hs => ?_).symm
      have hsc := vq_scr hz (c := 0x58) (n := 8) (by omega) ha
      have hge : (vq p).toNat + 0x58 ≤ a.toNat := by
        unfold InRange at ha; rw [toNat_add_ofNat _ _ (by omega)] at ha; omega
      rcases hs with h | h | h | h | h
      · exact h.2.2.1 ha
      · obtain ⟨x, hx, hxa⟩ := h
        have hxP := (v_outs hz (y := y) hla hl hlo hip).1 hx
        exact ((vbuf hz (lr_of_vr (hC.va.r false)) hl hlo (vpre_sub hxP)).2 a hxa).2.1 (hSc a hsc).1
      · rw [(hC.va.r false).sp] at h; unfold stackBelow at h; omega
      · exact (hLo a (hCx y hyc a h)).1 (hSc a hsc).1
      · exact h
  · rw [hV b] at h ⊢
    exact hctl h0 b h

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA22
/-!
# q850 Task B: the AEAD call phase `vr_aead` (`vr_aead_pf`)

`va_k0`/`va_k12` to the callee's entry `T0`, `xcallOut` on `CtxOk.sealv`/`openv`/`openvDetached`
(precondition `v_api` + `v_vecs` + `v_ctx`, low inputs `v_low`), the return (`v_ret`), and for `sealv`/`openv`
the `b` to `0x10033f8` (at `0x1003390`/`0x10033d4`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vsg_subU {ads ios : List Nat} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)} :
    (vSG p kind vs ads ios ip nb aa ia tb abs ibs obs).Sub (secU p (vU kind vs ads ios ip nb aa ia tb abs ibs obs)) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ha.elim Or.inl fun ⟨e, he, hea⟩ =>
    Or.inr ⟨e, by
      unfold vU
      rcases List.mem_append.1 he with h1 | h1
      · exact List.mem_append_left _ h1
      · split at h1
        · exact List.mem_append_right _ h1
        · simp at h1, hea⟩⟩

theorem vr_aead_pf (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {W : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (h : ∀ N Q2 (r : BitVec 64) V, VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs
      (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb) N Q2 0x10033f8#64 V →
      (∀ b, (V b).regs.read 0#5 = r) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hk : kind ≤ 2 := hz.hF.kle
  obtain ⟨y, hy, hyc, hq, hzy, -⟩ := vsq2 hz
  have hal16 := vq_al16 hz
  have hloc0 := hW.loc false
  -- after the call, from any kind
  have fin : ∀ T0, VCall H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W T0 →
      ∀ (w : Live × List (BitVec 32)) (U : Bool → State), (∀ b, ImageLoaded (U b)) →
      LowEq (apiSecOut (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)
        (vShape kind (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)) (fun _ => False) (T0 false))
        (U false) (U true) →
      (∀ b, EnvKept (T0 b) (U b) ∧ (U b).dit = (T0 b).dit) →
      (∀ b, ApiPost H E env (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)
        (vShape kind (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y)) [] w (T0 b) (U b) ∧
        CtxKept C env (vPP p kind vs ads ios adl iol ip nb aa ia tb abs ibs obs y) (T0 b) (U b)) →
      (kind = 0 → ∀ b, retInt (U b) ≠ 0#32 → readLe (U b).mem (vq p + BitVec.ofNat 64 0x58) 8 ≤ vs.getD 2 0) →
      ∀ V : Bool → State, (∀ b, V b = { U b with pc := 0x10033f8#64 }) →
      (XI (secU p (vU kind vs ads ios ip nb aa ia tb abs ibs obs)) U →
        XI (secU p (vU kind vs ads ios ip nb aa ia tb abs ibs obs)) V) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
    intro T0 hC w U hil hlowU hek hpost hctl V hV hXV
    have hXU : XI (secU p (vU kind vs ads ios ip nb aa ia tb abs ibs obs)) U :=
      xi_after (xi_mono hC.va.xi vsg_subU) hil hlowU
        (v_sub hz hyc hloc0.labs hloc0.libs hloc0.lobs hloc0.oip (hC.va.r false).sp) hek
        (fun b => (hpost b).1.1.1.1)
    refine h w.1 w.2 ((V false).regs.read 0#5) V
      (v_ret hz hW hC hyc hq hlowU (fun b => ⟨(hek b).1, (hpost b).1, (hpost b).2⟩) hctl hV (hXV hXU))
      fun b => ?_
    cases b
    · rfl
    · rw [hV true, hV false]
      exact (hlowU.1 0#5 (by simp [apiSecOut, Secrets.afterCall, vPP, vSecC])).symm
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · -- sealv
    refine va_k0 hz hW rfl fun T0 hC => ?_
    have hal : ∀ b, (T0 b).sp.toNat % 16 = 0 := fun b => by rw [(hC.va.r b).sp]; exact hal16
    refine xcallOut (hz.hC.sealv env) (vPP p 0 vs ads ios adl iol ip nb aa ia tb abs ibs obs y) htl hC.va.xi
      (fun b => (hC.va.pc b).trans rfl) hal (vRet 0) hC.r30 (by decide) (by decide)
      (fun b => ?_) (v_low hz hW hC y) ?_
    · obtain ⟨c, hc, -, -⟩ := v_ctx hz hW hC hp hy hyc hzy b
      have ha := v_api hz hW hC hyc hq b
      exact ⟨ha.1, ha.2, hzy, (v_vecs hz hW hC b).1, (v_vecs hz hW hC b).2, c, hc⟩
    intro w U _ hil hlowU hpost
    have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x2390) := fun b => by
      rw [(hpost b).2.2.1.1.1.2.1]; exact (hC.r30 b).trans (by decide)
    have hXa : XI (secU p (vU 0 vs ads ios ip nb aa ia tb abs ibs obs)) U :=
      xi_after (xi_mono hC.va.xi vsg_subU) hil hlowU
        (v_sub hz hyc hloc0.labs hloc0.libs hloc0.lobs hloc0.oip (hC.va.r false).sp)
        (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hpost b).2.2.1.1.1.1)
    refine xstepR' htl 0x2390 (.b 0x68#64) (fun b => (U b).regs) 0x10033f8#64 rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hXa hpcU
      (fun b => by
        rw [Q786.exec_b, hpcU b, show BitVec.ofNat 64 (0x1001000 + 0x2390) + 0x68#64 = 0x10033f8#64 by decide])
      (fun i hi => hXa.low.1 i hi) ?_
    intro hXV
    exact fin T0 hC w U hil hlowU (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)
      (fun b => ⟨(hpost b).2.2.1, (hpost b).2.2.2.1⟩) (fun _ b => (hpost b).2.2.2.2.2) _ (fun b => rfl)
      (fun _ => hXV)
  · -- openv
    refine va_k12 hz hW (by decide) fun T0 hC => ?_
    have hal : ∀ b, (T0 b).sp.toNat % 16 = 0 := fun b => by rw [(hC.va.r b).sp]; exact hal16
    refine xcallOut (hz.hC.openv env) (vPP p 1 vs ads ios adl iol ip nb aa ia tb abs ibs obs y) htl hC.va.xi
      (fun b => (hC.va.pc b).trans rfl) hal (vRet 1) hC.r30 (by decide) (by decide)
      (fun b => ?_) (v_low hz hW hC y) ?_
    · obtain ⟨c, hc, hv, -⟩ := v_ctx hz hW hC hp hy hyc hzy b
      have ha := v_api hz hW hC hyc hq b
      exact ⟨ha.1, ha.2, hzy, (v_vecs hz hW hC b).1, (v_vecs hz hW hC b).2, c, hc, hv rfl⟩
    intro w U _ hil hlowU hpost
    have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x23d4) := fun b => by
      rw [(hpost b).2.2.1.1.1.2.1]; exact (hC.r30 b).trans (by decide)
    have hXa : XI (secU p (vU 1 vs ads ios ip nb aa ia tb abs ibs obs)) U :=
      xi_after (xi_mono hC.va.xi vsg_subU) hil hlowU
        (v_sub hz hyc hloc0.labs hloc0.libs hloc0.lobs hloc0.oip (hC.va.r false).sp)
        (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hpost b).2.2.1.1.1.1)
    refine xstepR' htl 0x23d4 (.b 0x24#64) (fun b => (U b).regs) 0x10033f8#64 rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hXa hpcU
      (fun b => by
        rw [Q786.exec_b, hpcU b, show BitVec.ofNat 64 (0x1001000 + 0x23d4) + 0x24#64 = 0x10033f8#64 by decide])
      (fun i hi => hXa.low.1 i hi) ?_
    intro hXV
    exact fin T0 hC w U hil hlowU (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)
      (fun b => ⟨(hpost b).2.2.1, (hpost b).2.2.2.1⟩) (fun h0 => absurd h0 (by decide)) _ (fun b => rfl)
      (fun _ => hXV)
  · -- openv_detached
    refine va_k12 hz hW (by decide) fun T0 hC => ?_
    have hal : ∀ b, (T0 b).sp.toNat % 16 = 0 := fun b => by rw [(hC.va.r b).sp]; exact hal16
    refine xcallOut (hz.hC.openvDetached env) (vPP p 2 vs ads ios adl iol ip nb aa ia tb abs ibs obs y) htl
      hC.va.xi (fun b => (hC.va.pc b).trans rfl) hal (vRet 2) hC.r30 (by decide) (by decide)
      (fun b => ?_) (v_low hz hW hC y) ?_
    · obtain ⟨c, hc, -, hv⟩ := v_ctx hz hW hC hp hy hyc hzy b
      have ha := v_api hz hW hC hyc hq b
      exact ⟨ha.1, ha.2, hzy, (v_vecs hz hW hC b).1, (v_vecs hz hW hC b).2, c, hc, hv rfl⟩
    intro w U _ hil hlowU hpost
    have hpcU : ∀ b, (U b).pc = 0x10033f8#64 := fun b => by
      rw [(hpost b).2.2.1.1.1.2.1]; exact (hC.r30 b).trans (by decide)
    have eU : ∀ b, U b = { U b with pc := 0x10033f8#64 } := fun b => by rw [← hpcU b]
    exact treach_congr eU (fin T0 hC w U hil hlowU (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)
      (fun b => ⟨(hpost b).2.2.1, (hpost b).2.2.2.1⟩) (fun h0 => absurd h0 (by decide)) _ (fun b => rfl)
      (fun hX => xi_congr eU hX))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecZ1
/-!
# q850 Task B (VecZ1): the tail `vr_fin` (`0x10035a0`: `mov w0, #1`, `b` to the epilogue, `VRet`) (`vrep`, `vcrd`, `vr_fin_pf`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The interpreter's step on the vectored token. -/
theorem vstep {sd : Bytes} {st : St} {ads ios : List Nat} {ip : Bool} (hk : kind ≤ 2)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) {c : Ctx}
    (hc : st.slots[vs.getD 0 0]? = some (some c)) (hz : c.zeroed = false)
    (hle : st.pos + vcG kind vs ads ios ≤ sd.length) :
    ∃ v, tokStep sd st p.tok = some ({ st with pos := st.pos + vcG kind vs ads ios }, v) := by
  unfold tokStep
  rw [hp]
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · have hs : ([vs.getD 1 0] ++ ads ++ ios).sum = vcG 0 vs ads ios := by simp [vcG]; omega
    simp only [vtok, Option.bind, stepTok, slot?, hc, hz, Bool.not_false, Bool.true_or, if_true]
    rw [takeAll_segs _ _ _ (by rw [hs]; exact hle), hs]
    exact ⟨_, rfl⟩
  · have hs : ([vs.getD 1 0] ++ ads ++ ios).sum = vcG 1 vs ads ios := by simp [vcG]; omega
    simp only [vtok, Option.bind, stepTok, slot?, hc, hz, Bool.not_false, Bool.true_or, if_true]
    rw [takeAll_segs _ _ _ (by rw [hs]; exact hle), hs]
    exact ⟨_, rfl⟩
  · have hs : ([vs.getD 1 0] ++ ads ++ ios ++ [vs.getD 2 0]).sum = vcG 2 vs ads ios := by simp [vcG]; omega
    simp only [vtok, Option.bind, stepTok, slot?, hc, hz, Bool.not_false, Bool.true_or, if_true]
    rw [takeAll_segs _ _ _ (by rw [hs]; exact hle), hs]
    exact ⟨_, rfl⟩

/-- **The interpreter's step**: every state the entry represents steps on the token to one the body state `w`
represents at `vnext`. -/
theorem vrep (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {ads ios : List Nat} {ip : Bool}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt : Nat} {w : State}
    (hr : LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx O' Q' bb nn tt (vcG kind vs ads ios) w)
    (N : Live) (Q2 : List (BitVec 32)) (bb' nn' tt' i' : Nat) :
    ∀ st, DrvRep C env p (s b) st → ∃ st' v, tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧
      DrvRep C env (vnext p N Q2 bb' nn' tt' (vcG kind vs ads ios) i') w st' := by
  intro st hst
  obtain ⟨y, hy, -, -, hyz, -⟩ := vsq2 hz
  obtain ⟨c, hc, -, -, -, hcz⟩ := Q804.Slotop.drvRep_slot' hst hy
  have hle : st.pos + vcG kind vs ads ios ≤ (s b).os.fs.stdin.length := by
    have := hr.cle
    rw [hz.hF.w.os b] at this
    rw [hst.1]; exact this
  obtain ⟨v, hv⟩ := vstep hz.hF.kle hp hc (hcz.trans hyz) hle
  refine ⟨_, v, hv, by show st.pos + vcG kind vs ads ios = p.pos + vcG kind vs ads ios; rw [hst.1], hst.2.1,
    fun x hx => ?_⟩
  have hr0 := hst.2.2 x hx
  obtain ⟨x1, x2⟩ := x
  cases x1 with
  | none => cases x2 <;> simpa [SlotRep] using hr0
  | some y' =>
    cases x2 with
    | none => simp [SlotRep] at hr0
    | some c' =>
      obtain ⟨h1, r2, r3, r4⟩ := hr0
      have hy' : y' ∈ p.ctxs := Q788.mem_ctxs (List.of_mem_zip hx).1
      exact ⟨hr.ck y' hy' c' (vc_at hz b hy' h1), r2, r3, r4⟩

theorem vcrd (hz : VEnv k H E C env p s Y kind vs j) {N : Live} {Q2 : List (BitVec 32)} {c i' : Nat}
    (hN : p.O ≠ [] → N = []) :
    p.b + drvUsedPhys p ≤ (p.b - firstOf N * errFirstPhys) +
        drvUsedPhys (vnext p N Q2 (p.b - firstOf N * errFirstPhys) (p.n - firstOf N * errFirstCount)
          (p.t - firstOf N * errFirstBytes) c i') ∧
      p.n + drvUsedCount p ≤ (p.n - firstOf N * errFirstCount) +
        drvUsedCount (vnext p N Q2 (p.b - firstOf N * errFirstPhys) (p.n - firstOf N * errFirstCount)
          (p.t - firstOf N * errFirstBytes) c i') ∧
      p.t + drvUsedBytes p ≤ (p.t - firstOf N * errFirstBytes) +
        drvUsedBytes (vnext p N Q2 (p.b - firstOf N * errFirstPhys) (p.n - firstOf N * errFirstCount)
          (p.t - firstOf N * errFirstBytes) c i') := by
  have hpr := hz.he.2.2.2.2.1 false
  have hcr : drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t :=
    ⟨hpr.2.1, hpr.2.2.1, hpr.2.2.2.1⟩
  by_cases hN0 : N = []
  · subst hN0
    simp [vnext, firstOf, drvUsedPhys, drvUsedCount, drvUsedBytes, DrvArgs.tableBlock, DrvArgs.ctxs]
  · have hO : p.O = [] := Classical.byContradiction fun h => hN0 (hN h)
    have hcr' := hcr
    simp only [drvNeedPhys, drvNeedCount, drvNeedBytes, errIfFirst, hO, if_true] at hcr'
    simp only [vnext, firstOf, hN0, if_false, drvUsedPhys, drvUsedCount, drvUsedBytes, hO,
      List.nil_append, if_true, DrvArgs.tableBlock, DrvArgs.ctxs]
    omega

theorem vr_fin_pf (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {ip : Bool}
    {N : Live} {Q2 : List (BitVec 32)} {W : Bool → State}
    (hW : VE H E C env p s Y kind vs ads ios N Q2 W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hV := hW.va
  -- mov w0, #1
  refine xstepR' htl 0x25a0 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun b => (W b).regs.write 0#5 1#64) (BitVec.ofNat 64 (0x1001000 + 0x25a4)) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x25a0 (by decide) (by decide)) hV.xi
    (fun b => (hV.pc b).trans rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl, hV.pc b]; rfl)
    (pubw (R := fun b => (W b).regs) (fun i hi => hV.xi.low.1 i hi) 0#5 (fun _ => 1#64) (fun _ => rfl)) ?_
  intro hX1
  -- b 0x1002e7c
  refine xstepR' htl 0x25a4 (.b 0xfffffffffffff8d8#64) (fun b => (W b).regs.write 0#5 1#64)
    0x1002e7c#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x25a4 (by decide) (by decide)) hX1 (fun _ => rfl)
    (fun b => by
      rw [Q786.exec_b]
      dsimp only
      rw [show BitVec.ofNat 64 (0x1001000 + 0x25a4) + 0xfffffffffffff8d8#64 = 0x1002e7c#64 by decide])
    (fun i hi => hX1.low.1 i hi) ?_
  intro hX2
  have hV2 := vat_regs hz hV (fun b => (W b).regs.write 0#5 1#64) 0x1002e7c#64 (fun b => (W b).pstate)
    (xi_congr (fun _ => rfl) hX2) (fun b => by simp [Q850.Seal.rd_w])
  refine treach_congr (fun _ => rfl) (vepi hz hV2 fun hX => hz.hret _
    (vnext p N Q2 (p.b - firstOf N * errFirstPhys) (p.n - firstOf N * errFirstCount)
      (p.t - firstOf N * errFirstBytes) (vcG kind vs ads ios) (p.i + 1)) ?_)
  refine vret_of hz hX (fun b => lr_of_vr (hV2.r b)) hV2.slotv hW.nne (vcrd hz hW.nO)
    (Or.inr ⟨fun b => ?_, rfl, fun b st hst => ?_⟩)
  · show (epiRegs (s b) (tokAddr p) ((W b).regs.write 0#5 1#64)).read 0#5 = 1#64
    rw [epiRegs_lo _ _ _ _ (by decide)]; simp [Q850.Seal.rd_w]
  · obtain ⟨st', v, h1, h2⟩ := vrep hz hp (lr_of_vr (hV2.r b)) N Q2 _ _ _ (p.i + 1) st hst
    refine ⟨st', v, h1, drvRep_mem hz.hC ?_ h2⟩
    rfl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX1
/-!
# q850 Task B (VecX1): `LR` lemmas with a general queue `O'` (the queue's first-use blocks `N` live in `Lx`)

* `lr_call'`: `lr_call` with the queue's blocks only required off the call's footprint.
* `lr_step'`: `LR` across a step changing memory only in the scratch stack or in body blocks off `O'`,
  the OS state changed only in its trace (a `write`).
* `vnfp`: what `OPENSSL_free` of a middle block `f` of `A ++ [f] ++ B` leaves alone (from `sp = vq`).
* `lr_free`: `LR` across `OPENSSL_free` of `f`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {si : Nat} {s0 y : State} {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat}

/-- GENERIC: `LR` across a step changing memory only in `F` (scratch, or body blocks off `O'`), the OS state
changed only in its trace. -/
theorem lr_step' (hz : VEnv k H E C env p s Y kind vs j) {w w' : State}
    (hr : LR H E C env p si s0 y Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    {F : BitVec 64 → Prop} (hF : ∀ a, F a → DrvScratch p a ∨ (InLive Lx a ∧ ¬ InLive O' a))
    (hmf : MemFrame F w w')
    (hpv : ∀ a, w'.mem.perm a = w.mem.perm a ∧ w'.mem.vmMeta a = w.mem.vmMeta a)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hos : ∃ t, w'.os = { w.os with trace := t }) :
    LR H E C env p si s0 y Lx O' Q' bb nn tt c w' := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  obtain ⟨t, hos⟩ := hos
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hLo' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a := fun a ⟨e, he, ha⟩ =>
    ((hl.2 e he).2 a ha).2.1
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hFo : ∀ a, F a → ¬ InImage a := fun a ha => by
    rcases hF a ha with h | h
    · exact (hSc a h).2
    · exact (hLx a h.1).2.1
  have hkeep : ∀ a, ¬ F a → w'.mem.read8 a = w.mem.read8 a := fun a ha => (hmf a ha).2.2
  refine ⟨?_, ?_, hr.lx, ?_, fun a ha => ⟨(hpv a).1.trans (hr.pk a ha).1,
    (hpv a).2.trans (hr.pk a ha).2⟩, ⟨htp.trans hr.ek.1, fun a ha => ⟨(hpv a).1.trans (hr.ek.2.1 a ha).1,
    (hpv a).2.trans (hr.ek.2.1 a ha).2⟩, fun a ha => (hkeep a (fun hf => hFo a hf (frozen_image ha))).trans
    (hr.ek.2.2 a ha)⟩, fun x hx c h => ?_, by rw [hos]; exact hr.stdin, by rw [hos]; exact hr.entries,
    fun fd h => by rw [hos]; exact hr.fds fd h, by rw [hos]; exact hr.fd0, hr.cle, by rw [hos]; exact hr.osk⟩
  · refine hz.hH.frame env _ _ _ _ _ w w' hr.inv ⟨hpv, fun a hL ho _ => hkeep a (fun ha => ?_),
      by rw [hos], by rw [hos], by show w'.os.physMemAvail = w.os.physMemAvail; rw [hos], htp⟩
    rcases hF a ha with h | h
    · exact ho (hSc a h).1
    · exact hL (Q850.Seal.inLive_r h.1)
  · refine hz.hE.frame env O' Q' w w' hr.einv ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hkeep a (fun hf => ?_)⟩, htp⟩
    rcases ha with ha | ha
    · exact hFo a hf (errStatic_image ha)
    · rcases hF a hf with h | h
      · exact hLo' a (hO' a ha) (hSc a h).1
      · exact h.2 ha
  · refine memFrame_mono (memFrame_trans hr.mf hmf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hF a h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨(hLx a h.1).2.2, (hLx a h.1).1, (hLx a h.1).2.1⟩
  · refine hz.hC.frame env x.q c w w' (hr.ck x hx c h) fun a ha => ⟨(hpv a).1, (hpv a).2,
      hkeep a fun hf => ?_⟩
    rcases hF a hf with h | h
    · exact (hLo a (hCx x hx a ha)).1 (hSc a h).1
    · exact (hLx a h.1).2.2 (hCx x hx a ha)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX6
/-!
# q850 Task B (VecX6): steps for the frees and the writes

* `fsub1`, `exec_subs1`, `fsub1_z`: `subs xd, xd, #1`.
* `exec_ldrPost`, **`vLp`**: `ldr xd, [xn], #off` under `VAt` (any secrets/queue), common address and value.
* `vfs_mem`: `VFS` at a new pc from `VAt` with memory unchanged.
* `vfs_fr64`, `vfs_u64`: reads of the frame and of a block left agree with `W0`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem awc1 (x : BitVec 64) : AddWithCarry64 x (~~~1#64) true = (x - 1#64, fsub1 x) := by
  refine Prod.ext ?_ rfl
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem eas1 (x : BitVec 64) : evalAddSub .W64 .SUBS x 1#64 = (x - 1#64, some (fsub1 x)) := by
  show (match AddWithCarry64 x (~~~1#64) true with | (r, ps) => (r, some ps)) = _
  rw [awc1]

theorem exec_subs1 (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr d) 1#12 false) s
      = { s with regs := s.regs.write d (s.regs.read d - 1#64), pstate := fsub1 (s.regs.read d), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC, CpuState.setPState, hd, eas1]

theorem fsub1_z (x : BitVec 64) : (fsub1 x).z = decide (x - 1#64 = 0#64) := by
  have h := congrArg (fun q => q.1) (awc1 x)
  simp only at h
  unfold fsub1 AddWithCarry64 at *
  rw [← h]
  rfl
theorem exec_ldrPost (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 8 = true) :
    execInstPure (.ldr .W64 .X64 false (.gpr d) (.PostIndex (.gpr n) off)) s
      = { s with regs := (s.regs.write n (s.regs.read n + off)).write d (s.mem.read64 (s.regs.read n)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn]

/-- `ldr xd, [xn], #off` under `VAt`: common address `a` and value `v`. -/
theorem vLp (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (htl : TokLike St) (o : Nat) (d n : BitVec 5) (off a v : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) (.PostIndex (.gpr n) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hd29 : d ≠ 29#5) (hn29 : n ≠ 29#5)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (ha : ∀ b, (T b).regs.read n = a) (hr : ∀ b, (T b).mem.canRead a 8 = true)
    (hv : ∀ b, (T b).mem.read64 a = v)
    (h : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + (o + 4))) Lx O' Q' bb nn tt c V →
      (∀ b, (V b).regs = ((T b).regs.write n (a + off)).write d v) → (∀ b, (V b).mem = (T b).mem) →
      TReach k St V Q) :
    TReach k St T Q := by
  let Rf : Bool → RegFile := fun b => ((T b).regs.write n (a + off)).write d v
  refine tstep (BitVec.ofNat 64 (0x1001000 + o)) o _ [.memRead a 8]
    (fun b _ => { T b with regs := Rf b, pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) hdec rfl ho h4 (by simp)
    hW.xi.good hW.pc
    (fun b => not_stop htl (hW.xi.good b).2.1 (by rw [hW.pc b]; exact hnl.1) (by rw [hW.pc b]; exact hnl.2))
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrPost _ _ _ _ hd hn (by rw [ha b]; exact hr b), ha b, hv b, hW.pc b]
  · have := eff_ldr (T b) { T b with regs := Rf b, pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }
      .W64 .X64 (.gpr d) (.PostIndex (.gpr n) off) a (hW.xi.good b).2.2
      (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hn, ha b])
      (by simp [evalAddrMode, CpuState.readReg64, hn, ha b]) (hr b)
    simpa [MemWidth.bytes] using this
  have hX := xi_regs' hW.xi Rf (BitVec.ofNat 64 (0x1001000 + o) + 4#64) (fun i hi => by
    simp only [Rf]
    by_cases hid : i = d
    · subst hid; rw [rws, rws]
    · rw [rwn _ _ hid, rwn _ _ hid]
      by_cases hin : i = n
      · subst hin; rw [rws, rws]
      · rw [rwn _ _ hin, rwn _ _ hin]; exact hW.xi.low.1 i hi)
  have hV := vat_regs hz hW Rf _ (fun b => (T b).pstate) hX (fun b => by
    simp only [Rf]; rw [rwn _ _ (Ne.symm hd29), rwn _ _ (Ne.symm hn29)])
  exact h _ (vat_pc hV (pc4 o)) (fun _ => rfl) (fun _ => rfl)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX7
/-!
# q850 Task B (VecX7): the io frees' loop (`0x1003538`-`0x1003558`), one iteration

* `uPre`, `ioF i` (the io blocks from entry `i`), `uSec_pre`, `ioF_succ`, `ioF_len`.
* `vio_mid` (`0x1003538`: `ldr x0, [x19], #24`, free the input block, `subs x23`, `b.eq`).
* `vio_head` (`0x1003548`: `ldur w8, [x29, #-0x3c]` (`!ip`), `cbz`, free the output block, `b`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem ofNat_pred (m : Nat) (h : 1 ≤ m) : BitVec.ofNat 64 m - 1#64 = BitVec.ofNat 64 (m - 1) := by
  rw [show m = (m - 1) + 1 by omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO1
/-!
# q850 Task B (VecO1): stores into `do_vec`'s frame under `VAt` with any queue `O'` (`vat_store'`, `vastr'`)

As `vat_store`/`vastr` (VecT1), with `O' ⊆ p.L ++ Lx` (the call's first-use blocks), any secrets `S`
holding the scratch, and byte stores (`strb`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **`VAt` across a store into the frame**, any `O' ⊆ p.L ++ Lx`. -/
theorem vat_store' (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {pc pc' : BitVec 64}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State}
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c T) (cc n : Nat) (hn : n ≤ 8)
    (hcc : cc + n ≤ 0x90) (hk : cc + n ≤ 68 ∨ 72 ≤ cc) (m' : Bool → Memory)
    (hkeep : ∀ b x, Off x (vq p + BitVec.ofNat 64 cc) n → (m' b).read8 x = (T b).mem.read8 x)
    (hpv : ∀ b x, (m' b).perm x = (T b).mem.perm x ∧ (m' b).vmMeta x = (T b).mem.vmMeta x)
    (hX : XI S (fun b => { T b with mem := m' b, pc := pc' })) :
    VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c (fun b => { T b with mem := m' b, pc := pc' }) := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have ap : ∀ b (c' k' : Nat), c' < 2 ^ 32 → k' ≤ 8 → (c' + k' ≤ cc ∨ cc + n ≤ c') →
      ∀ i, i < k' → (m' b).read8 (vq p + BitVec.ofNat 64 c' + BitVec.ofNat 64 i) =
        (T b).mem.read8 (vq p + BitVec.ofNat 64 c' + BitVec.ofNat 64 i) :=
    fun b c' k' h1 h2 h3 i hi => hkeep b _ (vq_apn c' cc k' n h1 (by omega) h2 hn h3 i hi)
  refine ⟨hX, fun b => rfl, fun b => ?_, vsaved_frame hW.sv fun b c' h1 h2 =>
      read64_congr (P := fun x => ∃ i, i < 8 ∧ x = vq p + BitVec.ofNat 64 c' + BitVec.ofNat 64 i)
        (fun x ⟨i, hi, e⟩ => e ▸ ap b c' 8 (by omega) (by omega) (Or.inr (by omega)) i hi) _
        (fun i hi => ⟨i, hi, rfl⟩),
    fun b => ?_, fun b => ?_, hW.x29⟩
  · have hr := lr_of_vr (hW.r b)
    refine vr_of_lr (lr_step' hz hr hO' (F := fun a => ¬ Off a (vq p + BitVec.ofNat 64 cc) n)
      (fun a ha => Or.inl ?_) (fun a ha => ⟨(hpv b a).1, (hpv b a).2, hkeep b a (Classical.not_not.1 ha)⟩)
      (fun a => hpv b a) rfl ⟨_, rfl⟩) (hW.r b).sp
    unfold Off at ha
    have e : vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 (a - (vq p + BitVec.ofNat 64 cc)).toNat = a := by
      bv_omega
    rw [← e]
    exact scr_vq hlo cc _ (by omega)
  · show (m' b).read64 _ = _
    rw [← hW.slotv b, sp70_vq]
    exact read64_congr (P := fun x => ∃ i, i < 8 ∧ x = vq p + BitVec.ofNat 64 0x160 + BitVec.ofNat 64 i)
      (fun x ⟨i, hi, e⟩ => e ▸ ap b 0x160 8 (by omega) (by omega) (Or.inr (by omega)) i hi) _
      (fun i hi => ⟨i, hi, rfl⟩)
  · show (m' b).read32 _ = _
    rw [← hW.kindm b]
    exact read32_congr (P := fun x => ∃ i, i < 4 ∧ x = vq p + BitVec.ofNat 64 68 + BitVec.ofNat 64 i)
      (fun x ⟨i, hi, e⟩ => e ▸ ap b 68 4 (by omega) (by omega) (by omega) i hi) _
      (fun i hi => ⟨i, hi, rfl⟩)

/-- **A store into the frame** (`X64` or `B8`) under `VAt`, any `O' ⊆ p.L ++ Lx`, scratch secret. -/
theorem vastr' (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (hS : ∀ a, DrvScratch p a → S.mem a)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    (htl : TokLike St) (o : Nat) (sz : MemWidth) (rt : Reg) (addr : AddrMode) (cc : Nat)
    (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hsz : sz = .X64 ∨ sz = .B8) (hcc : cc + 8 ≤ 0x90) (hk : cc + 8 ≤ 68 ∨ 72 ≤ cc)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (vq p + BitVec.ofNat 64 cc, none))
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (h : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o) + 4#64) Lx O' Q'
        bb nn tt c (fun b => { T b with mem := (T b).mem.writeSized sz (vq p + BitVec.ofNat 64 cc) (v b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) →
      TReach k St (fun b => { T b with mem := (T b).mem.writeSized sz (vq p + BitVec.ofNat 64 cc) (v b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St T Q := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have hrw : ∀ b i, cc + i < 0xf0 → IsRw (T b).mem (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) ∧
      ¬ InImage (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) :=
    fun b i hi => lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo cc i hi)
  rcases hsz with rfl | rfl
  · have hst : ∀ b, StoreOk (T b).mem (vq p + BitVec.ofNat 64 cc) 8 := fun b =>
      storeOk_of_off (fun i hi => (hrw b i (by omega)).1) (fun i hi => (hrw b i (by omega)).2)
    refine xstepStr htl o .X64 rt addr _ v hdec ho h4 hnl hW.xi hW.pc hal hea (fun b => (hst b).1) hv ?_
    have hX := xi_store64 hW.xi (vq p + BitVec.ofNat 64 cc) v (BitVec.ofNat 64 (0x1001000 + o) + 4#64) hst
      (Or.inr fun i hi => hS _ (scr_vq hlo cc i (by omega)))
    exact h (vat_store' hz hO' hW cc 8 (by omega) hcc hk _ (fun b x hx => read8_write64_off _ _ _ _ hx)
      (fun b x => write64_pv (v b) (hst b).1 x) hX)
  · have hst : ∀ b, StoreOk (T b).mem (vq p + BitVec.ofNat 64 cc) 1 := fun b =>
      storeOk_of_off (fun i hi => (hrw b i (by omega)).1) (fun i hi => (hrw b i (by omega)).2)
    have hrw0 : ∀ b, IsRw (T b).mem (vq p + BitVec.ofNat 64 cc) := fun b => by
      have := (hrw b 0 (by omega)).1; simpa using this
    refine xstepStr htl o .B8 rt addr _ v hdec ho h4 hnl hW.xi hW.pc hal hea (fun b => (hst b).1) hv ?_
    have hX := xi_store8 hW.xi (vq p + BitVec.ofNat 64 cc) (fun b => (v b).truncate 8)
      (BitVec.ofNat 64 (0x1001000 + o) + 4#64) hst (Or.inr (hS _ (by
        have := scr_vq hlo cc 0 (by omega); simpa using this)))
    exact h (vat_store' hz hO' hW cc 1 (by omega) (by omega) (by omega) _
      (fun b x hx => by
        show ((T b).mem.write8 _ _).read8 x = _
        rw [read8_write8, if_neg]
        intro e; subst e; unfold Off at hx; simp at hx)
      (fun b x => write8_pv _ (hrw0 b) x) hX)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO2
/-!
# q850 Task B (VecO2): the inlined `write_all` loop under `VAt` (`vat_wr`, GENERIC over Seal's `wr_loop`)

From `VAt` at the loop head (`rC = u`, `rR = n`, the bytes in the scratch or the body's blocks, off the
stack below `vq`) to `VAt` at `o + offZ`, registers `x19`–`x29` but `rC`, `rR` kept, memory kept off the
stack below `vq`, permissions kept.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- Standard output at a body state. -/
theorem v_out (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) : StdoutOk w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ho, -⟩ := tokEntry_drvMem hz.he b
  unfold StdoutOk
  rw [hr.fds 1#64 (by decide), hz.hF.w.os b]; exact ho

/-- `VR` across a register / pc / flags change, any `O' ⊆ p.L ++ Lx`. -/
theorem vr_regs' (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    (hr : VR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) (R : RegFile) (pc : BitVec 64)
    (ps : PState) :
    VR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c { w with regs := R, pc := pc, pstate := ps } :=
  vr_of_lr (lr_step' hz (lr_of_vr hr) hO' (F := fun _ => False) (fun _ h => h.elim)
    (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl ⟨_, rfl⟩) hr.sp

/-- **The write loop under `VAt`**. -/
theorem vat_wr (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} (hcl : AfterClosed S)
    (hSs : ∀ a, DrvScratch p a → S.mem a)
    {St : Bool → State → Prop} {Q : (Bool → State) → Prop} (htl : TokLike St)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : Q850.Seal.WLCode o rC rR offZ offbl)
    (h29 : rC ≠ 29#5 ∧ rR ≠ 29#5)
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c n : Nat} {u : BitVec 64}
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    (hun : u.toNat + n ≤ 2 ^ 48)
    (hbl : ∀ a, InRange u n a → DrvScratch p a ∨ InLive Lx a)
    (hbs : ∀ a, InRange u n a → ¬ stackBelow p.stackLo (vq p) a) {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c W)
    (hxc : ∀ b, (W b).regs.read rC = u) (hxr : ∀ b, (W b).regs.read rR = BitVec.ofNat 64 n)
    (hdone : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o) + offZ)
        Lx O' Q' bb nn tt c V →
      (∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR →
          (V b).regs.read i = (W b).regs.read i) ∧
        (∀ a, ¬ stackBelow p.stackLo (vq p) a → (V b).mem.read8 a = (W b).mem.read8 a) ∧
        (∀ a, (V b).mem.perm a = (W b).mem.perm a ∧ (V b).mem.vmMeta a = (W b).mem.vmMeta a)) →
      TReach k St V Q) :
    TReach k St W Q := by
  have hio := ChachaPolyCt.ioOk k hz.hk
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  have hal0 := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hal := vq_al hal0 hsp0
  have hsub : ∀ d r a, d + r ≤ n → InRange (u + BitVec.ofNat 64 d) r a → InRange u n a := by
    intro d r a h ha
    unfold InRange at *
    rw [toNat_add_ofNat _ _ (by omega)] at ha; omega
  have hfrk : ∀ a, VFr p a → ¬ stackBelow p.stackLo (vq p) a := fun a ha h => by
    have := (vfr_facts hz ha).2.2.2; unfold stackBelow at h; omega
  let J : Nat → Bool → State → Prop := fun _ b w =>
    VR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w ∧
    (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → w.regs.read i = (W b).regs.read i) ∧
    (∀ a, ¬ stackBelow p.stackLo (vq p) a → w.mem.read8 a = (W b).mem.read8 a) ∧
    (∀ a, w.mem.perm a = (W b).mem.perm a ∧ w.mem.vmMeta a = (W b).mem.vmMeta a)
  refine Q850.Seal.wr_loop hio htl hcl hc (u := u) (sp0 := vq p) (lo := p.stackLo) (n := n) (J := J)
    hal (by rw [hq]; simp only [drvStackNeed] at hlo; omega)
    (by rw [hq]; simp only [mainFrameSize] at h48; omega)
    (fun a ha => hSs a (scr_belowV hz ha)) hun ?_ ?_ ?_ ?_ 0 W (Nat.zero_le _) hW.xi
    ⟨hW.pc, fun b => (hW.r b).sp, fun b => by rw [hxc b, BitVec.add_zero],
      fun b => by rw [hxr b, Nat.sub_zero], fun b => ⟨hW.r b, fun _ _ _ _ _ => rfl, fun _ _ => rfl,
        fun _ => ⟨rfl, rfl⟩⟩⟩
  · -- registers
    intro d b w R' pc' ps hJ hR
    exact ⟨vr_regs' hz hO' hJ.1 R' pc' ps, fun i h1 h2 h3 h4 => (hR i h1 h2 h3 h4).trans
      (hJ.2.1 i h1 h2 h3 h4), hJ.2.2.1, hJ.2.2.2⟩
  · -- `write`'s preconditions
    intro d b w hJ hd
    refine ⟨v_out hz (lr_of_vr hJ.1), fun a ha => lr_rw hz (lr_of_vr hJ.1) (scr_belowV hz ha),
      fun a ha => ?_⟩
    have hm' := hsub d (n - d) a (by omega) ha
    refine ⟨?_, hbs a hm'⟩
    rcases hbl a hm' with h | ⟨e, he, hea⟩
    · exact (lr_rw hz (lr_of_vr hJ.1) h).1
    · have hl := hz.hH.live env _ _ _ _ _ w hJ.1.inv
      exact ((hl.2 _ (List.mem_append_right _ he)).2 a hea).1
  · -- `write`'s effect
    intro d b w v hJ hd he
    refine ⟨vr_of_lr (lr_step' hz (lr_of_vr hJ.1) hO' (F := stackBelow p.stackLo (vq p))
      (fun a ha => Or.inl (scr_belowV hz ha)) he.mf (fun a => he.pk a) he.tp he.os) he.sp,
      fun i h1 h2 h3 h4 => (he.keep i h1 h2).trans (hJ.2.1 i h1 h2 h3 h4),
      fun a ha => ((he.mf a ha).2.2).trans (hJ.2.2.1 a ha),
      fun a => ⟨(he.pk a).1.trans (hJ.2.2.2 a).1, (he.pk a).2.trans (hJ.2.2.2 a).2⟩⟩
  · -- done
    intro V hXV hpc hsp hxc' hJ
    exact hdone V (vat_of hW hXV hpc (fun b => (hJ b).1)
      (fun b => (hJ b).2.1 29#5 (by decide) (by decide) (Ne.symm h29.1) (Ne.symm h29.2))
      (fun b a ha => (hJ b).2.2.1 a (hfrk a ha))) fun b => ⟨(hJ b).2.1, (hJ b).2.2.1, (hJ b).2.2.2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO3
/-!
# q850 Task B (VecO3): `VLoc` across the outputs, which change only the stack below `vq` and the output
scratch `[vq + 0x88, vq + 0x90)` (`VK3`, `vloc_congr3`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vk3_of (hz : VEnv k H E C env p s Y kind vs j) {c : Nat}
    (hc : c < 0xf0 ∨ (0x160 ≤ c ∧ c < 0x168)) (h2 : c < 0x88 ∨ 0x90 ≤ c) :
    VK3 p (vq p + BitVec.ofNat 64 c) := by
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  simp only [drvStackNeed, mainFrameSize] at hlo h48
  refine ⟨⟨c, hc, rfl⟩, fun h => ?_⟩
  unfold InRange at h; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega

theorem vk3_add (hz : VEnv k H E C env p s Y kind vs j) {c i : Nat}
    (hc : c + i < 0xf0 ∨ (0x160 ≤ c + i ∧ c + i < 0x168)) (h2 : c + i < 0x88 ∨ 0x90 ≤ c + i) :
    VK3 p (vq p + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact vk3_of hz hc h2

/-- **`VLoc` survives a change that keeps the lists, the body's blocks and the frame but the stack arguments
and the result cell**. -/
theorem vloc_congr3 (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)}
    (hr : LR H E C env p si (s b) (Y b)
      (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++ L2) O' Q' bb nn tt c w)
    {m m' : Memory}
    (hk : ∀ a, (InLive (lsts adl iol ads ios) a ∨ InRange aa (16 * ads.length) a ∨ InRange ia (24 * ios.length) a ∨
      (∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs, InRange (e.1 - 8#64) 8 a) ∨
      VK3 p a) → m'.read8 a = m.read8 a)
    (hL : VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs m) :
    VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs m' := by
  have hr' := hr
  rw [List.append_assoc] at hr'
  have fr : ∀ cc, cc + 8 ≤ 0x88 → True →
      m'.read64 (vq p + BitVec.ofNat 64 cc) = m.read64 (vq p + BitVec.ofNat 64 cc) :=
    fun cc hc _ => read64_congr (P := VK3 p) (fun a ha => hk a (Or.inr (Or.inr (Or.inr (Or.inr ha))))) _ fun i hi =>
      vk3_add hz (by omega) (by omega)
  have hkl : ∀ a, InLive (lsts adl iol ads ios) a → m'.read8 a = m.read8 a := fun a ha =>
    hk a (Or.inl ha)
  have hmA : (aa, 16 * ads.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by simp [uSec]
  have hmI : (ia, 24 * ios.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by simp [uSec]
  obtain ⟨hbA, -, hiA, -⟩ := ur_in2 hz hr hmA
  obtain ⟨hbI, -, hiI, -⟩ := ur_in2 hz hr hmI
  simp only at hbA hbI hiA hiI
  have cA : ∀ q, q + 8 ≤ 16 * ads.length →
      m'.read64 (aa + BitVec.ofNat 64 q) = m.read64 (aa + BitVec.ofNat 64 q) := fun q hq =>
    read64_congr (P := InRange aa (16 * ads.length)) (fun a ha => hk a (Or.inr (Or.inl ha))) _ fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ir_self (by have := Q850.Seal.blk_bnd0 hbA; omega) (by omega)
  have cI : ∀ q, q + 8 ≤ 24 * ios.length →
      m'.read64 (ia + BitVec.ofNat 64 q) = m.read64 (ia + BitVec.ofNat 64 q) := fun q hq =>
    read64_congr (P := InRange ia (24 * ios.length)) (fun a ha => hk a (Or.inr (Or.inr (Or.inl ha)))) _ fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ir_self (by have := Q850.Seal.blk_bnd0 hbI; omega) (by omega)
  refine ⟨hL.labs, hL.libs, hL.lobs, hL.oip, (fr 0x78 (by omega) trivial).trans hL.m78,
    (fr 0x70 (by omega) trivial).trans hL.m70,
    (fr 0x68 (by omega) trivial).trans hL.m68, (fr 0x60 (by omega) trivial).trans hL.m60,
    fun i hi => (ah_arr hz hr' hi hkl hL.arrA).1, fun i hi => (ih_arr hz hr' hi hkl hL.arrI).1,
    (fr 0x38 (by omega) trivial).trans hL.m38, (fr 0x30 (by omega) trivial).trans hL.m30,
    (fr 0x48 (by omega) trivial).trans hL.m48,
    (fr 0x20 (by omega) trivial).trans hL.m20, (fr 0x28 (by omega) trivial).trans hL.m28,
    (fr 0x18 (by omega) trivial).trans hL.m18,
    ?_, fun i h => ?_, fun i h => ?_, fun e he => ?_⟩
  · rw [← hL.ipm]
    exact read32_congr (P := VK3 p) (fun a ha => hk a (Or.inr (Or.inr (Or.inr (Or.inr ha))))) _ fun i hi =>
      vk3_add hz (by omega) (by omega)
  · obtain ⟨a1, a2⟩ := hL.aEnt i h
    exact ⟨(cA _ (by omega)).trans a1, (cA _ (by omega)).trans a2⟩
  · obtain ⟨a1, a2, a3⟩ := hL.iEnt i h
    exact ⟨(cI _ (by omega)).trans a1, (cI _ (by omega)).trans a2, (cI _ (by omega)).trans a3⟩
  · have hu : e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by
      have hl1 := hL.libs
      have hl2 := hL.lobs
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at he
      rcases he with ((rfl | rfl | he) | rfl | he) | he | he
      · simp [uSec]
      · exact hmA
      · unfold uSec; simp [he]
      · exact hmI
      · simp at he
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        simp only [List.length_zip] at hi
        simp only [List.getElem_zip]
        exact (mem_uSec_in hl1 hl2 (by omega)).1
      · cases ip
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (by simpa using he)
          simp only [List.length_zip] at hi
          simp only [List.getElem_zip]
          exact (mem_uSec_in hl1 hl2 (by omega)).2 rfl
        · simp at he
    rw [← hL.pre e he]
    have hb := (ur_in2 hz hr hu).1
    exact readLe_congr fun q hq => hk _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hu,
      inRange_off _ 8 q hq (by omega)⟩))))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO4
/-!
# q850 Task B (VecO4): the outputs' pair state `VOS` (relative to the call's return `W0`) and `VC` back
at `0x100351c` (`vos_of_vc`, `vos_next`, `vc_of_vos`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vos_of_vc {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64}
    {abs ibs obs : List (BitVec 64)} {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)}
    {pc : BitVec 64} {W : Bool → State}
    (hW : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 pc W) :
    VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W W :=
  ⟨hW.va, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem vos_next {ads ios : List Nat} {adl iol : BitVec 64} {N : Live} {Q2 : List (BitVec 32)}
    {U : List (BitVec 64 × Nat)} {pc pc' : BitVec 64} {W0 W V : Bool → State}
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W0 W)
    (hV : VAt H E C env p (vs.getD 0 0) kind s Y (secU p U) pc'
      (lsts adl iol ads ios ++ oBlks U ++ N) (p.O ++ N) Q2
      (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstPhys)
      (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstCount)
      (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstBytes)
      (vs.getD 1 0 + ads.sum + ios.sum + (if kind = 2 then vs.getD 2 0 else 0)) V)
    (hm : ∀ b a, ¬ stackBelow p.stackLo (vq p) a → ¬ InRange (vq p + BitVec.ofNat 64 0x88) 8 a →
      (V b).mem.read8 a = (W b).mem.read8 a)
    (h20 : ∀ b, (V b).regs.read 20#5 = (W b).regs.read 20#5)
    (h23 : ∀ b, (V b).regs.read 23#5 = (W b).regs.read 23#5)
    (h25 : ∀ b, (V b).regs.read 25#5 = (W b).regs.read 25#5) :
    VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc' W0 V :=
  ⟨hV, fun b a h1 h2 => (hm b a h1 h2).trans (hW.km b a h1 h2), fun b => (h20 b).trans (hW.x20 b),
    fun b => (h23 b).trans (hW.x23 b), fun b => (h25 b).trans (hW.x25 b)⟩

/-- The body's blocks are off the stack below `vq` and the output scratch. -/
theorem nscr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {a : BitVec 64} (ha : InLive Lx a) :
    ¬ stackBelow p.stackLo (vq p) a ∧ ¬ InRange (vq p + BitVec.ofNat 64 0x88) 8 a := by
  obtain ⟨e, he, hea⟩ := ha
  have hno := (hr.lx e he a hea).2.1
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  refine ⟨fun h => hno ((lfv hz).2.1 a (scr_belowV hz h)).1, fun h => hno ((lfv hz).2.1 a ?_).1⟩
  unfold InRange at h
  have e : vq p + BitVec.ofNat 64 0x88 + BitVec.ofNat 64 (a - (vq p + BitVec.ofNat 64 0x88)).toNat = a := by
    bv_omega
  rw [← e]
  exact scr_vq hlo 0x88 _ (by bv_omega)

/-- **`VC` at `0x100351c`** from `VC` at the call's return and `VOS`. -/
theorem vc_of_vos (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {pc0 : BitVec 64} {W0 W : Bool → State}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 pc0 W0)
    (hV : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U 0x100351c#64 W0 W) :
    VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x100351c#64 W := by
  have eL : lsts adl iol ads ios ++ oBlks U ++ N = lsts adl iol ads ios ++
      oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++ (oBlks (uTag kind vs tb) ++ N) := by
    rw [hW0.hU]; simp [oBlks]
  have hkm : ∀ b a, InLive (lsts adl iol ads ios ++ oBlks U ++ N) a → (W b).mem.read8 a = (W0 b).mem.read8 a :=
    fun b a ha => hV.km b a (nscr hz (lr_of_vr (hV.va.r b)) ha).1 (nscr hz (lr_of_vr (hV.va.r b)) ha).2
  refine ⟨hW0.hU, hV.va, hW0.nO, fun b => ?_, fun b => (hV.x25 b).trans (hW0.x25 b),
    fun b => (hV.x20 b).trans (hW0.x20 b), fun b => (hV.x23 b).trans (hW0.x23 b), fun hk b => ?_, hW0.t0,
    fun h => absurd h (by decide), fun h => absurd h (by decide), hW0.nne⟩
  · have hr := lr_of_vr ((vat_lx hV.va eL).r b)
    have hin : ∀ a, InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) a →
        InLive (lsts adl iol ads ios ++ oBlks U ++ N) a := fun a ⟨e, he, hea⟩ =>
      ⟨e, by rw [eL]; exact List.mem_append_left _ he, hea⟩
    have hmA : (aa, 16 * ads.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by simp [uSec]
    have hmI : (ia, 24 * ios.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by simp [uSec]
    refine vloc_congr3 hz hr (fun a ha => ?_) (hW0.loc b)
    rcases ha with ha | ha | ha | ⟨e, he, hea⟩ | ha
    · obtain ⟨e, he, hea⟩ := ha
      exact hkm b a (hin a ⟨e, List.mem_append_left _ he, hea⟩)
    · exact hkm b a (hin a ((ur_in2 hz hr hmA).2.2.1 a ha))
    · exact hkm b a (hin a ((ur_in2 hz hr hmI).2.2.1 a ha))
    · have hb := (ur_in2 hz hr he).1
      refine hkm b a (hin a ((ur_in2 hz hr he).2.1 a ?_))
      unfold InRange at hea ⊢
      simp only [Q850.Seal.blk]
      omega
    · have hf := vfr_facts hz ha.1
      refine hV.km b a (fun h => ?_) ha.2
      unfold stackBelow at h; omega
  · rw [← hW0.kt hk b]
    have hm : (tb, vs.getD 2 0) ∈ U := by rw [hW0.hU]; simp [uTag, hk]
    have hr := lr_of_vr (hV.va.r b)
    have hq := (ur_in2 hz hr hm).2.2.2
    exact readLe_congr fun q hq' => hkm b _ (by
      obtain ⟨e, he, hea⟩ := hq q hq'
      exact ⟨e, List.mem_append_left _ he, hea⟩)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO5
/-!
# q850 Task B (VecO5): the outputs' status byte (`0x10033f8`-`0x1003434`, `vo_stat`)

```
23f8 cmp  w0, #0          ; 23fc mov w24, w0     ; 2400 sub x26, x29, #8   ; 2404 cset w8, ne
2408 mov  w27, #1         ; 240c strb w8, [x29, #-8]
2410 write_all loop (x26 cursor, x27 left = 1), exit cbz x27 -> 2438
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem wcV1 : Q850.Seal.WLCode 0x2410 26#5 27#5 0x28#64 0xb99c#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem vo_hO' {ads ios : List Nat} {adl iol : BitVec 64} {U : List (BitVec 64 × Nat)} {N : Live}
    (hz : VEnv k H E C env p s Y kind vs j) :
    ∀ a, InLive (p.O ++ N) a → InLive (p.L ++ (lsts adl iol ads ios ++ oBlks U ++ N)) a := by
  rintro a ⟨e, he, hea⟩
  rcases List.mem_append.1 he with he | he
  · exact Q850.Seal.inLive_l ((lfv hz).2.2.2 a ⟨e, he, hea⟩)
  · exact Q850.Seal.inLive_r ⟨e, List.mem_append_right _ he, hea⟩

theorem vo_cl (p : DrvArgs) (U : List (BitVec 64 × Nat)) : AfterClosed (secU p U) :=
  afterClosed_addMem (afterClosed_drvSec p) _

theorem vo_scr {U : List (BitVec 64 × Nat)} (a : BitVec 64) (h : DrvScratch p a) : (secU p U).mem a :=
  Or.inl (Or.inr h)

/-- The output scratch byte(s) at `vq + 0x88`. -/
theorem o88 (hz : VEnv k H E C env p s Y kind vs j) {n : Nat} (hn : n ≤ 8) :
    (vq p + BitVec.ofNat 64 0x88).toNat + n ≤ 2 ^ 48 ∧
    (∀ a, InRange (vq p + BitVec.ofNat 64 0x88) n a → DrvScratch p a) ∧
    (∀ a, InRange (vq p + BitVec.ofNat 64 0x88) n a → ¬ stackBelow p.stackLo (vq p) a) := by
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  simp only [drvStackNeed, mainFrameSize] at hlo h48
  have e : (vq p + BitVec.ofNat 64 0x88).toNat = (vq p).toNat + 0x88 := toNat_add_ofNat _ _ (by omega)
  refine ⟨by omega, fun a ha => ?_, fun a ha h => ?_⟩
  · unfold InRange at ha
    have e2 : vq p + BitVec.ofNat 64 0x88 + BitVec.ofNat 64 (a - (vq p + BitVec.ofNat 64 0x88)).toNat = a := by
      bv_omega
    rw [← e2]
    exact scr_vq (by simp only [drvStackNeed]; omega) 0x88 _ (by rw [e] at ha; bv_omega)
  · unfold InRange at ha; unfold stackBelow at h; omega

theorem vo_stat (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {r : BitVec 64}
    {W0 : Bool → State}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    (hr : ∀ b, (W0 b).regs.read 0#5 = r)
    (h : ∀ V, VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2438)) W0 V →
      (∀ b, (V b).regs.read 24#5 = (r.truncate 32).zeroExtend 64) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W0 (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hO := vos_of_vc hW0
  have hO' := vo_hO' (ads := ads) (ios := ios) (adl := adl) (iol := iol) (U := U) (N := N) hz
  have hV0 := vat_pc hW0.va (pc' := BitVec.ofNat 64 (0x1001000 + 0x23f8)) (by decide)
  let Fl : PState := flagsWI .SUBS r 0#12
  -- cmp w0, #0
  refine vR hz htl 0x23f8 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (W0 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x23f8 + 4))) (fun _ => Fl) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (Q850.Seal.nl_29 0x23f8 (by decide) (by decide)) hV0
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hr b, hV0.pc b]; rfl)
    (fun i hi => hV0.xi.low.1 i hi) (fun _ => rfl) (fun _ => rfl) fun V1 hV1 r1 m1 p1 => ?_
  -- mov w24, w0
  let v24 : BitVec 64 := (r.truncate 32).zeroExtend 64
  refine vR hz htl 0x23fc (.logicalShift .W32 .ORR (.gpr 24#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (V1 b).regs.write 24#5 v24) (BitVec.ofNat 64 (0x1001000 + (0x23fc + 4)))
    (fun b => (V1 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x23fc (by decide) (by decide)) hV1
    (fun b => by rw [Q796.exec_movw _ _ _ rfl rfl, r1 b, hr b, hV1.pc b, pc4])
    (pubR (R := fun b => (V1 b).regs) (fun i hi => hV1.xi.low.1 i hi) 24#5 _)
    (fun hf => hV1.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V2 hV2 r2 m2 p2 => ?_
  -- sub x26, x29, #8
  refine vR hz htl 0x2400 (.addSubImm .W64 .SUB (.gpr 26#5) (.gpr 29#5) 8#12 false)
    (fun b => (V2 b).regs.write 26#5 (vq p + BitVec.ofNat 64 0x88)) (BitVec.ofNat 64 (0x1001000 + (0x2400 + 4)))
    (fun b => (V2 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2400 (by decide) (by decide)) hV2
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl, hV2.x29 b, hV2.pc b, pc4,
        show vq p + 0x90#64 - (8#12 : BitVec 12).zeroExtend 64 = vq p + BitVec.ofNat 64 0x88 by bv_omega])
    (pubR (R := fun b => (V2 b).regs) (fun i hi => hV2.xi.low.1 i hi) 26#5 _)
    (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 p3 => ?_
  -- cset w8, ne
  let cs : BitVec 64 := if Fl.z = true then 0#64 else 1#64
  refine vR hz htl 0x2404 (.condSelect .W32 .CSINC (.gpr 8#5) .xzr .xzr .EQ)
    (fun b => (V3 b).regs.write 8#5 cs) (BitVec.ofNat 64 (0x1001000 + (0x2404 + 4)))
    (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2404 (by decide) (by decide)) hV3
    (fun b => by
      have hps : (V3 b).pstate = Fl := by rw [p3 b, p2 b, p1 b]
      have hpc : (V3 b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + (0x2404 + 4)) := by rw [hV3.pc b, pc4]
      simp only [cs]
      cases hzz : Fl.z <;>
      simp [execInstPure, execCondSelect, ConditionHolds, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hps, hzz, hpc] <;> rfl)
    (pubR (R := fun b => (V3 b).regs) (fun i hi => hV3.xi.low.1 i hi) 8#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V4 hV4 r4 m4 p4 => ?_
  -- mov w27, #1
  refine vR hz htl 0x2408 (.moveWide .W32 .MOVZ (.gpr 27#5) 1#16 0)
    (fun b => (V4 b).regs.write 27#5 ((1#16).zeroExtend 64)) (BitVec.ofNat 64 (0x1001000 + (0x2408 + 4)))
    (fun b => (V4 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2408 (by decide) (by decide)) hV4
    (fun b => by rw [exec_movz32 _ _ _ rfl, hV4.pc b, pc4])
    (pubR (R := fun b => (V4 b).regs) (fun i hi => hV4.xi.low.1 i hi) 27#5 _)
    (fun hf => hV4.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V5 hV5 r5 m5 p5 => ?_
  have hR5 : ∀ b, (V5 b).regs = (((((W0 b).regs.write 24#5 v24).write 26#5 (vq p + BitVec.ofNat 64 0x88)).write
      8#5 cs).write 27#5 ((1#16).zeroExtend 64)) := fun b => by rw [r5 b, r4 b, r3 b, r2 b, r1 b]
  have hM5 : ∀ b, (V5 b).mem = (W0 b).mem := fun b => by rw [m5 b, m4 b, m3 b, m2 b, m1 b]
  -- strb w8, [x29, #-8]
  refine vastr' hz vo_scr hO' htl 0x240c .B8 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) 0x88
    (fun _ => cs) rfl (by decide) (by decide) (Q850.Seal.nl_29 0x240c (by decide) (by decide)) (Or.inr rfl)
    (by decide) (Or.inr (by decide)) hV5
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV5.x29 b) b 0x88 _ (by decide))
    (fun b => by
      simp only [CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true,
        if_false]
      rw [hR5 b, rwn _ _ (by decide), rws]) fun hV6 => ?_
  obtain ⟨u1, u2, u3⟩ := o88 hz (n := 1) (by omega)
  refine vat_wr hz (vo_cl p U) vo_scr htl wcV1 ⟨by decide, by decide⟩ hO' u1 (fun a ha => Or.inl (u2 a ha)) u3
    (vat_pc hV6 (pc' := BitVec.ofNat 64 (0x1001000 + 0x2410)) (by decide))
    (fun b => by show (V5 b).regs.read 26#5 = _; rw [hR5 b, rwn _ _ (by decide), rwn _ _ (by decide), rws])
    (fun b => by show (V5 b).regs.read 27#5 = _; rw [hR5 b, rws]; rfl) fun V hV hk => ?_
  have hm6 : ∀ b a, ¬ InRange (vq p + BitVec.ofNat 64 0x88) 8 a →
      ((V5 b).mem.writeSized .B8 (vq p + BitVec.ofNat 64 0x88) cs).read8 a = (V5 b).mem.read8 a := fun b a ha => by
    show ((V5 b).mem.write8 _ _).read8 a = _
    rw [read8_write8, if_neg]
    rintro rfl; apply ha; unfold InRange; omega
  refine h V (vos_next hO (vat_pc hV (by decide)) (fun b a h1 h2 => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_))
    (fun b => ?_)
  · exact ((hk b).2.1 a h1).trans ((hm6 b a h2).trans (by rw [hM5 b]))
  · rw [(hk b).1 _ (by decide) (by decide) (by decide) (by decide)]; show (V5 b).regs.read _ = _
    rw [hR5 b, rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
  · rw [(hk b).1 _ (by decide) (by decide) (by decide) (by decide)]; show (V5 b).regs.read _ = _
    rw [hR5 b, rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
  · rw [(hk b).1 _ (by decide) (by decide) (by decide) (by decide)]; show (V5 b).regs.read _ = _
    rw [hR5 b, rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
  · rw [(hk b).1 _ (by decide) (by decide) (by decide) (by decide)]; show (V5 b).regs.read _ = _
    rw [hR5 b, rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO6
/-!
# q850 Task B (VecO6): the outputs' dispatch (`0x1003438`-`0x1003444`, `vo_disp`)

```
2438 cbz  w24, 251c        ; failure: no outputs
243c ldr  w8, [sp, #0x44]  ; kind
2440 cmp  w8, #1
2444 b.ne 2480             ; sealv / openvd
2448 …                     ; openv
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem cbz_w24 (r : BitVec 64) :
    ((((r.truncate 32).zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64 == (0#64 : BitVec 64)) =
      decide (r.truncate 32 = 0#32) := by
  by_cases h : r.truncate 32 = 0#32
  · simp only [h, decide_true]; decide
  · simp only [h, decide_false]
    apply beq_false_of_ne
    intro e; apply h
    have := congrArg (fun x : BitVec 64 => x.truncate 32) e
    simpa using this

/-- `VOS` across a step changing only `x8` (or no register) and not memory. -/
theorem vos_r {ads ios : List Nat} {adl iol : BitVec 64} {N : Live} {Q2 : List (BitVec 32)}
    {U : List (BitVec 64 × Nat)} {pc pc' : BitVec 64} {W0 W V : Bool → State}
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W0 W)
    (hV : VAt H E C env p (vs.getD 0 0) kind s Y (secU p U) pc'
      (lsts adl iol ads ios ++ oBlks U ++ N) (p.O ++ N) Q2
      (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstPhys)
      (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstCount)
      (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstBytes)
      (vs.getD 1 0 + ads.sum + ios.sum + (if kind = 2 then vs.getD 2 0 else 0)) V)
    (hm : ∀ b, (V b).mem = (W b).mem)
    (hr : ∀ b (i : BitVec 5), (i = 20#5 ∨ i = 23#5 ∨ i = 25#5) → (V b).regs.read i = (W b).regs.read i) :
    VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc' W0 V :=
  vos_next hW hV (fun b a _ _ => by rw [hm b]) (fun b => hr b _ (Or.inl rfl))
    (fun b => hr b _ (Or.inr (Or.inl rfl))) (fun b => hr b _ (Or.inr (Or.inr rfl)))

theorem vo_disp (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {N : Live} {Q2 : List (BitVec 32)} {U : List (BitVec 64 × Nat)}
    {r : BitVec 64} {W0 W : Bool → State}
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2438)) W0 W)
    (h24 : ∀ b, (W b).regs.read 24#5 = (r.truncate 32).zeroExtend 64)
    (hfail : ∀ V, VOS H E C env p s Y kind vs ads ios adl iol N Q2 U 0x100351c#64 W0 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s))
    (h1 : kind = 1 → r.truncate 32 ≠ 0#32 → ∀ V,
      VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2448)) W0 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s))
    (hn1 : kind ≠ 1 → r.truncate 32 ≠ 0#32 → ∀ V,
      VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2480)) W0 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hk := hz.hF.kle
  have hV0 := hW.va
  have hc24 : ∀ b, ((W b).readReg .W32 (.gpr 24#5) == 0#64) = decide (r.truncate 32 = 0#32) := fun b => by
    simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      show ((24#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false, h24 b]
    exact cbz_w24 r
  by_cases h0 : r.truncate 32 = 0#32
  · -- cbz w24 (taken)
    refine vR hz htl 0x2438 (.cbz .W32 false (.gpr 24#5) 0xe4#64) (fun b => (W b).regs) 0x100351c#64
      (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x2438 (by decide) (by decide)) hV0
      (fun b => by rw [exec_cbz32, hc24 b, hV0.pc b, decide_eq_true h0]; rfl)
      (fun i hi => hV0.xi.low.1 i hi) (fun hf => hV0.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V1 hV1 r1 m1 _ => hfail V1 (vos_r hW hV1 m1 fun b i _ => by rw [r1 b])
  refine vR hz htl 0x2438 (.cbz .W32 false (.gpr 24#5) 0xe4#64) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2438 + 4))) (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (Q850.Seal.nl_29 0x2438 (by decide) (by decide)) hV0
    (fun b => by rw [exec_cbz32, hc24 b, hV0.pc b, decide_eq_false h0]; rfl)
    (fun i hi => hV0.xi.low.1 i hi) (fun hf => hV0.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V1 hV1 r1 m1 _ => ?_
  have hO1 := vos_r hW hV1 m1 fun b i _ => by rw [r1 b]
  -- ldr w8, [sp, #0x44]
  refine vL hz htl 0x243c .W32 .W32 8#5 (.Offset .sp 0x44#64) (vq p + BitVec.ofNat 64 0x44)
    (BitVec.ofNat 64 kind) rfl (by decide) (by decide) (Q850.Seal.nl_29 0x243c (by decide) (by decide)) rfl
    (by decide) hV1 (fun b => vspal hz (fun b => (hV1.r b).sp) b _) (fun b => vspea (fun b => (hV1.r b).sp) b 0x44)
    (fun b => canRead_rw fun i hi => vfrw hz hV1 b 0x44 (by decide) i (by
      have : MemWidth.W32.bytes = 4 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [show (0x44 : Nat) = 68 from rfl, hV1.kindm b]
      rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide)
    fun V2 hV2 r2 m2 => ?_
  have hO2 := vos_r hO1 hV2 m2 fun b i hi => by
    rw [r2 b, rwn _ _ (by rcases hi with rfl | rfl | rfl <;> decide)]
  have hx8 : ∀ b, (V2 b).regs.read 8#5 = BitVec.ofNat 64 kind := fun b => by rw [r2 b, rws]
  -- cmp w8, #1
  refine vR hz htl 0x2440 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x001#12 false) (fun b => (V2 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2440 + 4))) (fun _ => flagsWI .SUBS (BitVec.ofNat 64 kind) 0x001#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2440 (by decide) (by decide)) hV2
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hx8 b, hV2.pc b]; rfl)
    (fun i hi => hV2.xi.low.1 i hi) (fun _ => rfl) (fun _ => rfl) fun V3 hV3 r3 m3 p3 => ?_
  have hO3 := vos_r hO2 hV3 m3 fun b i _ => by rw [r3 b]
  -- b.ne 0x1003480
  by_cases hk1 : kind = 1
  · refine vR hz htl 0x2444 (.bCond .NE 0x3c#64) (fun b => (V3 b).regs) (BitVec.ofNat 64 (0x1001000 + 0x2448))
      (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x2444 (by decide) (by decide)) hV3
      (fun b => by rw [exec_bcond', p3 b, ne1_kind kind hk, decide_eq_false (by omega), hV3.pc b]; rfl)
      (fun i hi => hV3.xi.low.1 i hi) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V4 hV4 r4 m4 _ => h1 hk1 h0 V4 (vos_r hO3 hV4 m4 fun b i _ => by rw [r4 b])
  · refine vR hz htl 0x2444 (.bCond .NE 0x3c#64) (fun b => (V3 b).regs) (BitVec.ofNat 64 (0x1001000 + 0x2480))
      (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x2444 (by decide) (by decide)) hV3
      (fun b => by rw [exec_bcond', p3 b, ne1_kind kind hk, decide_eq_true hk1, hV3.pc b]; rfl)
      (fun i hi => hV3.xi.low.1 i hi) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V4 hV4 r4 m4 _ => hn1 hk1 h0 V4 (vos_r hO3 hV4 m4 fun b i _ => by rw [r4 b])

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO7
/-!
# q850 Task B (VecO7): `VOS` reads and `openv`'s `write_u64` (`0x1003448`-`0x10034a4`, `vo_one`)

```
2448 ldur x8, [x29, #-0x38]  ; out_total_bytes
244c sub  x24, x29, #8
2450 mov  w26, #8
2454 stur x8, [x29, #-8]
2458 write_all loop (x24 cursor, x26 left = 8), exit cbz x26 -> 24a4
24a4 ldur x19, [x29, #-0x38]
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vq_off88 (hz : VEnv k H E C env p s Y kind vs j) (cc i : Nat) (hc : cc + i < 0x88) :
    ¬ stackBelow p.stackLo (vq p) (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) ∧
    ¬ InRange (vq p + BitVec.ofNat 64 0x88) 8 (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) := by
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  simp only [drvStackNeed, mainFrameSize] at hlo h48
  have e : (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i).toNat = (vq p).toNat + cc + i :=
    tn_add2 (by omega)
  have e2 : (vq p + BitVec.ofNat 64 0x88).toNat = (vq p).toNat + 0x88 := toNat_add_ofNat _ _ (by omega)
  unfold stackBelow InRange
  omega

theorem off_of_nir {x a : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 48) (h : ¬ InRange x 8 a) : Off a x 8 := by
  unfold Off; unfold InRange at h
  have := a.isLt
  have := x.isLt
  rw [BitVec.toNat_sub]
  omega

section
variable {ads ios : List Nat} {adl iol : BitVec 64} {N : Live} {Q2 : List (BitVec 32)}
  {U : List (BitVec 64 × Nat)} {pc : BitVec 64} {W0 W : Bool → State}

theorem vos_fr64 (hz : VEnv k H E C env p s Y kind vs j)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W0 W) (b : Bool) (cc : Nat) (hc : cc + 8 ≤ 0x88) :
    (W b).mem.read64 (vq p + BitVec.ofNat 64 cc) = (W0 b).mem.read64 (vq p + BitVec.ofNat 64 cc) :=
  read64_congr (P := fun a => ¬ stackBelow p.stackLo (vq p) a ∧ ¬ InRange (vq p + BitVec.ofNat 64 0x88) 8 a)
    (fun a ha => hW.km b a ha.1 ha.2) _ fun i hi => vq_off88 hz cc i (by omega)

/-- The body's bytes agree with `W0`. -/
theorem vos_lx (hz : VEnv k H E C env p s Y kind vs j)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W0 W) (b : Bool) (a : BitVec 64)
    (ha : InLive (lsts adl iol ads ios ++ oBlks U ++ N) a) :
    (W b).mem.read8 a = (W0 b).mem.read8 a :=
  hW.km b a (nscr hz (lr_of_vr (hW.va.r b)) ha).1 (nscr hz (lr_of_vr (hW.va.r b)) ha).2

theorem vos_u (hz : VEnv k H E C env p s Y kind vs j)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W0 W) (b : Bool) {e : BitVec 64 × Nat}
    (he : e ∈ U) (a : BitVec 64) (ha : InRange e.1 e.2 a) : InLive (lsts adl iol ads ios ++ oBlks U ++ N) a := by
  obtain ⟨f, hf, hfa⟩ := (ur_in2 hz (lr_of_vr (hW.va.r b)) he).2.2.1 a ha
  exact ⟨f, List.mem_append_left _ hf, hfa⟩

theorem vos_u64 (hz : VEnv k H E C env p s Y kind vs j)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W0 W) (b : Bool) {e : BitVec 64 × Nat}
    (he : e ∈ U) (q : Nat) (hq : q + 8 ≤ e.2) :
    (W b).mem.read64 (e.1 + BitVec.ofNat 64 q) = (W0 b).mem.read64 (e.1 + BitVec.ofNat 64 q) := by
  have hb := Q850.Seal.blk_bnd0 (ur_in2 hz (lr_of_vr (hW.va.r b)) he).1
  refine read64_congr (P := fun a => InLive (lsts adl iol ads ios ++ oBlks U ++ N) a)
    (fun a ha => vos_lx hz hW b a ha) _ (fun i hi => vos_u hz hW b he _ ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ir_self (by omega) (by omega)

theorem vos_cr (hz : VEnv k H E C env p s Y kind vs j)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W0 W) (b : Bool) {e : BitVec 64 × Nat}
    (he : e ∈ U) (q n : Nat) (hq : q + n ≤ e.2) :
    (W b).mem.canRead (e.1 + BitVec.ofNat 64 q) n = true := by
  have hr := lr_of_vr (hW.va.r b)
  obtain ⟨hbb, -, hin, -⟩ := ur_in2 hz hr he
  have hb := Q850.Seal.blk_bnd0 hbb
  have hl := hz.hH.live env _ _ _ _ _ (W b) hr.inv
  refine canRead_rw fun i hi => ?_
  obtain ⟨f, hf, hfa⟩ := hin (e.1 + BitVec.ofNat 64 q + BitVec.ofNat 64 i) (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ir_self (by omega) (by omega))
  exact ((hl.2 f (List.mem_append_right _ (List.mem_append_left _ hf))).2 _ hfa).1

end

theorem wcV2 : Q850.Seal.WLCode 0x2458 24#5 26#5 0x4c#64 0xb954#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- **`openv`'s count** (`write_u64(out_total_bytes)`), to `0x10034a8` with `x19` the count. -/
theorem vo_one (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W0 W : Bool → State}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2448)) W0 W)
    (h : ∀ V, VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x24a8)) W0 V →
      (∀ b, (V b).regs.read 19#5 = (W0 false).mem.read64 (vq p + BitVec.ofNat 64 0x58)) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hO' := vo_hO' (ads := ads) (ios := ios) (adl := adl) (iol := iol) (U := U) (N := N) hz
  let c : BitVec 64 := (W0 false).mem.read64 (vq p + BitVec.ofNat 64 0x58)
  have hV0 := hW.va
  -- ldur x8, [x29, #-0x38]
  refine vL hz htl 0x2448 .W64 .X64 8#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64)
    (vq p + BitVec.ofNat 64 0x58) c rfl (by decide) (by decide) (Q850.Seal.nl_29 0x2448 (by decide) (by decide))
    rfl (by decide) hV0 (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV0.x29 b) b 0x58 _ (by decide))
    (fun b => canRead_rw fun i hi => vfrw hz hV0 b 0x58 (by decide) i (by
      have : MemWidth.X64.bytes = 8 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [vos_fr64 hz hW b 0x58 (by decide)]; exact hW0.cl rfl b)
    fun V1 hV1 r1 m1 => ?_
  have hO1 := vos_r hW hV1 m1 fun b i hi => by
    rw [r1 b, rwn _ _ (by rcases hi with rfl | rfl | rfl <;> decide)]
  -- sub x24, x29, #8
  refine vR hz htl 0x244c (.addSubImm .W64 .SUB (.gpr 24#5) (.gpr 29#5) 8#12 false)
    (fun b => (V1 b).regs.write 24#5 (vq p + BitVec.ofNat 64 0x88)) (BitVec.ofNat 64 (0x1001000 + (0x244c + 4)))
    (fun b => (V1 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x244c (by decide) (by decide)) hV1
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl, hV1.x29 b, hV1.pc b, pc4,
        show vq p + 0x90#64 - (8#12 : BitVec 12).zeroExtend 64 = vq p + BitVec.ofNat 64 0x88 by bv_omega])
    (pubR (R := fun b => (V1 b).regs) (fun i hi => hV1.xi.low.1 i hi) 24#5 _)
    (fun hf => hV1.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V2 hV2 r2 m2 p2 => ?_
  -- mov w26, #8
  refine vR hz htl 0x2450 (.moveWide .W32 .MOVZ (.gpr 26#5) 8#16 0)
    (fun b => (V2 b).regs.write 26#5 ((8#16).zeroExtend 64)) (BitVec.ofNat 64 (0x1001000 + (0x2450 + 4)))
    (fun b => (V2 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2450 (by decide) (by decide)) hV2
    (fun b => by rw [exec_movz32 _ _ _ rfl, hV2.pc b, pc4])
    (pubR (R := fun b => (V2 b).regs) (fun i hi => hV2.xi.low.1 i hi) 26#5 _)
    (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 p3 => ?_
  have hR3 : ∀ b, (V3 b).regs = (((W b).regs.write 8#5 c).write 24#5 (vq p + BitVec.ofNat 64 0x88)).write
      26#5 ((8#16).zeroExtend 64) := fun b => by rw [r3 b, r2 b, r1 b]
  have hM3 : ∀ b, (V3 b).mem = (W b).mem := fun b => by rw [m3 b, m2 b, m1 b]
  -- stur x8, [x29, #-8]
  refine vastr' hz vo_scr hO' htl 0x2454 .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) 0x88
    (fun _ => c) rfl (by decide) (by decide) (Q850.Seal.nl_29 0x2454 (by decide) (by decide)) (Or.inl rfl)
    (by decide) (Or.inr (by decide)) hV3
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV3.x29 b) b 0x88 _ (by decide))
    (fun b => by
      simp only [CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true,
        if_false]
      rw [hR3 b, rwn _ _ (by decide), rwn _ _ (by decide), rws]) fun hV4 => ?_
  obtain ⟨u1, u2, u3⟩ := o88 hz (n := 8) (by omega)
  refine vat_wr hz (vo_cl p U) vo_scr htl wcV2 ⟨by decide, by decide⟩ hO' u1 (fun a ha => Or.inl (u2 a ha)) u3
    (vat_pc hV4 (pc' := BitVec.ofNat 64 (0x1001000 + 0x2458)) (by decide))
    (fun b => by show (V3 b).regs.read 24#5 = _; rw [hR3 b, rwn _ _ (by decide), rws])
    (fun b => by show (V3 b).regs.read 26#5 = _; rw [hR3 b, rws]; rfl) fun V hV hk => ?_
  have hm6 : ∀ b a, ¬ InRange (vq p + BitVec.ofNat 64 0x88) 8 a →
      ((V3 b).mem.writeSized .X64 (vq p + BitVec.ofNat 64 0x88) c).read8 a = (V3 b).mem.read8 a := fun b a ha => by
    show ((V3 b).mem.write64 _ _).read8 a = _
    exact read8_write64_off _ _ _ _ (off_of_nir (by omega) ha)
  have hk' : ∀ b (i : BitVec 5), (i = 20#5 ∨ i = 23#5 ∨ i = 25#5) → (V b).regs.read i = (W b).regs.read i :=
    fun b i hi => by
      rcases hi with rfl | rfl | rfl <;>
      · rw [(hk b).1 _ (by decide) (by decide) (by decide) (by decide)]; show (V3 b).regs.read _ = _
        rw [hR3 b, rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
  have hO5 := vos_next hW (vat_pc hV (pc' := BitVec.ofNat 64 (0x1001000 + 0x24a4)) (by decide))
    (fun b a h1 h2 => ((hk b).2.1 a h1).trans ((hm6 b a h2).trans (by rw [hM3 b])))
    (fun b => hk' b _ (Or.inl rfl)) (fun b => hk' b _ (Or.inr (Or.inl rfl))) (fun b => hk' b _ (Or.inr (Or.inr rfl)))
  -- ldur x19, [x29, #-0x38]
  refine vL hz htl 0x24a4 .W64 .X64 19#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64)
    (vq p + BitVec.ofNat 64 0x58) c rfl (by decide) (by decide) (Q850.Seal.nl_29 0x24a4 (by decide) (by decide))
    rfl (by decide) hO5.va (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hO5.va.x29 b) b 0x58 _ (by decide))
    (fun b => canRead_rw fun i hi => vfrw hz hO5.va b 0x58 (by decide) i (by
      have : MemWidth.X64.bytes = 8 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [vos_fr64 hz hO5 b 0x58 (by decide)]; exact hW0.cl rfl b)
    fun V6 hV6 r6 m6 => ?_
  exact h V6 (vos_r hO5 hV6 m6 fun b i hi => by
    rw [r6 b, rwn _ _ (by rcases hi with rfl | rfl | rfl <;> decide)]) fun b => by rw [r6 b, rws]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO8
/-!
# q850 Task B (VecO8): the sum of the io lengths (`sealv`/`openvd`, `0x1003480`-`0x10034a0`, `vo_sum`)

```
2480 cbz  x23, 2514
2484 ldur x8, [x29, #-0x28]   ; iol
2488 mov  x19, xzr
248c mov  x9, x23
2490 ldr  x10, [x8], #8
2494 subs x9, x9, #1
2498 add  x19, x10, x19
249c b.ne 2490
24a0 b    24a8
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem ofNat_sum_succ (ios : List Nat) (i : Nat) (hi : i < ios.length) :
    BitVec.ofNat 64 ios[i] + BitVec.ofNat 64 (ios.take i).sum = BitVec.ofNat 64 (ios.take (i + 1)).sum := by
  have e : (ios.take (i + 1)).sum = (ios.take i).sum + ios[i] := by
    induction ios generalizing i with
    | nil => simp at hi
    | cons a l ih =>
      cases i with
      | zero => simp
      | succ i => simp [List.take_succ_cons, ih i (by simpa using hi), Nat.add_assoc]
  rw [e, BitVec.ofNat_add, BitVec.add_comm]

section
variable {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64}
  {abs ibs obs : List (BitVec 64)} {N : Live} {Q2 : List (BitVec 32)}
  {U : List (BitVec 64 × Nat)} {pc : BitVec 64} {W0 W : Bool → State}

theorem vos_iol (hz : VEnv k H E C env p s Y kind vs j)
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W0 W) (b : Bool) {i : Nat}
    (hi : i < ios.length) :
    (W b).mem.read64 (iol + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ios[i] ∧
      RwN (W b).mem (iol + BitVec.ofNat 64 (8 * i)) 8 := by
  have hr := lr_of_vr (hW.va.r b)
  rw [List.append_assoc] at hr
  exact ih_arr hz hr hi (fun a ha => vos_lx hz hW b a (inLive_app_l (inLive_app_l ha))) (hW0.loc b).arrI

theorem vos_nio (hz : VEnv k H E C env p s Y kind vs j)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W0 W) : 8 * ios.length ≤ 2 ^ 48 := by
  have hr := lr_of_vr (hW.va.r false)
  rw [List.append_assoc] at hr
  exact nios_bnd hz hr

theorem vos_x23 (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W0 W) (b : Bool) :
    (W b).regs.read 23#5 = BitVec.ofNat 64 ios.length := (hW.x23 b).trans (hW0.x23 b)

end

theorem ofNat_eq0 {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n = 0#64) ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    simpa using this
  · rintro rfl; rfl

theorem vsum_iter (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W0 W : Bool → State}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    {i : Nat} (hi : i < ios.length)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2490)) W0 W)
    (h8 : ∀ b, (W b).regs.read 8#5 = iol + BitVec.ofNat 64 (8 * i))
    (h9 : ∀ b, (W b).regs.read 9#5 = BitVec.ofNat 64 (ios.length - i))
    (h19 : ∀ b, (W b).regs.read 19#5 = BitVec.ofNat 64 (ios.take i).sum)
    (hdone : ∀ V, VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x24a8)) W0 V →
      (∀ b, (V b).regs.read 19#5 = BitVec.ofNat 64 ios.sum) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s))
    (hnext : ∀ V, i + 1 < ios.length →
      VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2490)) W0 V →
      (∀ b, (V b).regs.read 8#5 = iol + BitVec.ofNat 64 (8 * (i + 1))) →
      (∀ b, (V b).regs.read 9#5 = BitVec.ofNat 64 (ios.length - (i + 1))) →
      (∀ b, (V b).regs.read 19#5 = BitVec.ofNat 64 (ios.take (i + 1)).sum) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn48 := vos_nio hz hW
  -- ldr x10, [x8], #8
  refine vLp hz htl 0x2490 10#5 8#5 8#64 (iol + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 ios[i]) rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x2490 (by decide) (by decide)) rfl rfl (by decide) (by decide)
    hW.va h8 (fun b => canRead_rw (vos_iol hz hW0 hW b hi).2) (fun b => (vos_iol hz hW0 hW b hi).1)
    fun V1 hV1 r1 m1 => ?_
  have hO1 := vos_r hW hV1 m1 fun b q hq => by
    rw [r1 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide),
      rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  have x9 : ∀ b, (V1 b).regs.read 9#5 = BitVec.ofNat 64 (ios.length - i) := fun b => by
    rw [r1 b, rwn _ _ (by decide), rwn _ _ (by decide), h9 b]
  -- subs x9, x9, #1
  refine vR hz htl 0x2494 (.addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 1#12 false)
    (fun b => (V1 b).regs.write 9#5 (BitVec.ofNat 64 (ios.length - i) - 1#64))
    (BitVec.ofNat 64 (0x1001000 + (0x2494 + 4))) (fun _ => fsub1 (BitVec.ofNat 64 (ios.length - i)))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2494 (by decide) (by decide))
    hV1 (fun b => by rw [exec_subs1 _ _ rfl, x9 b, hV1.pc b]; rfl)
    (pubR (R := fun b => (V1 b).regs) (fun q hq => hV1.xi.low.1 q hq) 9#5 _) (fun _ => rfl)
    (fun b => by rw [rwn _ _ (by decide)]) fun V2 hV2 r2 m2 p2 => ?_
  have hO2 := vos_r hO1 hV2 m2 fun b q hq => by
    rw [r2 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  have x10 : ∀ b, (V2 b).regs.read 10#5 = BitVec.ofNat 64 ios[i] := fun b => by
    rw [r2 b, rwn _ _ (by decide), r1 b, rws]
  have x19 : ∀ b, (V2 b).regs.read 19#5 = BitVec.ofNat 64 (ios.take i).sum := fun b => by
    rw [r2 b, rwn _ _ (by decide), r1 b, rwn _ _ (by decide), rwn _ _ (by decide), h19 b]
  -- add x19, x10, x19
  refine vR hz htl 0x2498 (.addSubShift .W64 .ADD (.gpr 19#5) (.gpr 10#5) (.gpr 19#5) .LSL 0)
    (fun b => (V2 b).regs.write 19#5 (BitVec.ofNat 64 (ios.take (i + 1)).sum))
    (BitVec.ofNat 64 (0x1001000 + (0x2498 + 4))) (fun b => (V2 b).pstate)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2498 (by decide) (by decide))
    hV2 (fun b => by rw [exec_addr _ _ _ _ rfl rfl rfl, x10 b, x19 b, ofNat_sum_succ _ _ hi, hV2.pc b, pc4])
    (pubR (R := fun b => (V2 b).regs) (fun q hq => hV2.xi.low.1 q hq) 19#5 _) (fun hf => hV2.xi.low.2.2.2.1 hf)
    (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 p3 => ?_
  have hO3 := vos_r hO2 hV3 m3 fun b q hq => by
    rw [r3 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  have e9 : BitVec.ofNat 64 (ios.length - i) - 1#64 = BitVec.ofNat 64 (ios.length - (i + 1)) := by
    rw [ofNat_pred _ (by omega)]; congr 1
  have hz1 : ConditionHolds .NE (fsub1 (BitVec.ofNat 64 (ios.length - i))) = decide (i + 1 ≠ ios.length) := by
    show (!(fsub1 _).z) = _
    rw [fsub1_z, e9]
    by_cases hh : i + 1 = ios.length
    · rw [show ios.length - (i + 1) = 0 by omega]; simp [hh]
    · have : BitVec.ofNat 64 (ios.length - (i + 1)) ≠ 0#64 := fun h0 =>
        hh (by have := (ofNat_eq0 (n := ios.length - (i + 1)) (by omega)).1 h0; omega)
      simp [hh, this]
  have p3' : ∀ b, (V3 b).pstate = fsub1 (BitVec.ofNat 64 (ios.length - i)) := fun b => by rw [p3 b, p2 b]
  by_cases hend : i + 1 = ios.length
  · refine vR hz htl 0x249c (.bCond .NE 0xfffffffffffffff4#64) (fun b => (V3 b).regs)
      (BitVec.ofNat 64 (0x1001000 + (0x249c + 4))) (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x249c (by decide) (by decide)) hV3
      (fun b => by rw [exec_bcond', p3' b, hz1, decide_eq_false (by omega), hV3.pc b, pc4]; rfl)
      (fun q hq => hV3.xi.low.1 q hq) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V4 hV4 r4 m4 _ => ?_
    have hO4 := vos_r hO3 hV4 m4 fun b q _ => by rw [r4 b]
    -- b 24a8
    refine vR hz htl 0x24a0 (.b 8#64) (fun b => (V4 b).regs) (BitVec.ofNat 64 (0x1001000 + 0x24a8))
      (fun b => (V4 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x24a0 (by decide) (by decide)) hV4
      (fun b => by rw [Q786.exec_b, hV4.pc b]; rfl)
      (fun q hq => hV4.xi.low.1 q hq) (fun hf => hV4.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V5 hV5 r5 m5 _ => ?_
    refine hdone V5 (vos_r hO4 hV5 m5 fun b q _ => by rw [r5 b]) fun b => ?_
    rw [r5 b, r4 b, r3 b, rws, hend, List.take_length]
  · refine vR hz htl 0x249c (.bCond .NE 0xfffffffffffffff4#64) (fun b => (V3 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2490)) (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x249c (by decide) (by decide)) hV3
      (fun b => by rw [exec_bcond', p3' b, hz1, decide_eq_true hend, hV3.pc b]; rfl)
      (fun q hq => hV3.xi.low.1 q hq) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V4 hV4 r4 m4 _ => ?_
    refine hnext V4 (by omega) (vos_r hO3 hV4 m4 fun b q _ => by rw [r4 b]) (fun b => ?_) (fun b => ?_)
      (fun b => by rw [r4 b, r3 b, rws])
    · rw [r4 b, r3 b, rwn _ _ (by decide), r2 b, rwn _ _ (by decide), r1 b, rwn _ _ (by decide), rws,
        BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      congr 2
    · rw [r4 b, r3 b, rwn _ _ (by decide), r2 b, rws, e9]

theorem vsum_loop (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W0 : Bool → State}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    (hdone : ∀ V, VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x24a8)) W0 V →
      (∀ b, (V b).regs.read 19#5 = BitVec.ofNat 64 ios.sum) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    ∀ r i (W : Bool → State), ios.length - i = r + 1 →
      VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2490)) W0 W →
      (∀ b, (W b).regs.read 8#5 = iol + BitVec.ofNat 64 (8 * i)) →
      (∀ b, (W b).regs.read 9#5 = BitVec.ofNat 64 (ios.length - i)) →
      (∀ b, (W b).regs.read 19#5 = BitVec.ofNat 64 (ios.take i).sum) →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  intro r
  induction r with
  | zero =>
    intro i W hr hW h8 h9 h19
    exact vsum_iter hz hW0 (by omega) hW h8 h9 h19 hdone fun V h => absurd h (by omega)
  | succ r ih =>
    intro i W hr hW h8 h9 h19
    exact vsum_iter hz hW0 (by omega) hW h8 h9 h19 hdone fun V _ hV a1 a2 a3 =>
      ih (i + 1) V (by omega) hV a1 a2 a3

/-- **The total of the io lengths** (`sealv`/`openvd`): no ios → `0x1003514`; else `0x10034a8` with
`x19 = Σ ios`. -/
theorem vo_sum (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W0 W : Bool → State}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2480)) W0 W)
    (h0 : ∀ V, VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2514)) W0 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s))
    (h : ∀ V, VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x24a8)) W0 V →
      (∀ b, (V b).regs.read 19#5 = BitVec.ofNat 64 ios.sum) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn48 := vos_nio hz hW
  have hV0 := hW.va
  have x23 := vos_x23 hW0 hW
  by_cases hn : ios.length = 0
  · refine vR hz htl 0x2480 (.cbz .W64 false (.gpr 23#5) 0x94#64) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2514)) (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (Q850.Seal.nl_29 0x2480 (by decide) (by decide)) hV0
      (fun b => by rw [exec_cbz64 _ _ _ rfl, x23 b, hn, if_pos rfl, hV0.pc b]; rfl)
      (fun q hq => hV0.xi.low.1 q hq) (fun hf => hV0.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V1 hV1 r1 m1 _ => ?_
    exact h0 V1 (vos_r hW hV1 m1 fun b q _ => by rw [r1 b])
  refine vR hz htl 0x2480 (.cbz .W64 false (.gpr 23#5) 0x94#64) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2480 + 4))) (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (Q850.Seal.nl_29 0x2480 (by decide) (by decide)) hV0
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl, x23 b, if_neg (fun e => hn ((ofNat_eq0 (by omega)).1 e)), hV0.pc b, pc4])
    (fun q hq => hV0.xi.low.1 q hq) (fun hf => hV0.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V1 hV1 r1 m1 _ => ?_
  have hO1 := vos_r hW hV1 m1 fun b q _ => by rw [r1 b]
  -- ldur x8, [x29, #-0x28]
  refine vL hz htl 0x2484 .W64 .X64 8#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64)
    (vq p + BitVec.ofNat 64 0x68) iol rfl (by decide) (by decide) (Q850.Seal.nl_29 0x2484 (by decide) (by decide))
    rfl (by decide) hV1 (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV1.x29 b) b 0x68 _ (by decide))
    (fun b => canRead_rw fun i hi => vfrw hz hV1 b 0x68 (by decide) i (by
      have : MemWidth.X64.bytes = 8 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [vos_fr64 hz hO1 b 0x68 (by decide)]; exact (hW0.loc b).m68)
    fun V2 hV2 r2 m2 => ?_
  have hO2 := vos_r hO1 hV2 m2 fun b q hq => by
    rw [r2 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- mov x19, xzr
  refine vR hz htl 0x2488 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr .xzr .LSL 0)
    (fun b => (V2 b).regs.write 19#5 0#64) (BitVec.ofNat 64 (0x1001000 + (0x2488 + 4)))
    (fun b => (V2 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2488 (by decide) (by decide)) hV2
    (fun b => by rw [exec_movxzr _ _ rfl, hV2.pc b, pc4])
    (pubR (R := fun b => (V2 b).regs) (fun q hq => hV2.xi.low.1 q hq) 19#5 _)
    (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 _ => ?_
  have hO3 := vos_r hO2 hV3 m3 fun b q hq => by
    rw [r3 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- mov x9, x23
  refine vR hz htl 0x248c (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 23#5) .LSL 0)
    (fun b => (V3 b).regs.write 9#5 (BitVec.ofNat 64 ios.length)) (BitVec.ofNat 64 (0x1001000 + (0x248c + 4)))
    (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x248c (by decide) (by decide)) hV3
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, r3 b, rwn _ _ (by decide), r2 b, rwn _ _ (by decide), r1 b, x23 b, hV3.pc b,
        pc4])
    (pubR (R := fun b => (V3 b).regs) (fun q hq => hV3.xi.low.1 q hq) 9#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V4 hV4 r4 m4 _ => ?_
  have hO4 := vos_r hO3 hV4 m4 fun b q hq => by
    rw [r4 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  refine vsum_loop hz hW0 h (ios.length - 1) 0 V4 (by omega) hO4 (fun b => ?_) (fun b => ?_) (fun b => ?_)
  · rw [r4 b, rwn _ _ (by decide), r3 b, rwn _ _ (by decide), r2 b, rws]; simp
  · rw [r4 b, rws]; rfl
  · rw [r4 b, rwn _ _ (by decide), r3 b, rws]; rfl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO9
/-!
# q850 Task B (VecO9): the per-iovec output writes (`0x10034a8`-`0x1003510`, `vo_iov`)

```
24a8 cbz  x23, 2514           ; 24ac cbz x19, 2514
24b0 ldur x22, [x29, #-0x28]  ; iol
24b4 mov  x21, xzr            ; 24b8 mov w27, #24
24bc madd x8, x21, x27, xzr   ; 24c0 ldr x9, [x22, x21, lsl #3]   (ios[i])
24c4 cmp  x9, x19             ; 24c8 csel x28, x9, x19, cc        (min)
24cc ldr  x9, [sp, #0x48]     ; 24d0 mov x26, x28                 ; 24d4 ldr x24, [x9, x8]   (out[i])
24d8 write_all loop (x24 cursor, x26 left), exit cbz x26 -> 2500
2500 add  x21, x21, #1        ; 2504 cmp x21, x23 ; 2508 b.cs 2514
250c sub  x19, x19, x28       ; 2510 cbnz x19, 24bc
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem exec_maddz (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr m) .xzr) s
      = { s with regs := s.regs.write d ((s.regs.read n) * (s.regs.read m)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execDataProc3, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC, hd, hn, hm]

theorem exec_cbnzz (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

theorem ofNat_subm {a c : Nat} (ha : a < 2 ^ 64) (hc : c ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 c = BitVec.ofNat 64 (a - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - c < 2 ^ 64)]
  omega

theorem csel_min {x r : Nat} (hx : x < 2 ^ 64) (hr : r < 2 ^ 64) :
    (if ConditionHolds .CC (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 r)) = true then BitVec.ofNat 64 x
      else BitVec.ofNat 64 r) = BitVec.ofNat 64 (min x r) := by
  show (if (!(cmp64 _ _).c) = true then _ else _) = _
  rw [Q796.cmp64_c', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hx]
  by_cases h : r ≤ x
  · simp [h, Nat.min_eq_right h]
  · simp [h, Nat.min_eq_left (show x ≤ r by omega)]

theorem cs_ge {a n : Nat} (ha : a < 2 ^ 64) (hn : n < 2 ^ 64) :
    ConditionHolds .CS (cmp64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 n)) = decide (n ≤ a) := by
  show (cmp64 _ _).c = _
  rw [Q796.cmp64_c', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hn]

theorem wcV3 : Q850.Seal.WLCode 0x24d8 24#5 26#5 0x28#64 0xb8d4#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- The output block of io entry `i` is one of the body's blocks. -/
theorem obs_mem {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64}
    {abs ibs obs : List (BitVec 64)} {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)}
    {pc : BitVec 64} {W0 : Bool → State}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 pc W0) {i : Nat}
    (hi : i < ios.length) (hio : i < obs.length) :
    (obs[i]'hio, ios[i]) ∈ U := by
  have hl := hW0.loc false
  rw [hW0.hU]
  refine List.mem_append_left _ ?_
  cases hip : ip
  · exact (mem_uSec_in hl.libs hl.lobs hi).2 rfl
  · have e := hl.oip hip
    subst e
    exact (mem_uSec_in hl.libs hl.lobs hi).1

theorem viov_iter (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W0 W : Bool → State}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    {i rem : Nat} (hi : i < ios.length) (hr0 : 0 < rem) (hr64 : rem < 2 ^ 64)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x24bc)) W0 W)
    (h19 : ∀ b, (W b).regs.read 19#5 = BitVec.ofNat 64 rem)
    (h21 : ∀ b, (W b).regs.read 21#5 = BitVec.ofNat 64 i)
    (h22 : ∀ b, (W b).regs.read 22#5 = iol)
    (h27 : ∀ b, (W b).regs.read 27#5 = BitVec.ofNat 64 24)
    (hdone : ∀ V, VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2514)) W0 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s))
    (hnext : ∀ V, i + 1 < ios.length → 0 < rem - min ios[i] rem →
      VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x24bc)) W0 V →
      (∀ b, (V b).regs.read 19#5 = BitVec.ofNat 64 (rem - min ios[i] rem)) →
      (∀ b, (V b).regs.read 21#5 = BitVec.ofNat 64 (i + 1)) →
      (∀ b, (V b).regs.read 22#5 = iol) →
      (∀ b, (V b).regs.read 27#5 = BitVec.ofNat 64 24) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn48 := vos_nio hz hW
  have hl0 := hW0.loc false
  have hio : i < obs.length := by rw [hl0.lobs]; exact hi
  have hmO := obs_mem hW0 hi hio
  have hbo := Q850.Seal.blk_bnd0 (ur_in2 hz (lr_of_vr (hW.va.r false)) hmO).1
  simp only at hbo
  have hmI : (ia, 24 * ios.length) ∈ U := by rw [hW0.hU]; simp [uSec]
  let m := min ios[i] rem
  have hm1 : m ≤ ios[i] := Nat.min_le_left _ _
  have hm2 : m ≤ rem := Nat.min_le_right _ _
  -- madd x8, x21, x27, xzr
  refine vR hz htl 0x24bc (.dataProc3 .W64 .MADD (.gpr 8#5) (.gpr 21#5) (.gpr 27#5) .xzr)
    (fun b => (W b).regs.write 8#5 (BitVec.ofNat 64 (24 * i))) (BitVec.ofNat 64 (0x1001000 + (0x24bc + 4)))
    (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x24bc (by decide) (by decide)) hW.va
    (fun b => by rw [exec_maddz _ _ _ _ rfl rfl rfl, h21 b, h27 b, mul24, hW.va.pc b, pc4])
    (pubR (R := fun b => (W b).regs) (fun q hq => hW.va.xi.low.1 q hq) 8#5 _)
    (fun hf => hW.va.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V1 hV1 r1 m1 _ => ?_
  have hO1 := vos_r hW hV1 m1 fun b q hq => by
    rw [r1 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- ldr x9, [x22, x21, lsl #3]
  refine vL hz htl 0x24c0 .W64 .X64 9#5 (.RegOffset (.gpr 22#5) (.gpr 21#5) .UXTX 3)
    (iol + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 ios[i]) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x24c0 (by decide) (by decide)) rfl (by decide) hV1
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, extendVal]
      rw [if_neg (by decide), if_neg (by decide), r1 b, rwn _ _ (by decide), rwn _ _ (by decide), h22 b, h21 b,
        shl3 _ (by omega)])
    (fun b => canRead_rw (vos_iol hz hW0 hO1 b hi).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (vos_iol hz hW0 hO1 b hi).1)
    fun V2 hV2 r2 m2 => ?_
  have hO2 := vos_r hO1 hV2 m2 fun b q hq => by
    rw [r2 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- cmp x9, x19
  refine vR hz htl 0x24c4 (.addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 19#5) .LSL 0) (fun b => (V2 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x24c4 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 ios[i]) (BitVec.ofNat 64 rem)) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (Q850.Seal.nl_29 0x24c4 (by decide) (by decide)) hV2
    (fun b => by
      rw [Q786.exec_cmpx _ _ _ rfl rfl, r2 b, rws, rwn _ _ (by decide), r1 b, rwn _ _ (by decide), h19 b,
        hV2.pc b, pc4])
    (fun q hq => hV2.xi.low.1 q hq) (fun _ => rfl) (fun _ => rfl) fun V3 hV3 r3 m3 p3 => ?_
  have hO3 := vos_r hO2 hV3 m3 fun b q _ => by rw [r3 b]
  -- csel x28, x9, x19, cc
  refine vR hz htl 0x24c8 (.condSelect .W64 .CSEL (.gpr 28#5) (.gpr 9#5) (.gpr 19#5) .CC)
    (fun b => (V3 b).regs.write 28#5 (BitVec.ofNat 64 m)) (BitVec.ofNat 64 (0x1001000 + (0x24c8 + 4)))
    (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x24c8 (by decide) (by decide)) hV3
    (fun b => by
      rw [exec_csel _ _ _ _ _ rfl rfl rfl, p3 b, r3 b, r2 b, rws, rwn _ _ (by decide), r1 b, rwn _ _ (by decide),
        h19 b, csel_min (by omega) hr64, hV3.pc b, pc4])
    (pubR (R := fun b => (V3 b).regs) (fun q hq => hV3.xi.low.1 q hq) 28#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V4 hV4 r4 m4 _ => ?_
  have hO4 := vos_r hO3 hV4 m4 fun b q hq => by
    rw [r4 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- ldr x9, [sp, #0x48]
  refine vL hz htl 0x24cc .W64 .X64 9#5 (.Offset .sp 0x48#64) (vq p + BitVec.ofNat 64 0x48) ia rfl (by decide)
    (by decide) (Q850.Seal.nl_29 0x24cc (by decide) (by decide)) rfl (by decide) hV4
    (fun b => vspal hz (fun b => (hV4.r b).sp) b _) (fun b => vspea (fun b => (hV4.r b).sp) b 0x48)
    (fun b => canRead_rw fun q hq => vfrw hz hV4 b 0x48 (by decide) q (by
      have : MemWidth.X64.bytes = 8 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [vos_fr64 hz hO4 b 0x48 (by decide)]; exact (hW0.loc b).m48)
    fun V5 hV5 r5 m5 => ?_
  have hO5 := vos_r hO4 hV5 m5 fun b q hq => by
    rw [r5 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- mov x26, x28
  refine vR hz htl 0x24d0 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr (.gpr 28#5) .LSL 0)
    (fun b => (V5 b).regs.write 26#5 (BitVec.ofNat 64 m)) (BitVec.ofNat 64 (0x1001000 + (0x24d0 + 4)))
    (fun b => (V5 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x24d0 (by decide) (by decide)) hV5
    (fun b => by rw [exec_movx _ _ _ rfl rfl, r5 b, rwn _ _ (by decide), r4 b, rws, hV5.pc b, pc4])
    (pubR (R := fun b => (V5 b).regs) (fun q hq => hV5.xi.low.1 q hq) 26#5 _)
    (fun hf => hV5.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V6 hV6 r6 m6 _ => ?_
  have hO6 := vos_r hO5 hV6 m6 fun b q hq => by
    rw [r6 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- ldr x24, [x9, x8]
  have hx9 : ∀ b, (V6 b).regs.read 9#5 = ia := fun b => by rw [r6 b, rwn _ _ (by decide), r5 b, rws]
  have hx8 : ∀ b, (V6 b).regs.read 8#5 = BitVec.ofNat 64 (24 * i) := fun b => by
    rw [r6 b, rwn _ _ (by decide), r5 b, rwn _ _ (by decide), r4 b, rwn _ _ (by decide), r3 b, r2 b,
      rwn _ _ (by decide), r1 b, rws]
  refine vL hz htl 0x24d4 .W64 .X64 24#5 (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 0)
    (ia + BitVec.ofNat 64 (24 * i)) (obs[i]'hio) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x24d4 (by decide) (by decide)) rfl (by decide) hV6
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, extendVal, CpuState.readReg64,
        show ((8#5 : BitVec 5) == 31#5) = false from rfl, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [hx9 b, hx8 b]; simp)
    (fun b => vos_cr hz hO6 b hmI (24 * i) 8 (by simp only; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      exact (vos_u64 hz hO6 b hmI (24 * i) (by simp only; omega)).trans ((hW0.loc b).iEnt i hi).1)
    fun V7 hV7 r7 m7 => ?_
  have hO7 := vos_r hO6 hV7 m7 fun b q hq => by
    rw [r7 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  have hR7 : ∀ b, (V7 b).regs = ((((((W b).regs.write 8#5 (BitVec.ofNat 64 (24 * i))).write 9#5
      (BitVec.ofNat 64 ios[i])).write 28#5 (BitVec.ofNat 64 m)).write 9#5 ia).write 26#5
      (BitVec.ofNat 64 m)).write 24#5 (obs[i]'hio) := fun b => by
    rw [r7 b, r6 b, r5 b, r4 b, r3 b, r2 b, r1 b]
  -- the write loop
  have hvu : ∀ a, InRange (obs[i]'hio) m a → InLive (lsts adl iol ads ios ++ oBlks U ++ N) a := fun a ha =>
    vos_u hz hO7 false hmO a (by unfold InRange at ha ⊢; simp only; omega)
  refine vat_wr hz (vo_cl p U) vo_scr htl wcV3 ⟨by decide, by decide⟩ (vo_hO' hz) (n := m) (u := obs[i]'hio)
    (by omega) (fun a ha => Or.inr (hvu a ha))
    (fun a ha => (nscr hz (lr_of_vr (hO7.va.r false)) (hvu a ha)).1)
    (vat_pc hV7 (pc' := BitVec.ofNat 64 (0x1001000 + 0x24d8)) (by decide))
    (fun b => by rw [hR7 b, rws]) (fun b => by rw [hR7 b, rwn _ _ (by decide), rws]) fun V8 hV8 hk => ?_
  have k8 : ∀ b (q : BitVec 5), 19 ≤ q.toNat → q.toNat ≤ 29 → q ≠ 24#5 → q ≠ 26#5 →
      (V8 b).regs.read q = (V7 b).regs.read q := fun b q h1 h2 h3 h4 => (hk b).1 q h1 h2 h3 h4
  have hO8 := vos_next hO7 (vat_pc hV8 (pc' := BitVec.ofNat 64 (0x1001000 + 0x2500)) (by decide))
    (fun b a h1 _ => (hk b).2.1 a h1) (fun b => k8 b _ (by decide) (by decide) (by decide) (by decide))
    (fun b => k8 b _ (by decide) (by decide) (by decide) (by decide))
    (fun b => k8 b _ (by decide) (by decide) (by decide) (by decide))
  have x21 : ∀ b, (V8 b).regs.read 21#5 = BitVec.ofNat 64 i := fun b => by
    rw [k8 b _ (by decide) (by decide) (by decide) (by decide), hR7 b]
    simp only [rwn _ _ (show (21#5 : BitVec 5) ≠ 24#5 by decide), rwn _ _ (show (21#5 : BitVec 5) ≠ 26#5 by decide),
      rwn _ _ (show (21#5 : BitVec 5) ≠ 9#5 by decide), rwn _ _ (show (21#5 : BitVec 5) ≠ 28#5 by decide),
      rwn _ _ (show (21#5 : BitVec 5) ≠ 8#5 by decide), h21 b]
  have x19 : ∀ b, (V8 b).regs.read 19#5 = BitVec.ofNat 64 rem := fun b => by
    rw [k8 b _ (by decide) (by decide) (by decide) (by decide), hR7 b]
    simp only [rwn _ _ (show (19#5 : BitVec 5) ≠ 24#5 by decide), rwn _ _ (show (19#5 : BitVec 5) ≠ 26#5 by decide),
      rwn _ _ (show (19#5 : BitVec 5) ≠ 9#5 by decide), rwn _ _ (show (19#5 : BitVec 5) ≠ 28#5 by decide),
      rwn _ _ (show (19#5 : BitVec 5) ≠ 8#5 by decide), h19 b]
  have x22 : ∀ b, (V8 b).regs.read 22#5 = iol := fun b => by
    rw [k8 b _ (by decide) (by decide) (by decide) (by decide), hR7 b]
    simp only [rwn _ _ (show (22#5 : BitVec 5) ≠ 24#5 by decide), rwn _ _ (show (22#5 : BitVec 5) ≠ 26#5 by decide),
      rwn _ _ (show (22#5 : BitVec 5) ≠ 9#5 by decide), rwn _ _ (show (22#5 : BitVec 5) ≠ 28#5 by decide),
      rwn _ _ (show (22#5 : BitVec 5) ≠ 8#5 by decide), h22 b]
  have x27 : ∀ b, (V8 b).regs.read 27#5 = BitVec.ofNat 64 24 := fun b => by
    rw [k8 b _ (by decide) (by decide) (by decide) (by decide), hR7 b]
    simp only [rwn _ _ (show (27#5 : BitVec 5) ≠ 24#5 by decide), rwn _ _ (show (27#5 : BitVec 5) ≠ 26#5 by decide),
      rwn _ _ (show (27#5 : BitVec 5) ≠ 9#5 by decide), rwn _ _ (show (27#5 : BitVec 5) ≠ 28#5 by decide),
      rwn _ _ (show (27#5 : BitVec 5) ≠ 8#5 by decide), h27 b]
  have x28 : ∀ b, (V8 b).regs.read 28#5 = BitVec.ofNat 64 m := fun b => by
    rw [k8 b _ (by decide) (by decide) (by decide) (by decide), hR7 b]
    simp only [rwn _ _ (show (28#5 : BitVec 5) ≠ 24#5 by decide), rwn _ _ (show (28#5 : BitVec 5) ≠ 26#5 by decide),
      rwn _ _ (show (28#5 : BitVec 5) ≠ 9#5 by decide), rws]
  have hV8' := hO8.va
  -- add x21, x21, #1
  refine vR hz htl 0x2500 (.addSubImm .W64 .ADD (.gpr 21#5) (.gpr 21#5) 1#12 false)
    (fun b => (V8 b).regs.write 21#5 (BitVec.ofNat 64 (i + 1))) (BitVec.ofNat 64 (0x1001000 + (0x2500 + 4)))
    (fun b => (V8 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2500 (by decide) (by decide)) hV8'
    (fun b => by rw [exec_addi _ _ _ _ rfl rfl, x21 b, ofNat_succ12, hV8'.pc b, pc4])
    (pubR (R := fun b => (V8 b).regs) (fun q hq => hV8'.xi.low.1 q hq) 21#5 _)
    (fun hf => hV8'.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V9 hV9 r9 m9 _ => ?_
  have hO9 := vos_r hO8 hV9 m9 fun b q hq => by
    rw [r9 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- cmp x21, x23
  refine vR hz htl 0x2504 (.addSubShift .W64 .SUBS .xzr (.gpr 21#5) (.gpr 23#5) .LSL 0) (fun b => (V9 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2504 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 ios.length)) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2504 (by decide) (by decide)) hV9
    (fun b => by
      rw [Q786.exec_cmpx _ _ _ rfl rfl, r9 b, rws, rwn _ _ (by decide), vos_x23 hW0 hO8 b, hV9.pc b, pc4])
    (fun q hq => hV9.xi.low.1 q hq) (fun _ => rfl) (fun _ => rfl) fun V10 hV10 r10 m10 p10 => ?_
  have hO10 := vos_r hO9 hV10 m10 fun b q _ => by rw [r10 b]
  have hcs := cs_ge (a := i + 1) (n := ios.length) (by omega) (by omega)
  by_cases hend : ios.length ≤ i + 1
  · refine vR hz htl 0x2508 (.bCond .CS 0xc#64) (fun b => (V10 b).regs) (BitVec.ofNat 64 (0x1001000 + 0x2514))
      (fun b => (V10 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x2508 (by decide) (by decide)) hV10
      (fun b => by rw [exec_bcond', p10 b, hcs, decide_eq_true hend, hV10.pc b]; rfl)
      (fun q hq => hV10.xi.low.1 q hq) (fun hf => hV10.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V11 hV11 r11 m11 _ => ?_
    exact hdone V11 (vos_r hO10 hV11 m11 fun b q _ => by rw [r11 b])
  refine vR hz htl 0x2508 (.bCond .CS 0xc#64) (fun b => (V10 b).regs) (BitVec.ofNat 64 (0x1001000 + (0x2508 + 4)))
    (fun b => (V10 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2508 (by decide) (by decide)) hV10
    (fun b => by rw [exec_bcond', p10 b, hcs, decide_eq_false hend, hV10.pc b]; rfl)
    (fun q hq => hV10.xi.low.1 q hq) (fun hf => hV10.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V11 hV11 r11 m11 _ => ?_
  have hO11 := vos_r hO10 hV11 m11 fun b q _ => by rw [r11 b]
  -- sub x19, x19, x28
  refine vR hz htl 0x250c (.addSubShift .W64 .SUB (.gpr 19#5) (.gpr 19#5) (.gpr 28#5) .LSL 0)
    (fun b => (V11 b).regs.write 19#5 (BitVec.ofNat 64 (rem - m))) (BitVec.ofNat 64 (0x1001000 + (0x250c + 4)))
    (fun b => (V11 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x250c (by decide) (by decide)) hV11
    (fun b => by
      rw [exec_subr _ _ _ _ rfl rfl rfl, r11 b, r10 b, r9 b, rwn _ _ (by decide), rwn _ _ (by decide), x19 b, x28 b,
        ofNat_subm hr64 hm2, hV11.pc b, pc4])
    (pubR (R := fun b => (V11 b).regs) (fun q hq => hV11.xi.low.1 q hq) 19#5 _)
    (fun hf => hV11.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V12 hV12 r12 m12 _ => ?_
  have hO12 := vos_r hO11 hV12 m12 fun b q hq => by
    rw [r12 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- cbnz x19, 24bc
  by_cases hz0 : rem - m = 0
  · refine vR hz htl 0x2510 (.cbz .W64 true (.gpr 19#5) 0xffffffffffffffac#64) (fun b => (V12 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2514)) (fun b => (V12 b).pstate) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (Q850.Seal.nl_29 0x2510 (by decide) (by decide)) hV12
      (fun b => by rw [exec_cbnzz _ _ _ rfl (by rw [r12 b, rws, hz0]), hV12.pc b, pc4])
      (fun q hq => hV12.xi.low.1 q hq) (fun hf => hV12.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V13 hV13 r13 m13 _ => ?_
    exact hdone V13 (vos_r hO12 hV13 m13 fun b q _ => by rw [r13 b])
  refine vR hz htl 0x2510 (.cbz .W64 true (.gpr 19#5) 0xffffffffffffffac#64) (fun b => (V12 b).regs)
    (BitVec.ofNat 64 (0x1001000 + 0x24bc)) (fun b => (V12 b).pstate) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (Q850.Seal.nl_29 0x2510 (by decide) (by decide)) hV12
    (fun b => by
      rw [exec_cbnzx _ _ _ rfl (by rw [r12 b, rws]; exact fun e => hz0 ((ofNat_eq0 (by omega)).1 e)), hV12.pc b]
      rfl)
    (fun q hq => hV12.xi.low.1 q hq) (fun hf => hV12.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V13 hV13 r13 m13 _ => ?_
  refine hnext V13 (by omega) (by omega) (vos_r hO12 hV13 m13 fun b q _ => by rw [r13 b])
    (fun b => by rw [r13 b, r12 b, rws]) (fun b => ?_) (fun b => ?_) (fun b => ?_)
  · rw [r13 b, r12 b, rwn _ _ (by decide), r11 b, r10 b, r9 b, rws]
  · rw [r13 b, r12 b, rwn _ _ (by decide), r11 b, r10 b, r9 b, rwn _ _ (by decide), x22 b]
  · rw [r13 b, r12 b, rwn _ _ (by decide), r11 b, r10 b, r9 b, rwn _ _ (by decide), x27 b]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO10
/-!
# q850 Task B (VecO10): the per-iovec loop (`viov_loop`) and its entry (`0x10034a8`-`0x10034b8`, `vo_iov`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem viov_loop (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W0 : Bool → State}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    (hdone : ∀ V, VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2514)) W0 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    ∀ r i rem (W : Bool → State), ios.length - i = r + 1 → 0 < rem → rem < 2 ^ 64 →
      VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x24bc)) W0 W →
      (∀ b, (W b).regs.read 19#5 = BitVec.ofNat 64 rem) →
      (∀ b, (W b).regs.read 21#5 = BitVec.ofNat 64 i) →
      (∀ b, (W b).regs.read 22#5 = iol) →
      (∀ b, (W b).regs.read 27#5 = BitVec.ofNat 64 24) →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  intro r
  induction r with
  | zero =>
    intro i rem W hr h0 h64 hW a19 a21 a22 a27
    exact viov_iter hz hW0 (by omega) h0 h64 hW a19 a21 a22 a27 hdone fun V h => absurd h (by omega)
  | succ r ih =>
    intro i rem W hr h0 h64 hW a19 a21 a22 a27
    exact viov_iter hz hW0 (by omega) h0 h64 hW a19 a21 a22 a27 hdone fun V _ hpos hV b19 b21 b22 b27 =>
      ih (i + 1) _ V (by omega) hpos (by omega) hV b19 b21 b22 b27

/-- **The per-iovec writes** from `0x10034a8` (`x19` = the bytes to write, public) to `0x1003514`. -/
theorem vo_iov (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W0 W : Bool → State} {v : BitVec 64}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x24a8)) W0 W)
    (h19 : ∀ b, (W b).regs.read 19#5 = v)
    (hdone : ∀ V, VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2514)) W0 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn48 := vos_nio hz hW
  have hV0 := hW.va
  have x23 := vos_x23 hW0 hW
  -- cbz x23, 2514
  by_cases hn : ios.length = 0
  · refine vR hz htl 0x24a8 (.cbz .W64 false (.gpr 23#5) 0x6c#64) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2514)) (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (Q850.Seal.nl_29 0x24a8 (by decide) (by decide)) hV0
      (fun b => by rw [exec_cbz64 _ _ _ rfl, x23 b, hn, if_pos rfl, hV0.pc b]; rfl)
      (fun q hq => hV0.xi.low.1 q hq) (fun hf => hV0.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V1 hV1 r1 m1 _ => ?_
    exact hdone V1 (vos_r hW hV1 m1 fun b q _ => by rw [r1 b])
  refine vR hz htl 0x24a8 (.cbz .W64 false (.gpr 23#5) 0x6c#64) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x24a8 + 4))) (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (Q850.Seal.nl_29 0x24a8 (by decide) (by decide)) hV0
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl, x23 b, if_neg (fun e => hn ((ofNat_eq0 (by omega)).1 e)), hV0.pc b, pc4])
    (fun q hq => hV0.xi.low.1 q hq) (fun hf => hV0.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V1 hV1 r1 m1 _ => ?_
  have hO1 := vos_r hW hV1 m1 fun b q _ => by rw [r1 b]
  -- cbz x19, 2514
  by_cases hv : v = 0#64
  · refine vR hz htl 0x24ac (.cbz .W64 false (.gpr 19#5) 0x68#64) (fun b => (V1 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2514)) (fun b => (V1 b).pstate) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (Q850.Seal.nl_29 0x24ac (by decide) (by decide)) hV1
      (fun b => by rw [exec_cbz64 _ _ _ rfl, r1 b, h19 b, if_pos hv, hV1.pc b]; rfl)
      (fun q hq => hV1.xi.low.1 q hq) (fun hf => hV1.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V2 hV2 r2 m2 _ => ?_
    exact hdone V2 (vos_r hO1 hV2 m2 fun b q _ => by rw [r2 b])
  refine vR hz htl 0x24ac (.cbz .W64 false (.gpr 19#5) 0x68#64) (fun b => (V1 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x24ac + 4))) (fun b => (V1 b).pstate) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (Q850.Seal.nl_29 0x24ac (by decide) (by decide)) hV1
    (fun b => by rw [exec_cbz64 _ _ _ rfl, r1 b, h19 b, if_neg hv, hV1.pc b, pc4])
    (fun q hq => hV1.xi.low.1 q hq) (fun hf => hV1.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V2 hV2 r2 m2 _ => ?_
  have hO2 := vos_r hO1 hV2 m2 fun b q _ => by rw [r2 b]
  -- ldur x22, [x29, #-0x28]
  refine vL hz htl 0x24b0 .W64 .X64 22#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64)
    (vq p + BitVec.ofNat 64 0x68) iol rfl (by decide) (by decide) (Q850.Seal.nl_29 0x24b0 (by decide) (by decide))
    rfl (by decide) hV2 (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV2.x29 b) b 0x68 _ (by decide))
    (fun b => canRead_rw fun i hi => vfrw hz hV2 b 0x68 (by decide) i (by
      have : MemWidth.X64.bytes = 8 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [vos_fr64 hz hO2 b 0x68 (by decide)]; exact (hW0.loc b).m68)
    fun V3 hV3 r3 m3 => ?_
  have hO3 := vos_r hO2 hV3 m3 fun b q hq => by
    rw [r3 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- mov x21, xzr
  refine vR hz htl 0x24b4 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr .xzr .LSL 0)
    (fun b => (V3 b).regs.write 21#5 0#64) (BitVec.ofNat 64 (0x1001000 + (0x24b4 + 4)))
    (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x24b4 (by decide) (by decide)) hV3
    (fun b => by rw [exec_movxzr _ _ rfl, hV3.pc b, pc4])
    (pubR (R := fun b => (V3 b).regs) (fun q hq => hV3.xi.low.1 q hq) 21#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V4 hV4 r4 m4 _ => ?_
  have hO4 := vos_r hO3 hV4 m4 fun b q hq => by
    rw [r4 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- mov w27, #24
  refine vR hz htl 0x24b8 (.moveWide .W32 .MOVZ (.gpr 27#5) 0x18#16 0)
    (fun b => (V4 b).regs.write 27#5 ((0x18#16).zeroExtend 64)) (BitVec.ofNat 64 (0x1001000 + (0x24b8 + 4)))
    (fun b => (V4 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x24b8 (by decide) (by decide)) hV4
    (fun b => by rw [exec_movz32 _ _ _ rfl, hV4.pc b, pc4])
    (pubR (R := fun b => (V4 b).regs) (fun q hq => hV4.xi.low.1 q hq) 27#5 _)
    (fun hf => hV4.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V5 hV5 r5 m5 _ => ?_
  have hO5 := vos_r hO4 hV5 m5 fun b q hq => by
    rw [r5 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  have hv0 : 0 < v.toNat := by
    rcases Nat.eq_zero_or_pos v.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hv
    · exact h
  refine viov_loop hz hW0 hdone (ios.length - 1) 0 v.toNat V5 (by omega) hv0 v.isLt hO5
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
  · rw [r5 b, rwn _ _ (by decide), r4 b, rwn _ _ (by decide), r3 b, rwn _ _ (by decide), r2 b, r1 b, h19 b]
    apply BitVec.eq_of_toNat_eq; simp
  · rw [r5 b, rwn _ _ (by decide), r4 b, rws]
  · rw [r5 b, rwn _ _ (by decide), r4 b, rwn _ _ (by decide), r3 b, rws]
  · rw [r5 b, rws]; rfl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO11
/-!
# q850 Task B (VecO11): `sealv`'s tag (`0x1003514`-`0x1003518`, `0x10035a8`-`0x10035d4`, `vo_tag`) and
**`vr_outs_pf`**

```
2514 ldr  w8, [sp, #0x44]     ; kind
2518 cbz  w8, 25a8            ; sealv
251c …                        ; (the frees)
25a8 ldur x24, [x29, #-0x38]  ; out_tag_len
25ac mov  x26, x25            ; tag buffer
25b0 write_all loop (x26 cursor, x24 left), exit cbz x24 -> 251c
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem wcV4 : Q850.Seal.WLCode 0x25b0 26#5 24#5 0xffffffffffffff6c#64 0xb7fc#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem cbz_kindV (kind : Nat) (hk : kind ≤ 2) :
    ((((BitVec.ofNat 64 kind).truncate 32).zeroExtend 64 : BitVec 64) == 0#64) = decide (kind = 0) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide

/-- **`sealv`'s tag**: from `0x1003514` to `VC` at `0x100351c`. -/
theorem vo_tag (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W0 W : Bool → State}
    (hW0 : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W0)
    (hW : VOS H E C env p s Y kind vs ads ios adl iol N Q2 U (BitVec.ofNat 64 (0x1001000 + 0x2514)) W0 W)
    (hc : kind = 0 → ((W0 false).mem.read64 (vq p + BitVec.ofNat 64 0x58)).toNat ≤ vs.getD 2 0)
    (h : ∀ V, VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x100351c#64 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hk := hz.hF.kle
  have hV0 := hW.va
  -- ldr w8, [sp, #0x44]
  refine vL hz htl 0x2514 .W32 .W32 8#5 (.Offset .sp 0x44#64) (vq p + BitVec.ofNat 64 0x44)
    (BitVec.ofNat 64 kind) rfl (by decide) (by decide) (Q850.Seal.nl_29 0x2514 (by decide) (by decide)) rfl
    (by decide) hV0 (fun b => vspal hz (fun b => (hV0.r b).sp) b _) (fun b => vspea (fun b => (hV0.r b).sp) b 0x44)
    (fun b => canRead_rw fun i hi => vfrw hz hV0 b 0x44 (by decide) i (by
      have : MemWidth.W32.bytes = 4 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [show (0x44 : Nat) = 68 from rfl, hV0.kindm b]
      rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide)
    fun V1 hV1 r1 m1 => ?_
  have hO1 := vos_r hW hV1 m1 fun b q hq => by
    rw [r1 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  have hc8 : ∀ b, ((V1 b).readReg .W32 (.gpr 8#5) == 0#64) = decide (kind = 0) := fun b => by
    simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      show ((8#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false, r1 b, rws]
    exact cbz_kindV kind hk
  -- cbz w8, 25a8
  by_cases hk0' : kind ≠ 0
  · have hk0 := hk0'
    refine vR hz htl 0x2518 (.cbz .W32 false (.gpr 8#5) 0x90#64) (fun b => (V1 b).regs) 0x100351c#64
      (fun b => (V1 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x2518 (by decide) (by decide)) hV1
      (fun b => by rw [exec_cbz32, hc8 b, hV1.pc b, decide_eq_false hk0]; rfl)
      (fun i hi => hV1.xi.low.1 i hi) (fun hf => hV1.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V2 hV2 r2 m2 _ => h V2 (vc_of_vos hz hW0 (vos_r hO1 hV2 m2 fun b i _ => by rw [r2 b]))
  have hk0 : kind = 0 := by omega
  refine vR hz htl 0x2518 (.cbz .W32 false (.gpr 8#5) 0x90#64) (fun b => (V1 b).regs)
    (BitVec.ofNat 64 (0x1001000 + 0x25a8)) (fun b => (V1 b).pstate) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (Q850.Seal.nl_29 0x2518 (by decide) (by decide)) hV1
    (fun b => by rw [exec_cbz32, hc8 b, hV1.pc b, decide_eq_true hk0]; rfl)
    (fun i hi => hV1.xi.low.1 i hi) (fun hf => hV1.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V2 hV2 r2 m2 _ => ?_
  have hO2 := vos_r hO1 hV2 m2 fun b i _ => by rw [r2 b]
  let c : BitVec 64 := (W0 false).mem.read64 (vq p + BitVec.ofNat 64 0x58)
  -- ldur x24, [x29, #-0x38]
  refine vL hz htl 0x25a8 .W64 .X64 24#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64)
    (vq p + BitVec.ofNat 64 0x58) c rfl (by decide) (by decide) (Q850.Seal.nl_29 0x25a8 (by decide) (by decide))
    rfl (by decide) hV2 (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV2.x29 b) b 0x58 _ (by decide))
    (fun b => canRead_rw fun i hi => vfrw hz hV2 b 0x58 (by decide) i (by
      have : MemWidth.X64.bytes = 8 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [vos_fr64 hz hO2 b 0x58 (by decide)]; exact hW0.cl rfl b)
    fun V3 hV3 r3 m3 => ?_
  have hO3 := vos_r hO2 hV3 m3 fun b q hq => by
    rw [r3 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  have x25 : ∀ b, (V3 b).regs.read 25#5 = tb := fun b => (hO3.x25 b).trans (hW0.x25 b)
  -- mov x26, x25
  refine vR hz htl 0x25ac (.logicalShift .W64 .ORR (.gpr 26#5) .xzr (.gpr 25#5) .LSL 0)
    (fun b => (V3 b).regs.write 26#5 tb) (BitVec.ofNat 64 (0x1001000 + (0x25ac + 4)))
    (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x25ac (by decide) (by decide)) hV3
    (fun b => by rw [exec_movx _ _ _ rfl rfl, x25 b, hV3.pc b, pc4])
    (pubR (R := fun b => (V3 b).regs) (fun q hq => hV3.xi.low.1 q hq) 26#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V4 hV4 r4 m4 _ => ?_
  have hO4 := vos_r hO3 hV4 m4 fun b q hq => by
    rw [r4 b, rwn _ _ (by rcases hq with rfl | rfl | rfl <;> decide)]
  -- the write loop
  have hmT : (tb, vs.getD 2 0) ∈ U := by rw [hW0.hU]; simp [uTag, hk0]
  obtain ⟨-, hbt, -⟩ := Q850.Seal.blk_bnd0 (ur_in2 hz (lr_of_vr (hO4.va.r false)) hmT).1
  simp only at hbt
  have hcl : c.toNat ≤ vs.getD 2 0 := hc hk0
  have hvu : ∀ a, InRange tb c.toNat a → InLive (lsts adl iol ads ios ++ oBlks U ++ N) a := fun a ha =>
    vos_u hz hO4 false hmT a (by unfold InRange at ha ⊢; simp only; omega)
  refine vat_wr hz (vo_cl p U) vo_scr htl wcV4 ⟨by decide, by decide⟩ (vo_hO' hz) (n := c.toNat) (u := tb)
    (by omega) (fun a ha => Or.inr (hvu a ha))
    (fun a ha => (nscr hz (lr_of_vr (hO4.va.r false)) (hvu a ha)).1)
    (vat_pc hV4 (pc' := BitVec.ofNat 64 (0x1001000 + 0x25b0)) (by decide))
    (fun b => by rw [r4 b, rws])
    (fun b => by
      rw [r4 b, rwn _ _ (by decide), r3 b, rws]
      apply BitVec.eq_of_toNat_eq; simp) fun V5 hV5 hk5 => ?_
  have k5 : ∀ b (q : BitVec 5), 19 ≤ q.toNat → q.toNat ≤ 29 → q ≠ 26#5 → q ≠ 24#5 →
      (V5 b).regs.read q = (V4 b).regs.read q := fun b q h1 h2 h3 h4 => (hk5 b).1 q h1 h2 h3 h4
  refine h V5 (vc_of_vos hz hW0 (vos_next hO4 (vat_pc hV5 (by decide)) (fun b a h1 _ => (hk5 b).2.1 a h1)
    (fun b => k5 b _ (by decide) (by decide) (by decide) (by decide))
    (fun b => k5 b _ (by decide) (by decide) (by decide) (by decide))
    (fun b => k5 b _ (by decide) (by decide) (by decide) (by decide))))

/-- **The status byte and the outputs** (`vr_outs`). -/
theorem vr_outs_pf (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {r : BitVec 64}
    {W : Bool → State}
    (hW : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W)
    (hr : ∀ b, (W b).regs.read 0#5 = r)
    (h : ∀ V, VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x100351c#64 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have hc : r.truncate 32 ≠ 0#32 → kind = 0 →
      ((W false).mem.read64 (vq p + BitVec.ofNat 64 0x58)).toNat ≤ vs.getD 2 0 := fun h0 hk0 => by
    rw [Q786.readLe_read64]
    exact hW.ctl rfl hk0 false (by rw [hr false]; exact h0)
  refine vo_stat hz hW hr fun V1 hV1 h24 => vo_disp hz hV1 h24 (fun V hV => h V (vc_of_vos hz hW hV)) ?_ ?_
  · intro hk1 _ V hV
    exact vo_one hz hW hV fun V' hV' h19 => vo_iov hz hW hV' h19 fun V'' hV'' =>
      vo_tag hz hW hV'' (fun hk0 => absurd (hk0.symm.trans hk1) (by decide)) h
  · intro _ h0 V hV
    exact vo_sum hz hW hV (fun V' hV' => vo_tag hz hW hV' (hc h0) h) fun V' hV' h19 =>
      vo_iov hz hW hV' h19 fun V'' hV'' => vo_tag hz hW hV'' (hc h0) h

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecRBlue
/-!
# q850 Task B: the sub-blueprint of `vec_rest` (`0x10030d4` to `main`)

Phases (continuation lemmas over `VEnv`; the malformed exits inside return `0` through `VRet`,
short standard input goes to `exit(2)` at `0x100321c`, `exit(3)` at `0x10032e4` is dead):
- `vr_list1` `0x10030d4`-`0x10030e4`: `list(&cur, &adl, &nad)`; `w0 = 0` -> `0x1002e7c` (return 0);
- `vr_list2` `0x10030e8`-`0x10030f8`: `list(&cur, &iol, &nio)`; `w0 = 0` -> `0x1003134`
  (`free(adl)`, return 0);
- `vr_tail`  `0x10030fc`-`0x100313c`, `0x1003140`/`0x10035d8`: `inplace_tail` (else `free(adl)`,
  `free(iol)`, return 0); the locals `[sp+40] = slot`, `[sp+24] = x22`, `[x29-60] = !ip`; to
  `0x1003150`;
- `vparse`: the parsed token (`vtok`);
- `vr_sec`   `0x1003150`-`0x10032e8`: the nonce (`secret`), the ad iovec array and one `secret`
  per ad entry, the io iovec array and per io entry a `secret` (and an `xalloc` unless in place);
  to `0x10032ec`;
- `vr_tag`   `0x10032ec`-`0x1003354`/`0x1003394`: `xalloc(mt)` (`sealv`), `secret(tl)`
  (`openvd`), none (`openv`); to `0x1003358` (`sealv`) or `0x1003398`;
- `vr_aead`  to `0x10033f8`: `EVP_AEAD_CTX_sealv`/`_openv`/`_openv_detached` (`CtxOk`);
- `vr_outs`  `0x10033f8`-`0x1003518`, `0x10035a8`-`0x10035d4`: the status byte, the outputs
  (`write_u64` of `openv`'s count, the per-iovec loop, `sealv`'s tag); to `0x100351c`;
- `vr_frees` `0x100351c`-`0x100359c`: `OPENSSL_free` per buffer, `free(adl)`, `free(iol)`; to
  `0x10035a0`;
- `vr_fin`   `0x10035a0`: `w0 = 1`, the epilogue, `VRet`.

The states after the in-place test (`VSec`, `VTg`, `VC`, `VE`) are first takes, to be
refined when their phases are proved.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}


-- `vr_sec`: proved as `vr_sec_pf` (VecS29).

-- `vr_tag`: proved as `vr_tag_pf` (VecG5), on `VSec` + the requests `CR … (vtagR …)` (from `vr_sec_pf2`),
-- to the refined tag state `VG` (VecG2).

/-- The AEAD call (`CtxOk.sealv`/`openv`/`openvDetached`) to `0x10033f8`. -/
theorem vr_aead (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {W : Bool → State}
    (hW : VG H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (h : ∀ N Q2 (r : BitVec 64) V, VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs
      (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb) N Q2 0x10033f8#64 V → (∀ b, (V b).regs.read 0#5 = r) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) :=
  vr_aead_pf hz hW hp h

/-- The status byte and the outputs (`0x10033f8`-`0x1003518`, `0x10035a8`-`0x10035d4`). -/
theorem vr_outs (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {r : BitVec 64}
    {W : Bool → State}
    (hW : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x10033f8#64 W)
    (hr : ∀ b, (W b).regs.read 0#5 = r)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (h : ∀ V, VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x100351c#64 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) :=
  vr_outs_pf hz hW hr h

/-- `return 1` (`0x10035a0`), the epilogue, `VRet` at `pNext`. -/
theorem vr_fin (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {ip : Bool}
    {N : Live} {Q2 : List (BitVec 32)} {W : Bool → State}
    (hW : VE H E C env p s Y kind vs ads ios N Q2 W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) :=
  vr_fin_pf hz hW hp

/-- **The body from `VF`**, composed from the phases. -/
theorem vec_rest_of (hz : VEnv k H E C env p s Y kind vs j) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) :=
  vr_list1_q850v hz fun _ _ _ _ h1 s1 => vr_list2_pf_q850v hz h1 s1 fun _ _ _ _ h2 s2 => vr_tail_pf hz h2 fun _ _ h3 s3 =>
    have hp := vparse_pf hz s1 s2 s3
    vr_sec_pf2_q850v hz h3 hp fun _ _ _ _ _ _ _ h4 c4 => vr_tag_pf hz h4 c4 hp fun _ _ h5 =>
      vr_aead hz h5 hp fun _ _ _ _ h6 r6 => vr_outs hz h6 r6 hp fun _ h7 => vr_frees_q850v hz h7 hp h2.a0 h2.i0 fun _ h8 =>
        vr_fin hz h8 hp

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecRest
/-!
# q850 Task B: `do_vec` from the lists to its return (`0x10030d4`-`0x10035e4`)

```
10030d4 list(&cur, &adl, &nad)   ; bl 0x10038d0; cbz w0 -> 0x1002e7c (return 0)
10030e8 list(&cur, &iol, &nio)   ; cbz w0 -> 0x1003134 (free(adl); return 0)
10030fc inplace_tail             ; NUL -> 0x1003140; ":p" NUL -> 0x10035d8 (ip = 1); else free both, return 0
1003140 secrets: nonce, one per ad entry, one per io entry (+ xalloc of the outputs unless in place)
        tag: xalloc(mt) (kind 0) / secret(tl) (kind 2) / none (kind 1)
100338c/10033d0/10033f4 EVP_AEAD_CTX_sealv / _openv / _openv_detached (CtxOk contract)
10033f8 status; the writes (write_u64 for openv, the per-iovec loop); the frees
        (OPENSSL_free per buffer, free(adl), free(iol)); 0x10035a0 mov w0, #1; b 0x1002e7c
```
`vec_rest`: from `VF` to the token's goal or back to `main` (`VRet`, `p'` the token's result).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

/-- **The rest of `do_vec`**: from `VF` to the token's goal, directly (an exit inside) or through
`main` (`VRet`). -/
theorem vec_rest_q850v_oai {k : State → State} (hk : KernelOk k)
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry H E C env p s)
    (hsp : ∀ b, StdinPos p (s b)) {kind : Nat} {vs : List Nat} {j : Nat} {Y : Bool → State}
    (hF : VF p s Y kind vs j)
    (hret : ∀ (W : Bool → State) (p' : DrvArgs), VRet H E C env p s W p' →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) :=
  vec_rest_of ⟨hk, hH, hE, hO, hC, he, hsp, hF, hret⟩

end Q850.Vec
end

theorem solution : type_of% @Q850.Vec.vec_rest_q850v_oai := @Q850.Vec.vec_rest_q850v_oai
