-- Prove2me | solution 1 for Q783.ChN.loop_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:32.989643+00:00
-- url     : https://prove2.me/submissions/c7c8fd95-58a0-4f19-8ebb-c4cf6547376c

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_e4.hex_0d.Thm_Q772_Poly_cmpf_c_q809l
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_a0.hex_5a.Thm_Q772_Poly_ex_bcond_q809l
import Theorems.hex_8a.hex_50.Thm_Q772_Poly_ex_ret_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_5a.hex_aa.Thm_Q772_Reach_done_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_b0.hex_1a.Thm_Q772_Wrote_w64_q809l
import Theorems.hex_90.hex_97.Thm_Q772_canWrite_rw_q809l
import Theorems.hex_78.hex_0a.Thm_Q772_clean_nil_q809l
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_26.hex_ec.Thm_Q772_clean_write2_q809l
import Theorems.hex_c7.hex_a8.Thm_Q772_code_write64_q809l
import Theorems.hex_a8.hex_07.Thm_Q772_ext_read64_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_fd.hex_70.Thm_Q772_read8_write64_in_q809l
import Theorems.hex_13.hex_00.Thm_Q772_read8_write64_off_q809l
import Theorems.hex_b3.hex_7f.Thm_Q772_read_write_q809l
import Theorems.hex_3b.hex_fa.Thm_Q772_rwN_write64_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l
import Theorems.hex_2a.hex_29.Thm_Q783_ChN_Cx_frw_q809l
import Theorems.hex_12.hex_9b.Thm_Q783_ChN_canRead_rwN_q809l
import Theorems.hex_cc.hex_d5.Thm_Q783_ChN_enc_len_q809l
import Theorems.hex_99.hex_34.Thm_Q783_ChN_ex_addsp_q809l
import Theorems.hex_c8.hex_76.Thm_Q783_ChN_tail_q809l

section
-- module Solutions.Q809L.Q772.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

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

end Q772
end

section
-- module Solutions.Q809L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem not_inMain_of (o : Nat) (pcv : BitVec 64) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) : ¬ InMain pcv := by
  subst ha
  unfold InMain
  rw [BitVec.toNat_ofNat]
  omega

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  intro hS
  obtain ⟨tr, S', hr, hcl, hq⟩ := h (fun b => hspf b (hS b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho.1 h4, hdec]
  refine ⟨(.pc pcv :: eff) ++ tr, S', fun b => ?_, ?_, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    have ncs : ¬ CallStop (s₀ b) (S b) := by
      rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
      · rw [hpc b] at h1; exact hra b h1
      · rw [(hg b).2.1] at h1; cases h1
      · rw [(hg b).2.1] at h1; cases h1
    refine ⟨.step ncs hstep (hr b).1, .step ?_ hstep (hr b).2⟩
    rintro (h1 | h1 | h1)
    · exact ncs h1
    · exact absurd (hS b) (Nat.not_le.mpr h1)
    · rw [hpc b] at h1; exact not_inMain_of o pcv ha ho h1
  · intro e he'
    rw [List.cons_append, List.mem_cons, List.mem_append] at he'
    rcases he' with rfl | h | h
    · rfl
    · exact hc e h
    · exact hcl e h

/-! ## Register-only and control-flow instructions -/

/-- A DIT-covered instruction without effects of its own. -/
theorem stepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  refine step pcv o i [] f hdec ha ho h4 hi hg hpc hra hx (fun b => ?_) clean_nil_q809l h hspf
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

/-! ## Loads and stores -/

end Q772
end

section
-- module Solutions.Q809L.Q772.Leaf
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- A DIT-covered instruction without effects of its own, the next states given. -/
theorem stepI (pcv : BitVec 64) (o : Nat) (i : Instr) (T : Bool → State)
    (hdec : decode (word o) = some i) (hg : Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (h : Reach k s₀ T Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (T b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ S Q :=
  stepA pcv o i (fun b _ => T b) hdec ha ho h4 hi hcov hbase hg hpc hra hx h hspf

/-! ## What a leaf call keeps -/

end Q772
end

section
-- module Solutions.Q809L.Q772.Alu
/-!
# q772: straight-line 32-bit ALU blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem view_upd (rf : RegFile) (d : BitVec 5) (v : BitVec 32) :
    view (rf.write d (v.zeroExtend 64)) = upd (view rf) d v := by
  funext j
  unfold view upd
  rw [read_write_q809l]
  split
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := v.isLt; omega
  · rfl

theorem rotR_eq (x : BitVec 32) (n : Nat) (h : 0 < n) (h' : n < 32) :
    x.rotateRight n = x.rotateLeft (32 - n) := by
  rw [BitVec.rotateRight_def, BitVec.rotateLeft_def]
  have e1 : n % 32 = n := Nat.mod_eq_of_lt h'
  have e2 : (32 - n) % 32 = 32 - n := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, show 32 - (32 - n) = n by omega, BitVec.or_comm]

theorem extr_ror (x : BitVec 32) (n : Nat) (h : 0 < n) (h' : n < 32) :
    ((x ++ x) >>> n).truncate 32 = x.rotateRight n := by
  rw [BitVec.rotateRight_def, show n % 32 = n from Nat.mod_eq_of_lt h']
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases hn : n + i < 32
  · simp [hn, show i < 32 - n by omega]
  · simp [hn, show ¬ i < 32 - n by omega, BitVec.getLsbD_of_ge x (n + i) (by omega),
      show n + i - 32 = i - (32 - n) by omega]

theorem rd32 (s : State) (j : BitVec 5) (h : (j == 31#5) = false) :
    s.readReg .W32 (.gpr j) = (view s.regs j).zeroExtend 64 := by
  simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h, view]

theorem tr_zx (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := v.isLt; omega

theorem wok_inv (i : Instr) (h : wok i = true) :
    (∃ d n m : BitVec 5, i = .addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0 ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ m ≠ 31#5) ∨
    (∃ d n m : BitVec 5, i = .logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0 ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ m ≠ 31#5) ∨
    (∃ (d n : BitVec 5) (lsb : Nat), i = .extr .W32 (.gpr d) (.gpr n) (.gpr n) lsb ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ 0 < lsb ∧ lsb < 32) ∨
    (∃ (d : BitVec 5) (imm : BitVec 16) (hw : Nat), i = .moveWide .W32 .MOVZ (.gpr d) imm hw ∧ d ≠ 31#5) ∨
    (∃ (d : BitVec 5) (imm : BitVec 16) (hw : Nat), i = .moveWide .W32 .MOVK (.gpr d) imm hw ∧ d ≠ 31#5) := by
  unfold wok at h
  split at h
  · rename_i d n m
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact Or.inl ⟨d, n, m, rfl, h.1.1, h.1.2, h.2⟩
  · rename_i d n m
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact Or.inr (Or.inl ⟨d, n, m, rfl, h.1.1, h.1.2, h.2⟩)
  · rename_i d n m lsb
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hd, hn⟩, rfl⟩, h0, h32⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨d, n, lsb, rfl, hd, hn, h0, h32⟩))
  · rename_i d imm hw
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, imm, hw, rfl, by simpa using h⟩)))
  · rename_i d imm hw
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, imm, hw, rfl, by simpa using h⟩)))
  · cases h

theorem wexec (i : Instr) (hw : wok i = true) (s : State) :
    execInstPure i s = { s with
      regs := s.regs.write (wd i) ((alu i (view s.regs) (wd i)).zeroExtend 64), pc := s.pc + 4#64 } := by
  rcases wok_inv i hw with ⟨d, n, m, rfl, hd, hn, hm⟩ | ⟨d, n, m, rfl, hd, hn, hm⟩ |
    ⟨d, n, lsb, rfl, hd, hn, h0, h32⟩ | ⟨d, imm, hh, rfl, hd⟩ | ⟨d, imm, hh, rfl, hd⟩
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hm' : (m == 31#5) = false := by simpa using hm
    have hd' : (d == 31#5) = false := by simpa using hd
    have e : shiftVal .W32 ((view s.regs m).zeroExtend 64) .LSL 0 = (view s.regs m).zeroExtend 64 := by
      simp [shiftVal, shift32, tr_zx]
    have a : (evalAddSub .W32 .ADD ((view s.regs n).zeroExtend 64) ((view s.regs m).zeroExtend 64) none)
        = ((view s.regs n + view s.regs m).zeroExtend 64, none) := by
      have : (AddWithCarry32 (view s.regs n) (view s.regs m) false).1 = view s.regs n + view s.regs m := by
        unfold AddWithCarry32
        apply BitVec.eq_of_toNat_eq
        simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_add, BitVec.toNat_ofNat]
        have := (view s.regs n).isLt; have := (view s.regs m).isLt
        omega
      unfold evalAddSub
      simp only [tr_zx, Bool.false_eq_true, if_false, this]
    simp only [execInstPure, execAddSubShift, rd32 s n hn', rd32 s m hm', e, a, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd,
      if_true, tr_zx]
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hm' : (m == 31#5) = false := by simpa using hm
    have hd' : (d == 31#5) = false := by simpa using hd
    have e : shiftVal .W32 ((view s.regs m).zeroExtend 64) .LSL 0 = (view s.regs m).zeroExtend 64 := by
      simp [shiftVal, shift32, tr_zx]
    have a : (evalLogical .W32 .EOR ((view s.regs n).zeroExtend 64) ((view s.regs m).zeroExtend 64)
        s.pstate) = ((view s.regs n ^^^ view s.regs m).zeroExtend 64, none) := by
      have : ((view s.regs n).zeroExtend 64 ^^^ (view s.regs m).zeroExtend 64).truncate 32
          = view s.regs n ^^^ view s.regs m := by
        rw [show (view s.regs n).zeroExtend 64 ^^^ (view s.regs m).zeroExtend 64
          = (view s.regs n ^^^ view s.regs m).zeroExtend 64 from (BitVec.setWidth_xor ..).symm, tr_zx]
      unfold evalLogical
      simp only [this, Bool.false_eq_true, if_false]
    simp only [execInstPure, execLogicalShift, rd32 s n hn', rd32 s m hm', e, a, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd,
      if_true, tr_zx]
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hd' : (d == 31#5) = false := by simpa using hd
    have r : s.readReg32 (.gpr n) = view s.regs n := by
      simp [CpuState.readReg32, CpuState.readReg64, hn', view]
    have e : (((view s.regs n ++ view s.regs n : BitVec 64) >>> (lsb % 32)).truncate 32)
        = (view s.regs n).rotateLeft (32 - lsb) := by
      rw [Nat.mod_eq_of_lt h32, extr_ror _ _ h0 h32, rotR_eq _ _ h0 h32]
    simp only [execInstPure, r, e, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd',
      Bool.false_eq_true, if_false, wd, alu, upd, if_true, tr_zx]
  · have hd' : (d == 31#5) = false := by simpa using hd
    simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd, if_true]
  · have hd' : (d == 31#5) = false := by simpa using hd
    have r : s.readReg .W32 (.gpr d) = (view s.regs d).zeroExtend 64 := rd32 s d hd'
    simp only [execInstPure, execMoveWide, r, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd, if_true]

theorem alu_view (i : Instr) (hw : wok i = true) (s : State) :
    view (execInstPure i s).regs = alu i (view s.regs) := by
  rw [wexec i hw s]
  show view (s.regs.write _ _) = _
  rw [view_upd]
  funext j
  rcases wok_inv i hw with ⟨d, n, m, rfl, -⟩ | ⟨d, n, m, rfl, -⟩ | ⟨d, n, lsb, rfl, -⟩ |
    ⟨d, imm, hh, rfl, -⟩ | ⟨d, imm, hh, rfl, -⟩ <;>
  · simp only [alu, wd, upd]; split <;> simp_all

theorem wok_cov (i : Instr) (h : wok i = true) :
    isDitCovered i = true ∧ (∀ s s' : State, instEffectsBase s s' i = []) ∧ i ≠ .system false 0#16 := by
  rcases wok_inv i h with ⟨d, n, m, rfl, -⟩ | ⟨d, n, m, rfl, -⟩ | ⟨d, n, lsb, rfl, -⟩ |
    ⟨d, imm, hh, rfl, -⟩ | ⟨d, imm, hh, rfl, -⟩
  all_goals exact ⟨rfl, fun _ _ => rfl, by simp⟩

theorem blk_keep (is : List Instr) (hw : is.all wok = true) (s : State) : Keep is s (blk is s) := by
  induction is generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (BitVec.add_zero _).symm, rfl,
      fun _ _ => rfl⟩
  | cons i is ih =>
    rw [List.all_cons, Bool.and_eq_true] at hw
    have h := ih hw.2 (execInstPure i s)
    have e := wexec i hw.1 s
    have hb : blk (i :: is) s = blk is (execInstPure i s) := rfl
    rw [hb]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h.mem, e]
    · rw [h.sp, e]
    · rw [h.vregs, e]
    · rw [h.status, e]
    · rw [h.tp, e]
    · rw [h.fpsr, e]
    · rw [h.dit, e]
    · rw [h.excl, e]
    · rw [h.os, e]
    · rw [h.pstate, e]
    · have p : (execInstPure i s).pc = s.pc + 4#64 := by rw [e]
      rw [h.pc, p, List.length_cons, BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [h.view, alu_view i hw.1]; rfl
    · intro j hj
      rw [h.other j (fun k hk => hj k (List.mem_cons_of_mem _ hk)), e]
      show (s.regs.write _ _).read j = _
      rw [read_write_q809l, if_neg (fun he => hj i List.mem_cons_self he.symm)]

/-- Step through a block of `wok` instructions. -/
theorem stepBlk (is : List Instr) (hw : is.all wok = true) (pcv : BitVec 64) (o : Nat)
    (hdec : ∀ n (h : n < is.length), decode (word (o + 4 * n)) = some is[n])
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 * is.length ≤ 0xe000 ∧ (o + 4 * is.length ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hra : ∀ b n, n < is.length → pcv + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (fun b => blk is (S b)) Q) : Reach k s₀ S Q := by
  induction is generalizing pcv o S with
  | nil => exact h
  | cons i is ih =>
    rw [List.all_cons, Bool.and_eq_true] at hw
    have c := wok_cov i hw.1
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have p : ∀ b, (execInstPure i (S b)).pc = pcv + 4#64 := fun b => by
      rw [wexec i hw.1, hpc b]
    refine stepI pcv o i (fun b => execInstPure i (S b)) (by simpa using d0) hg hpc
      (fun b => by have := hra b 0 (by simp); simpa using this) (fun _ => rfl) ?_ ha
      (by simp at ho; omega) h4 c.2.2 c.1 c.2.1 (fun b hb => by rw [wexec i hw.1]; exact hb)
    refine ih hw.2 (pcv + 4#64) (o + 4) (fun n hn => ?_) ?_ (by simp at ho; omega) (by omega)
      (fun b => ?_) p (fun b n hn => ?_) h
    · have := hdec (n + 1) (by simpa using hn)
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) from by omega]
      simpa using this
    · rw [ha, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        Nat.add_assoc]
    · rw [wexec i hw.1]; exact hg b
    · have := hra b (n + 1) (by simpa using hn)
      rwa [show pcv + BitVec.ofNat 64 (4 * (n + 1)) = pcv + 4#64 + BitVec.ofNat 64 (4 * n) from by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this

end Q772
end

section
-- module Solutions.Q809L.Q772.ChachaRound
/-!
# ChaCha20_ctr32_nohw: the scalar double round (0x1009064 .. 0x10091e0) is `innerBlock`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Q772

theorem nbody_wok : nbody.all wok = true := by decide +kernel

theorem nbody_eq (f : BitVec 5 → BitVec 32) :
    nvec (nbody.foldl (fun f i => alu i f) f) = innerBlock (nvec f) := by
  unfold nvec nbody
  obtain ⟨x5, hx5⟩ : ∃ v, v = f 5#5 := ⟨_, rfl⟩
  obtain ⟨x6, hx6⟩ : ∃ v, v = f 6#5 := ⟨_, rfl⟩
  obtain ⟨x7, hx7⟩ : ∃ v, v = f 7#5 := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ v, v = f 8#5 := ⟨_, rfl⟩
  obtain ⟨x9, hx9⟩ : ∃ v, v = f 9#5 := ⟨_, rfl⟩
  obtain ⟨x10, hx10⟩ : ∃ v, v = f 10#5 := ⟨_, rfl⟩
  obtain ⟨x11, hx11⟩ : ∃ v, v = f 11#5 := ⟨_, rfl⟩
  obtain ⟨x12, hx12⟩ : ∃ v, v = f 12#5 := ⟨_, rfl⟩
  obtain ⟨x13, hx13⟩ : ∃ v, v = f 13#5 := ⟨_, rfl⟩
  obtain ⟨x14, hx14⟩ : ∃ v, v = f 14#5 := ⟨_, rfl⟩
  obtain ⟨x15, hx15⟩ : ∃ v, v = f 15#5 := ⟨_, rfl⟩
  obtain ⟨x16, hx16⟩ : ∃ v, v = f 16#5 := ⟨_, rfl⟩
  obtain ⟨x17, hx17⟩ : ∃ v, v = f 17#5 := ⟨_, rfl⟩
  obtain ⟨x19, hx19⟩ : ∃ v, v = f 19#5 := ⟨_, rfl⟩
  obtain ⟨x20, hx20⟩ : ∃ v, v = f 20#5 := ⟨_, rfl⟩
  obtain ⟨x21, hx21⟩ : ∃ v, v = f 21#5 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v, v = x5 + x9 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v, v = x6 + x10 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v, v = x7 + x11 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ v, v = x8 + x12 := ⟨_, rfl⟩
  obtain ⟨v4, hv4⟩ : ∃ v, v = x17 ^^^ v0 := ⟨_, rfl⟩
  obtain ⟨v5, hv5⟩ : ∃ v, v = x19 ^^^ v1 := ⟨_, rfl⟩
  obtain ⟨v6, hv6⟩ : ∃ v, v = x20 ^^^ v2 := ⟨_, rfl⟩
  obtain ⟨v7, hv7⟩ : ∃ v, v = x21 ^^^ v3 := ⟨_, rfl⟩
  obtain ⟨v8, hv8⟩ : ∃ v, v = BitVec.rotateLeft v4 16 := ⟨_, rfl⟩
  obtain ⟨v9, hv9⟩ : ∃ v, v = BitVec.rotateLeft v5 16 := ⟨_, rfl⟩
  obtain ⟨v10, hv10⟩ : ∃ v, v = BitVec.rotateLeft v6 16 := ⟨_, rfl⟩
  obtain ⟨v11, hv11⟩ : ∃ v, v = BitVec.rotateLeft v7 16 := ⟨_, rfl⟩
  obtain ⟨v12, hv12⟩ : ∃ v, v = x13 + v8 := ⟨_, rfl⟩
  obtain ⟨v13, hv13⟩ : ∃ v, v = x14 + v9 := ⟨_, rfl⟩
  obtain ⟨v14, hv14⟩ : ∃ v, v = x15 + v10 := ⟨_, rfl⟩
  obtain ⟨v15, hv15⟩ : ∃ v, v = x16 + v11 := ⟨_, rfl⟩
  obtain ⟨v16, hv16⟩ : ∃ v, v = x9 ^^^ v12 := ⟨_, rfl⟩
  obtain ⟨v17, hv17⟩ : ∃ v, v = x10 ^^^ v13 := ⟨_, rfl⟩
  obtain ⟨v18, hv18⟩ : ∃ v, v = x11 ^^^ v14 := ⟨_, rfl⟩
  obtain ⟨v19, hv19⟩ : ∃ v, v = x12 ^^^ v15 := ⟨_, rfl⟩
  obtain ⟨v20, hv20⟩ : ∃ v, v = BitVec.rotateLeft v16 12 := ⟨_, rfl⟩
  obtain ⟨v21, hv21⟩ : ∃ v, v = BitVec.rotateLeft v17 12 := ⟨_, rfl⟩
  obtain ⟨v22, hv22⟩ : ∃ v, v = BitVec.rotateLeft v18 12 := ⟨_, rfl⟩
  obtain ⟨v23, hv23⟩ : ∃ v, v = BitVec.rotateLeft v19 12 := ⟨_, rfl⟩
  obtain ⟨v24, hv24⟩ : ∃ v, v = v0 + v20 := ⟨_, rfl⟩
  obtain ⟨v25, hv25⟩ : ∃ v, v = v1 + v21 := ⟨_, rfl⟩
  obtain ⟨v26, hv26⟩ : ∃ v, v = v2 + v22 := ⟨_, rfl⟩
  obtain ⟨v27, hv27⟩ : ∃ v, v = v3 + v23 := ⟨_, rfl⟩
  obtain ⟨v28, hv28⟩ : ∃ v, v = v8 ^^^ v24 := ⟨_, rfl⟩
  obtain ⟨v29, hv29⟩ : ∃ v, v = v9 ^^^ v25 := ⟨_, rfl⟩
  obtain ⟨v30, hv30⟩ : ∃ v, v = v10 ^^^ v26 := ⟨_, rfl⟩
  obtain ⟨v31, hv31⟩ : ∃ v, v = v11 ^^^ v27 := ⟨_, rfl⟩
  obtain ⟨v32, hv32⟩ : ∃ v, v = BitVec.rotateLeft v28 8 := ⟨_, rfl⟩
  obtain ⟨v33, hv33⟩ : ∃ v, v = BitVec.rotateLeft v29 8 := ⟨_, rfl⟩
  obtain ⟨v34, hv34⟩ : ∃ v, v = BitVec.rotateLeft v30 8 := ⟨_, rfl⟩
  obtain ⟨v35, hv35⟩ : ∃ v, v = BitVec.rotateLeft v31 8 := ⟨_, rfl⟩
  obtain ⟨v36, hv36⟩ : ∃ v, v = v12 + v32 := ⟨_, rfl⟩
  obtain ⟨v37, hv37⟩ : ∃ v, v = v13 + v33 := ⟨_, rfl⟩
  obtain ⟨v38, hv38⟩ : ∃ v, v = v14 + v34 := ⟨_, rfl⟩
  obtain ⟨v39, hv39⟩ : ∃ v, v = v15 + v35 := ⟨_, rfl⟩
  obtain ⟨v40, hv40⟩ : ∃ v, v = v20 ^^^ v36 := ⟨_, rfl⟩
  obtain ⟨v41, hv41⟩ : ∃ v, v = v21 ^^^ v37 := ⟨_, rfl⟩
  obtain ⟨v42, hv42⟩ : ∃ v, v = v22 ^^^ v38 := ⟨_, rfl⟩
  obtain ⟨v43, hv43⟩ : ∃ v, v = v23 ^^^ v39 := ⟨_, rfl⟩
  obtain ⟨v44, hv44⟩ : ∃ v, v = BitVec.rotateLeft v40 7 := ⟨_, rfl⟩
  obtain ⟨v45, hv45⟩ : ∃ v, v = BitVec.rotateLeft v41 7 := ⟨_, rfl⟩
  obtain ⟨v46, hv46⟩ : ∃ v, v = BitVec.rotateLeft v42 7 := ⟨_, rfl⟩
  obtain ⟨v47, hv47⟩ : ∃ v, v = BitVec.rotateLeft v43 7 := ⟨_, rfl⟩
  obtain ⟨v48, hv48⟩ : ∃ v, v = v24 + v45 := ⟨_, rfl⟩
  obtain ⟨v49, hv49⟩ : ∃ v, v = v25 + v46 := ⟨_, rfl⟩
  obtain ⟨v50, hv50⟩ : ∃ v, v = v26 + v47 := ⟨_, rfl⟩
  obtain ⟨v51, hv51⟩ : ∃ v, v = v27 + v44 := ⟨_, rfl⟩
  obtain ⟨v52, hv52⟩ : ∃ v, v = v35 ^^^ v48 := ⟨_, rfl⟩
  obtain ⟨v53, hv53⟩ : ∃ v, v = v32 ^^^ v49 := ⟨_, rfl⟩
  obtain ⟨v54, hv54⟩ : ∃ v, v = v33 ^^^ v50 := ⟨_, rfl⟩
  obtain ⟨v55, hv55⟩ : ∃ v, v = v34 ^^^ v51 := ⟨_, rfl⟩
  obtain ⟨v56, hv56⟩ : ∃ v, v = BitVec.rotateLeft v52 16 := ⟨_, rfl⟩
  obtain ⟨v57, hv57⟩ : ∃ v, v = BitVec.rotateLeft v53 16 := ⟨_, rfl⟩
  obtain ⟨v58, hv58⟩ : ∃ v, v = BitVec.rotateLeft v54 16 := ⟨_, rfl⟩
  obtain ⟨v59, hv59⟩ : ∃ v, v = BitVec.rotateLeft v55 16 := ⟨_, rfl⟩
  obtain ⟨v60, hv60⟩ : ∃ v, v = v38 + v56 := ⟨_, rfl⟩
  obtain ⟨v61, hv61⟩ : ∃ v, v = v39 + v57 := ⟨_, rfl⟩
  obtain ⟨v62, hv62⟩ : ∃ v, v = v36 + v58 := ⟨_, rfl⟩
  obtain ⟨v63, hv63⟩ : ∃ v, v = v37 + v59 := ⟨_, rfl⟩
  obtain ⟨v64, hv64⟩ : ∃ v, v = v45 ^^^ v60 := ⟨_, rfl⟩
  obtain ⟨v65, hv65⟩ : ∃ v, v = v46 ^^^ v61 := ⟨_, rfl⟩
  obtain ⟨v66, hv66⟩ : ∃ v, v = v47 ^^^ v62 := ⟨_, rfl⟩
  obtain ⟨v67, hv67⟩ : ∃ v, v = v44 ^^^ v63 := ⟨_, rfl⟩
  obtain ⟨v68, hv68⟩ : ∃ v, v = BitVec.rotateLeft v64 12 := ⟨_, rfl⟩
  obtain ⟨v69, hv69⟩ : ∃ v, v = BitVec.rotateLeft v65 12 := ⟨_, rfl⟩
  obtain ⟨v70, hv70⟩ : ∃ v, v = BitVec.rotateLeft v66 12 := ⟨_, rfl⟩
  obtain ⟨v71, hv71⟩ : ∃ v, v = BitVec.rotateLeft v67 12 := ⟨_, rfl⟩
  obtain ⟨v72, hv72⟩ : ∃ v, v = v48 + v68 := ⟨_, rfl⟩
  obtain ⟨v73, hv73⟩ : ∃ v, v = v49 + v69 := ⟨_, rfl⟩
  obtain ⟨v74, hv74⟩ : ∃ v, v = v50 + v70 := ⟨_, rfl⟩
  obtain ⟨v75, hv75⟩ : ∃ v, v = v51 + v71 := ⟨_, rfl⟩
  obtain ⟨v76, hv76⟩ : ∃ v, v = v56 ^^^ v72 := ⟨_, rfl⟩
  obtain ⟨v77, hv77⟩ : ∃ v, v = v57 ^^^ v73 := ⟨_, rfl⟩
  obtain ⟨v78, hv78⟩ : ∃ v, v = v58 ^^^ v74 := ⟨_, rfl⟩
  obtain ⟨v79, hv79⟩ : ∃ v, v = v59 ^^^ v75 := ⟨_, rfl⟩
  obtain ⟨v80, hv80⟩ : ∃ v, v = BitVec.rotateLeft v76 8 := ⟨_, rfl⟩
  obtain ⟨v81, hv81⟩ : ∃ v, v = BitVec.rotateLeft v77 8 := ⟨_, rfl⟩
  obtain ⟨v82, hv82⟩ : ∃ v, v = BitVec.rotateLeft v78 8 := ⟨_, rfl⟩
  obtain ⟨v83, hv83⟩ : ∃ v, v = BitVec.rotateLeft v79 8 := ⟨_, rfl⟩
  obtain ⟨v84, hv84⟩ : ∃ v, v = v60 + v80 := ⟨_, rfl⟩
  obtain ⟨v85, hv85⟩ : ∃ v, v = v61 + v81 := ⟨_, rfl⟩
  obtain ⟨v86, hv86⟩ : ∃ v, v = v62 + v82 := ⟨_, rfl⟩
  obtain ⟨v87, hv87⟩ : ∃ v, v = v63 + v83 := ⟨_, rfl⟩
  obtain ⟨v88, hv88⟩ : ∃ v, v = v68 ^^^ v84 := ⟨_, rfl⟩
  obtain ⟨v89, hv89⟩ : ∃ v, v = v69 ^^^ v85 := ⟨_, rfl⟩
  obtain ⟨v90, hv90⟩ : ∃ v, v = v70 ^^^ v86 := ⟨_, rfl⟩
  obtain ⟨v91, hv91⟩ : ∃ v, v = v71 ^^^ v87 := ⟨_, rfl⟩
  obtain ⟨v92, hv92⟩ : ∃ v, v = BitVec.rotateLeft v88 7 := ⟨_, rfl⟩
  obtain ⟨v93, hv93⟩ : ∃ v, v = BitVec.rotateLeft v89 7 := ⟨_, rfl⟩
  obtain ⟨v94, hv94⟩ : ∃ v, v = BitVec.rotateLeft v90 7 := ⟨_, rfl⟩
  obtain ⟨v95, hv95⟩ : ∃ v, v = BitVec.rotateLeft v91 7 := ⟨_, rfl⟩
  simp (config := {decide := true}) only [List.foldl_cons, List.foldl_nil, alu, upd, BitVec.reduceEq, if_true, if_false, reduceIte, Nat.reduceSub, ← hx5, ← hx6, ← hx7, ← hx8, ← hx9, ← hx10, ← hx11, ← hx12, ← hx13, ← hx14, ← hx15, ← hx16, ← hx17, ← hx19, ← hx20, ← hx21, ← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, ← hv7, ← hv8, ← hv9, ← hv10, ← hv11, ← hv12, ← hv13, ← hv14, ← hv15, ← hv16, ← hv17, ← hv18, ← hv19, ← hv20, ← hv21, ← hv22, ← hv23, ← hv24, ← hv25, ← hv26, ← hv27, ← hv28, ← hv29, ← hv30, ← hv31, ← hv32, ← hv33, ← hv34, ← hv35, ← hv36, ← hv37, ← hv38, ← hv39, ← hv40, ← hv41, ← hv42, ← hv43, ← hv44, ← hv45, ← hv46, ← hv47, ← hv48, ← hv49, ← hv50, ← hv51, ← hv52, ← hv53, ← hv54, ← hv55, ← hv56, ← hv57, ← hv58, ← hv59, ← hv60, ← hv61, ← hv62, ← hv63, ← hv64, ← hv65, ← hv66, ← hv67, ← hv68, ← hv69, ← hv70, ← hv71, ← hv72, ← hv73, ← hv74, ← hv75, ← hv76, ← hv77, ← hv78, ← hv79, ← hv80, ← hv81, ← hv82, ← hv83, ← hv84, ← hv85, ← hv86, ← hv87, ← hv88, ← hv89, ← hv90, ← hv91, ← hv92, ← hv93, ← hv94, ← hv95]
  simp (config := {decide := true}) only [innerBlock, qround, quarterRound, List.set, List.getElem!_cons_zero,
    List.getElem!_cons_succ, ← hx5, ← hx6, ← hx7, ← hx8, ← hx9, ← hx10, ← hx11, ← hx12, ← hx13, ← hx14, ← hx15, ← hx16, ← hx17, ← hx19, ← hx20, ← hx21, ← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, ← hv7, ← hv8, ← hv9, ← hv10, ← hv11, ← hv12, ← hv13, ← hv14, ← hv15, ← hv16, ← hv17, ← hv18, ← hv19, ← hv20, ← hv21, ← hv22, ← hv23, ← hv24, ← hv25, ← hv26, ← hv27, ← hv28, ← hv29, ← hv30, ← hv31, ← hv32, ← hv33, ← hv34, ← hv35, ← hv36, ← hv37, ← hv38, ← hv39, ← hv40, ← hv41, ← hv42, ← hv43, ← hv44, ← hv45, ← hv46, ← hv47, ← hv48, ← hv49, ← hv50, ← hv51, ← hv52, ← hv53, ← hv54, ← hv55, ← hv56, ← hv57, ← hv58, ← hv59, ← hv60, ← hv61, ← hv62, ← hv63, ← hv64, ← hv65, ← hv66, ← hv67, ← hv68, ← hv69, ← hv70, ← hv71, ← hv72, ← hv73, ← hv74, ← hv75, ← hv76, ← hv77, ← hv78, ← hv79, ← hv80, ← hv81, ← hv82, ← hv83, ← hv84, ← hv85, ← hv86, ← hv87, ← hv88, ← hv89, ← hv90, ← hv91, ← hv92, ← hv93, ← hv94, ← hv95]

end Q772
end

section
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2


theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx


end Q772
end

section
-- module Solutions.Q809L.Q772.HChacha
/-!
# q772: `CRYPTO_hchacha20` (M10)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Blocks that never touch `x8` -/

/-! ## The carry of `cmp x8, #18` -/

/-! ## Reading a word of bytes -/

theorem readable_congr {m m' : Memory} {a : BitVec 64}
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) :
    IsReadable m' a := by
  obtain ⟨⟨q, hq, hr⟩, hx⟩ := h
  refine ⟨⟨q, hp.trans hq, hr⟩, ?_⟩
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp hq
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;>
    rw [h1] at hx hp hv hq <;> rw [h2] at hp hv <;> simp at hp hv hq ⊢
  all_goals simp_all

theorem iter_succ (n : Nat) (st : List (BitVec 32)) : iter (n + 1) st = innerBlock (iter n st) := by
  simp [iter, List.range_succ]

theorem dec_of {o : Nat} {is : List Instr}
    (h : (List.range is.length).map (fun n => decode (word (o + 4 * n))) = is.map some) :
    ∀ n (hn : n < is.length), decode (word (o + 4 * n)) = some is[n] := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

end Q772
end

section
-- module Solutions.Q809L.Q772.CopyBase
/-!
# q772: copies between disjoint buffers
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {d s : BitVec 64} {n : Nat} {M0 M : Memory} {C : Nat → Prop}

/-! ## Bytes of words -/

/-! ## Stores of loaded source bytes -/

theorem off_of_out (d : BitVec 64) (o k j : Nat) (h : j < o ∨ o + k ≤ j) (ho : o + k < 2 ^ 63)
    (hj : j < 2 ^ 63) : Off (d + BitVec.ofNat 64 j) (d + BitVec.ofNat 64 o) k := by
  unfold Off
  have e : d + BitVec.ofNat 64 j - (d + BitVec.ofNat 64 o)
      = BitVec.ofNat 64 j - BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end Q772
end

section
-- module Solutions.Q809L.Q772.PolyStep
attribute [-simp] _root_.Q772.Poly.setPs_m _root_.Q772.Poly.setPs_ps _root_.Q772.Poly.setPs_r _root_.Q772.Poly.setPs_sp _root_.Q772.Poly.setPs_v _root_.Q772.Poly.setR_ps _root_.Q772.Poly.setSp_m _root_.Q772.Poly.setSp_r _root_.Q772.Poly.setSp_sp _root_.Q772.Poly.setSp_v
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem good_mk {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (hc : ∀ b, Code (V b).m)
    (pc : BitVec 64) : Good (fun b => mk (E b) (V b) pc) :=
  fun b => ⟨hc b, hR.status b, hR.dit b⟩

theorem kstep {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (W : Bool → Vw)
    (pcv pc' : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (hdec : decode (word o) = some i) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (he : ∀ b, instEffects (mk (E b) (V b) pcv) (mk (E b) (W b) pc') i = eff)
    (hcl : Clean eff)
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q :=
  step (S := fun b => mk (E b) (V b) pcv) pcv o i eff (fun b _ => mk (E b) (W b) pc') hdec ha ho
    h4 hi (good_mk hR hc pcv) (fun _ => rfl) hra hx he hcl h hspf

/-! ## Register instructions

Each is stated as a new value of one register. -/

theorem toNat_zx (x : BitVec 32) : (zx x).toNat = x.toNat := by
  unfold zx
  rw [BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem toNat_lo32 (x : BitVec 64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  unfold lo32
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]

theorem addc32 (a b : BitVec 32) : (AddWithCarry32 a b false).1 = a + b := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem addc64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem subc64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

theorem r32 (h : (n == 31#5) = false) :
    (mk E V pc).readReg .W32 (.gpr n) = zx (lo32 (V.r n)) := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h, Bool.false_eq_true,
    if_false]
  rfl

theorem w32 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W32 (.gpr d) x).advancePC
      = mk E (setR V d (zx (lo32 x))) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

theorem w64 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W64 (.gpr d) x).advancePC = mk E (setR V d x) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

variable (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
  (hpc : pc' = pc + 4#64)
include hd hn hpc

theorem ex_addi64 (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d (V.r n + imm.zeroExtend 64)) pc' := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

theorem ex_subi64 (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d (V.r n - imm.zeroExtend 64)) pc' := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, subc64]
  exact w64 E V pc pc' d _ hd hpc

include hm

theorem ex_add32 (a : Nat) (x : BitVec 32) (hx : x = lo32 (V.r n) + (lo32 (V.r m) <<< (a % 32))) :
    execInstPure (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL a) (mk E V pc)
      = mk E (setR V d (zx x)) pc' := by
  have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL a = zx (lo32 (V.r m) <<< (a % 32)) := by
    show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL a) = _
    rw [lo32_zx_q809l]; rfl
  simp only [execInstPure, execAddSubShift, r32 E V pc n hn, r32 E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false]
  rw [w32 E V pc pc' d _ hd hpc]
  show mk E (setR V d (zx (lo32 (zx (AddWithCarry32 (lo32 (zx (lo32 (V.r n))))
    (lo32 (zx (lo32 (V.r m) <<< (a % 32)))) false).1)))) pc' = _
  rw [lo32_zx_q809l, lo32_zx_q809l, lo32_zx_q809l, addc32, hx]

theorem ex_add64 :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setR V d (V.r n + V.r m)) pc' := by
  have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
    show V.r m <<< (0 % 64) = V.r m
    simp
  simp only [execInstPure, execAddSubShift, r64_q809l E V pc n hn, r64_q809l E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyRep
/-!
# q772 Poly1305: the representation predicate

The layout of BoringSSL's `poly1305_state_st` at the first 64-byte-aligned address of the 512-byte
buffer: limbs `r` (bytes 0–19), `s = 5r` (20–35), `h` (36–55), `buf` (56–71), `buf_used` (72–79)
and the last 16 key bytes (80–95). (The same predicate as the earlier `Poly1305BoringsslV2.Rep`.)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

/-! ## Slices of memory -/

theorem len_rb (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

theorem slice_rb (m : Memory) (a : BitVec 64) (n i k : Nat) (h : i + k ≤ n) :
    ((readBytes m a n).drop i).take k = readBytes m (a + BitVec.ofNat 64 i) k := by
  apply List.ext_getElem
  · simp [len_rb]; omega
  · intro j h1 h2
    simp [readBytes, BitVec.ofNat_add, BitVec.add_assoc]

theorem toNat_append' {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

theorem rb_add (m : Memory) (a : BitVec 64) (n k : Nat) :
    readBytes m a (n + k) = readBytes m a n ++ readBytes m (a + BitVec.ofNat 64 n) k := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  show m.read8 (a + BitVec.ofNat 64 (n + j)) = _
  rw [BitVec.ofNat_add, BitVec.add_assoc]

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyInit
/-!
# q772: `CRYPTO_poly1305_init` meets its contract with the representation `Q772.Poly.Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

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

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyBlkCall
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem align_iff (x : BitVec 64) : (x &&& 0b1111#64) = 0#64 ↔ x.toNat % 16 = 0 := by
  have e : (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h; rw [← e, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e, h]; rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyCopy
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem sub_res (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := subc64 a b

theorem cmpf_z (a b : BitVec 64) : (cmpf a b).z = decide (a = b) := by
  show ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [sub_res, beq_eq_decide, decide_eq_decide]
  constructor
  · intro h; bv_omega
  · intro h; subst h; exact BitVec.sub_self _

theorem ex_subsi (E : State) (V : Vw) (pc : BitVec 64) (d n : BitVec 5) (imm : BitVec 12)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setPs (setR V d (V.r n - imm.zeroExtend 64)) (cmpf (V.r n) (imm.zeroExtend 64)))
        (pc + 4#64) := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, CpuState.writeReg, CpuState.writeReg64, hd, sub_res]
  rfl

/-! ## Copies into the buffer -/

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q783.ChNohwBase
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: instruction steps in the `Vw`/`mk` style
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only instructions as data -/

theorem ne31 {d : BitVec 5} (h : (d != 31#5) = true) : (d == 31#5) = false := by
  simpa using h

theorem op_exec (o : Op) (h : o.ok = true) (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure o.instr (mk E V pc) = mk E (o.f V) (pc + 4#64) := by
  cases o with
  | movw d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have z : (mk E V pc).readReg .W32 .xzr = 0#64 := rfl
    have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL 0 = zx (lo32 (V.r m)) := by
      show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL 0) = _
      rw [lo32_zx_q809l]; simp [shift32]
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, z, r32 E V pc m (ne31 h.2), s,
      evalLogical, BitVec.zero_or, Bool.false_eq_true, if_false]
    rw [w32 E V pc (pc + 4#64) d _ (ne31 h.1) rfl]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [lo32, zx, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega
  | lsr32 d n =>
    simp only [Op.ok, Bool.and_eq_true] at h
    simp only [Op.instr, Op.f, execInstPure, execBitfield, r64_q809l E V pc n (ne31 h.2), evalBitfield]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | movz d imm =>
    simp only [Op.ok] at h
    simp only [Op.instr, Op.f, execInstPure, execMoveWide]
    rw [w64 E V pc (pc + 4#64) d _ (ne31 h) rfl]
    simp
  | addi d n imm =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_addi64 E V pc (pc + 4#64) d n (ne31 h.1) (ne31 h.2) rfl imm
  | subi d n imm =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_subi64 E V pc (pc + 4#64) d n (ne31 h.1) (ne31 h.2) rfl imm
  | add32 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_add32 E V pc (pc + 4#64) d n m (ne31 h.1.1) (ne31 h.1.2) (ne31 h.2) rfl 0 _
      (by simp)
  | addLsr d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSR 32 = V.r m >>> 32 := rfl
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalAddSub, Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | addLsl d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSL 32 = V.r m <<< 32 := rfl
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalAddSub, Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | add64 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_add64 E V pc (pc + 4#64) d n m (ne31 h.1.1) (ne31 h.1.2) (ne31 h.2) rfl
  | eor64 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
      show V.r m <<< (0 % 64) = V.r m
      exact BitVec.shiftLeft_zero _
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalLogical, Bool.false_eq_true, if_false]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | eor32 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL 0 = zx (lo32 (V.r m)) := by
      show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL 0) = _
      rw [lo32_zx_q809l]; simp [shift32]
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, r32 E V pc n (ne31 h.1.2),
      r32 E V pc m (ne31 h.2), s, evalLogical, Bool.false_eq_true, if_false]
    rw [w32 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl]
    congr 3
    have e : zx (lo32 (V.r n)) ^^^ zx (lo32 (V.r m)) = zx (lo32 (V.r n) ^^^ lo32 (V.r m)) :=
      (BitVec.setWidth_xor ..).symm
    rw [e, show BitVec.truncate 32 (zx (lo32 (V.r n) ^^^ lo32 (V.r m))) = _ from lo32_zx_q809l _]
    exact lo32_zx_q809l _
  | neg d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have z : (mk E V pc).readReg .W64 .xzr = 0#64 := rfl
    have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
      show V.r m <<< (0 % 64) = V.r m
      exact BitVec.shiftLeft_zero _
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, z, r64_q809l E V pc m (ne31 h.2), s,
      evalAddSub, Bool.false_eq_true, if_false, if_true, subc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | addSp d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
    have e : extendVal .W64 ((mk E V pc).readReg64 (.gpr m)) .UXTX 0 = V.r m := by
      show extendVal .W64 ((mk E V pc).readReg .W64 (.gpr m)) .UXTX 0 = _
      rw [r64_q809l E V pc m (ne31 h.2)]
      simp [extendVal]
    simp only [Op.instr, Op.f, execInstPure, execAddSubExt, r, e, evalAddSub,
      Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | nop => rfl

theorem op_cov (o : Op) : isDitCovered o.instr = true ∧ (∀ s s' : State, instEffectsBase s s' o.instr = []) ∧
    o.instr ≠ .system false 0#16 := by
  cases o <;> exact ⟨rfl, fun _ _ => rfl, by simp [Op.instr]⟩

/-- Run a block of register-only instructions. -/
theorem kops {E : Bool → State} (hR : Run E s₀) (l : List Op) (hok : l.all Op.ok = true)
    (o : Nat) (pcv : BitVec 64) {V : Bool → Vw}
    (hdec : ∀ n (h : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 * l.length ≤ 0xe000 ∧ 0x197c ≤ o) (h4 : o % 4 = 0)
    (hc : ∀ b, Code (V b).m)
    (hra : ∀ b n, n < l.length → pcv + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (fun b => mk (E b) (l.foldl (fun V op => op.f V) (V b))
      (pcv + BitVec.ofNat 64 (4 * l.length))) Q)
    (hsp : ∀ op ∈ l, ∀ W : Vw, (op.f W).sp = W.sp ∧ (op.f W).m = W.m) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  induction l generalizing pcv o V with
  | nil => simpa using h
  | cons op l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hok
    have c := op_cov op
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have hs := hsp op List.mem_cons_self
    refine kpure_q809l hR (fun b => op.f (V b)) pcv (pcv + 4#64) o op.instr (by simpa using d0) hc
      (fun b => by have := hra b 0 (by simp); simpa using this)
      (fun b => op_exec op hok.1 _ _ _) ?_ ha (by simp at ho; omega) h4 c.2.2 c.1 c.2.1
      (fun b hb => by rw [(hs (V b)).1]; exact hb)
    refine ih hok.2 (o + 4) (pcv + 4#64) (fun n hn => ?_) ?_ (by simp at ho; omega) (by omega)
      (fun b => by rw [(hs (V b)).2]; exact hc b) (fun b n hn => ?_) ?_
      (fun op' h' => hsp op' (List.mem_cons_of_mem _ h'))
    · have := hdec (n + 1) (by simpa using hn)
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) from by omega]
      simpa using this
    · rw [ha, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        Nat.add_assoc]
    · have := hra b (n + 1) (by simpa using hn)
      rwa [show pcv + BitVec.ofNat 64 (4 * (n + 1)) = pcv + 4#64 + BitVec.ofNat 64 (4 * n) from by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
    · have e : pcv + 4#64 + BitVec.ofNat 64 (4 * l.length)
          = pcv + BitVec.ofNat 64 (4 * (op :: l).length) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [e]
      simpa using h

theorem dec_ops (o : Nat) (l : List Op)
    (h : (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun op => some op.instr)) :
    ∀ n (hn : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

theorem op_sp_m : ∀ (op : Op) (W : Vw), (op.f W).sp = W.sp ∧ (op.f W).m = W.m := by
  intro op W; cases op <;> exact ⟨rfl, rfl⟩

/-! ## Memory instructions -/

theorem kldpX {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 8 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (V b).m.read64 ea = v1 b) (hv2 : ∀ b, (V b).m.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 8 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (ea + 8#64) 8 = true := hr2
  have rs : ∀ b (a : BitVec 64), (mk (E b) (V b) pcv).mem.readSized .X64 false a
      = (V b).m.read64 a := fun _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memRead ea 8, .memRead (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rs b, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem kstpX {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (r1 r2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hv1 : ∀ b, (V b).r r1 = v1 b) (hv2 : ∀ b, (V b).r r2 = v2 b)
    (hw1 : ∀ b, RwN (V b).m ea 8) (hw2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hm : ∀ b, m' b = ((V b).m.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 8 = true := fun b => canWrite_rw_q809l (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 8#64) 8 = true :=
    fun b => canWrite_rw_q809l (hw2 b)
  have rv : ∀ b (j : BitVec 5), (j == 31#5) = false →
      (mk (E b) (V b) pcv).readReg64 (.gpr j) = (V b).r j := fun b j hj => r64_q809l _ _ _ j hj
  have wz : ∀ (mm : Memory) (a x : BitVec 64), mm.writeSized .X64 a x = mm.write64 a x :=
    fun _ _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execStp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rv b r1 h1, rv b r2 h2, wz, hv1 b, hv2 b,
      hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `ldp x_d1, x_d2, [sp], #off`. -/
theorem kldpPost {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hsp' : ∀ b, (V b).sp = sp) (hsp : (sp &&& 0b1111#64) = 0#64)
    (hr1 : ∀ b, (V b).m.canRead sp 8 = true) (hr2 : ∀ b, (V b).m.canRead (sp + 8#64) 8 = true)
    (hv1 : ∀ b, (V b).m.read64 sp = v1 b) (hv2 : ∀ b, (V b).m.read64 (sp + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setSp (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) (sp + off)) pc') Q)
    (hspf : ∀ b, sp.toNat ≤ (s₀ b).sp.toNat → (sp + off).toNat ≤ (s₀ b).sp.toNat)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.PostIndex .sp off)
      = (sp, some (.sp, sp + off)) := fun b => by
    show ((V b).sp, some (Reg.sp, (V b).sp + off)) = _
    rw [hsp' b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.PostIndex .sp off) = true := by
    intro b
    show (((V b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp' b, hsp]; rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead sp 8 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (sp + 8#64) 8 = true := hr2
  have rs : ∀ b (a : BitVec 64), (mk (E b) (V b) pcv).mem.readSized .X64 false a
      = (V b).m.read64 a := fun _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memRead sp 8, .memRead (sp + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
    (fun b hb => hspf b (by rw [← hsp' b]; exact hb))
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rs b, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## Other register and control instructions -/

theorem ex_cbnz (E : State) (V : Vw) (pc off : BitVec 64) (n : BitVec 5) (h : (n == 31#5) = false)
    (tgt : BitVec 64) (ht : tgt = if V.r n = 0#64 then pc + 4#64 else pc + off) :
    execInstPure (.cbz .W64 true (.gpr n) off) (mk E V pc) = mk E V tgt := by
  have e : (mk E V pc).readReg .W64 (.gpr n) = V.r n := r64_q809l E V pc n h
  by_cases z : V.r n = 0#64
  · rw [if_pos z] at ht
    simp only [execInstPure, e, z, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true,
      if_true, if_false, ht]
    rfl
  · rw [if_neg z] at ht
    have z' : (V.r n == 0#64) = false := by simpa using z
    simp only [execInstPure, e, z', if_true, ht]
    rfl

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwRound
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: the ten double rounds (`0x1009060 .. 0x10091e4`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem RaOut.seg (h : RaOut s₀) (pc : BitVec 64) (len : Nat) (h1 : 0x1008fe0 ≤ pc.toNat)
    (h2 : pc.toNat + 4 * len ≤ 0x1009360) :
    ∀ b n, n < len → pc + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30 := by
  intro b n hn
  have e := toNat_add_of_q809l pc (4 * n) (by omega)
  exact h _ (by omega) (by omega) b

theorem RaOut.at (h : RaOut s₀) (pc : BitVec 64) (h1 : 0x1008fe0 ≤ pc.toNat := by decide)
    (h2 : pc.toNat < 0x1009360 := by decide) : ∀ b, pc ≠ (s₀ b).regs.read 30 := h pc h1 h2

theorem iter_inner (n : Nat) (x : List (BitVec 32)) :
    Q772.iter n (innerBlock x) = Q772.iter (n + 1) x := by
  induction n with
  | zero => simp [Q772.iter]
  | succ n ih => rw [iter_succ, ih, ← iter_succ]

theorem blk_zx (is : List Instr) (hw : is.all wok = true) (s : State) (j : BitVec 5)
    (hj : ∃ i ∈ is, wd i = j) : (blk is s).regs.read j = zx (lo32 ((blk is s).regs.read j)) := by
  induction is generalizing s with
  | nil => simp at hj
  | cons i is ih =>
    rw [List.all_cons, Bool.and_eq_true] at hw
    have hb : blk (i :: is) s = blk is (execInstPure i s) := rfl
    rw [hb]
    by_cases h : ∃ i' ∈ is, wd i' = j
    · exact ih hw.2 _ h
    · have hi : wd i = j := by
        obtain ⟨i', hi', e⟩ := hj
        rcases List.mem_cons.mp hi' with rfl | h'
        · exact e
        · exact absurd ⟨i', h', e⟩ h
      have K := blk_keep is hw.2 (execInstPure i s)
      have o := K.other j (fun i' hi' e => h ⟨i', hi', e⟩)
      rw [o, wexec i hw.1 s]
      show (s.regs.write (wd i) _).read j = zx (lo32 ((s.regs.write (wd i) _).read j))
      rw [read_write_q809l, if_pos hi.symm]
      show zx _ = zx (lo32 (zx _))
      rw [lo32_zx_q809l]

theorem blk_mk {is : List Instr} {E : State} {V : Vw} {pc : BitVec 64} {T : State}
    (K : Keep is (mk E V pc) T) : T = mk E ⟨T.regs.regs, V.sp, V.ps, V.m, V.v⟩ T.pc := by
  obtain ⟨mem, sp, vregs, status, tp, fpsr, dit, excl, os, pstate, -, -, -⟩ := K
  cases T
  simp only [mk] at mem sp vregs status tp fpsr dit excl os pstate ⊢
  subst mem sp vregs status tp fpsr dit excl os pstate
  rfl

theorem nbody_dest : ∀ i ∈ nbody, wd i ∈ wregs := by
  have : nbody.all (fun i => decide (wd i ∈ wregs)) = true := by decide +kernel
  intro i hi
  simpa using List.all_eq_true.mp this i hi

theorem nbody_all : ∀ j ∈ wregs, ∃ i ∈ nbody, wd i = j := by
  have : wregs.all (fun j => nbody.any (fun i => wd i == j)) = true := by decide +kernel
  intro j hj
  have := List.all_eq_true.mp this j hj
  simpa using this

theorem nv_set4 (r : BitVec 5 → BitVec 64) (x : BitVec 64) : nv (set r 4#5 x) = nv r := by
  simp (config := { decide := true }) only [nv, nvec, Poly.set, if_false]

/-- The double-round loop. -/
theorem rounds {E : Bool → State} (hR : Run E s₀) (hra : RaOut s₀) :
    ∀ c (V : Bool → Vw), 1 ≤ c → c ≤ 10 → (∀ b, (V b).r 4#5 = BitVec.ofNat 64 c) →
      (∀ b, Code (V b).m) →
      (∀ T : Bool → Vw, (∀ b, RDone (V b) c (T b)) → Reach k s₀ (fun b => mk (E b) (T b) 0x10091e8#64) Q) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x1009060#64) Q := by
  intro c
  induction c with
  | zero => intro V h; omega
  | succ c ih =>
    intro V _ hc10 h4 hc hQ
    -- sub x4, x4, #1
    refine kops hR [.subi 4#5 4#5 1#12] (by decide) 0x8060 0x1009060#64 (dec_ops _ _ (by decide +kernel))
      (by decide) (by decide) (by decide) hc (hra.seg _ 1 (by decide) (by decide)) ?_
      (fun op h => op_sp_m op)
    simp only [List.foldl, Op.f, List.length_cons, List.length_nil]
    obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => setR (V b) 4#5 ((V b).r 4#5 - (1#12).zeroExtend 64) :=
      ⟨_, rfl⟩
    rw [show (fun b => mk (E b) (setR (V b) 4#5 ((V b).r 4#5 - (1#12).zeroExtend 64))
      (0x1009060#64 + BitVec.ofNat 64 (4 * (0 + 1)))) = fun b => mk (E b) (V1 b) 0x1009064#64 by
        rw [hV1]; rfl]
    have x4_1 : ∀ b, (V1 b).r 4#5 = BitVec.ofNat 64 c := fun b => by
      rw [hV1]; simp only [setR_r, Poly.set, if_true, h4 b]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : c < 2 ^ 64 := by omega
      show (2 ^ 64 - 1 + (c + 1) % 2 ^ 64) % 2 ^ 64 = c % 2 ^ 64
      omega
    have hc1 : ∀ b, Code (V1 b).m := fun b => by rw [hV1]; exact hc b
    -- the double round
    refine stepBlk nbody nbody_wok 0x1009064#64 0x8064 (dec_of (by decide +kernel)) rfl
      (by decide) (by decide) (fun b => ⟨hc1 b, hR.status b, hR.dit b⟩) (fun _ => rfl)
      (hra.seg _ 96 (by decide) (by decide)) ?_
    have K : ∀ b, Keep nbody (mk (E b) (V1 b) 0x1009064#64) (blk nbody (mk (E b) (V1 b) 0x1009064#64)) :=
      fun b => blk_keep _ nbody_wok _
    obtain ⟨V2, hV2⟩ : ∃ V2 : Bool → Vw, V2 = fun b =>
        (⟨(blk nbody (mk (E b) (V1 b) 0x1009064#64)).regs.regs, (V1 b).sp, (V1 b).ps, (V1 b).m,
          (V1 b).v⟩ : Vw) := ⟨_, rfl⟩
    have eT : (fun b => blk nbody (mk (E b) (V1 b) 0x1009064#64)) = fun b => mk (E b) (V2 b) 0x10091e4#64 := by
      funext b
      rw [blk_mk (K b), (K b).pc, hV2]
      rfl
    rw [eT]
    have r2 : ∀ b j, (V2 b).r j = (blk nbody (mk (E b) (V1 b) 0x1009064#64)).regs.read j :=
      fun b j => by rw [hV2]; rfl
    have one : ∀ b, RDone (V b) 1 (V2 b) → (V2 b).r 4#5 = BitVec.ofNat 64 c := fun b _ => by
      rw [r2, (K b).other 4#5 (fun i hi e => by
        have := nbody_dest i hi; rw [e] at this; exact absurd this (by decide))]
      exact x4_1 b
    have rd : ∀ b, nv (V2 b).r = Q772.iter 1 (nv (V b).r) ∧ (∀ j ∈ wregs, (V2 b).r j = zx (lo32 ((V2 b).r j))) ∧
        (∀ j, j ∉ wregs → j ≠ 4#5 → (V2 b).r j = (V b).r j) ∧ (V2 b).sp = (V b).sp ∧ (V2 b).m = (V b).m ∧
        (V2 b).ps = (V b).ps ∧ (V2 b).v = (V b).v := by
      intro b
      refine ⟨?_, fun j hj => ?_, fun j hj h4' => ?_, by rw [hV2, hV1]; rfl, by rw [hV2, hV1]; rfl,
        by rw [hV2, hV1]; rfl, by rw [hV2, hV1]; rfl⟩
      · have v := (K b).view
        have e1 : nv (V2 b).r = nvec (view (blk nbody (mk (E b) (V1 b) 0x1009064#64)).regs) := by
          rw [hV2]; rfl
        have e2 : view (mk (E b) (V1 b) 0x1009064#64).regs = fun j => lo32 ((V1 b).r j) := rfl
        rw [e1, v, nbody_eq, e2, show Q772.iter 1 (nv (V b).r) = innerBlock (nv (V b).r) by
          simp [Q772.iter]]
        congr 1
        show nv (V1 b).r = nv (V b).r
        rw [hV1]; exact nv_set4 _ _
      · rw [r2]; exact blk_zx nbody nbody_wok _ j (nbody_all j hj)
      · rw [r2, (K b).other j (fun i hi e => hj (e ▸ nbody_dest i hi))]
        show (V1 b).r j = _
        rw [hV1]; simp only [setR_r, Poly.set, if_neg h4']
    have x42 : ∀ b, (V2 b).r 4#5 = BitVec.ofNat 64 c := fun b => by
      rw [r2, (K b).other 4#5 (fun i hi e => by
        have := nbody_dest i hi; rw [e] at this; exact absurd this (by decide))]
      exact x4_1 b
    have dcb : decode (word 0x81e4) = some (.cbz .W64 true (.gpr 4#5) 0xfffffffffffffe7c#64) := by
      decide +kernel
    -- cbnz x4
    by_cases hc0 : c = 0
    · subst hc0
      refine kpure_q809l hR (fun b => V2 b) 0x10091e4#64 0x10091e8#64 0x81e4 _ dcb
        (fun b => by rw [(rd b).2.2.2.2.1]; exact hc b) (hra.at _)
        (fun b => ex_cbnz _ _ _ _ _ rfl _ (by rw [x42 b]; rfl)) ?_
      exact hQ V2 (fun b => ⟨x42 b, (rd b).1, (rd b).2.1, (rd b).2.2.1, (rd b).2.2.2.1, (rd b).2.2.2.2.1,
        (rd b).2.2.2.2.2.1, (rd b).2.2.2.2.2.2⟩)
    · refine kpure_q809l hR (fun b => V2 b) 0x10091e4#64 0x1009060#64 0x81e4 _ dcb
        (fun b => by rw [(rd b).2.2.2.2.1]; exact hc b) (hra.at _)
        (fun b => ex_cbnz _ _ _ _ _ rfl _ (by
          rw [x42 b, if_neg]
          · rfl
          · intro e
            have := congrArg BitVec.toNat e
            rw [BitVec.toNat_ofNat] at this
            simp at this; omega)) ?_
      refine ih V2 (by omega) (by omega) x42 (fun b => by rw [(rd b).2.2.2.2.1]; exact hc b)
        (fun T hT => hQ T (fun b => ?_))
      obtain ⟨v1, z1, o1, s1, m1, p1, w1⟩ := rd b
      refine ⟨(hT b).x4, ?_, (hT b).zx, fun j hj h4' => ((hT b).oth j hj h4').trans (o1 j hj h4'),
        (hT b).sp.trans s1, (hT b).m.trans m1, (hT b).ps.trans p1, (hT b).v.trans w1⟩
      rw [(hT b).vec, v1, show Q772.iter 1 (nv (V b).r) = innerBlock (nv (V b).r) by
        simp [Q772.iter], iter_inner]

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwSpec
/-!
# q783 `ChaCha20_ctr32_nohw`: words, bytes and the RFC 8439 encryption
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

theorem toNat_pk (a b : BitVec 32) : (pk a b).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  unfold pk
  rw [toNat_append']
  omega

theorem lo32_pk (a b : BitVec 32) : lo32 (pk a b) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_lo32, toNat_pk]
  have := a.isLt
  omega

theorem hi_pk (a b : BitVec 32) : pk a b >>> 32 = zx b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_pk, toNat_zx, Nat.shiftRight_eq_div_pow]
  have := a.isLt
  omega

theorem merge (a b : BitVec 32) (y : BitVec 64) :
    zx a + ((zx b + (y >>> 32)) <<< 32) = pk a (b + lo32 (y >>> 32)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_pk, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, toNat_zx, toNat_zx,
    BitVec.toNat_add, toNat_lo32, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := a.isLt
  have := b.isLt
  have := y.isLt
  omega

theorem pk_inc (a b : BitVec 32) (h : a.toNat + 1 < 2 ^ 32) :
    pk a b + (1#12).zeroExtend 64 = pk (a + 1#32) b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_pk, toNat_pk, BitVec.toNat_add]
  have := b.isLt
  show (a.toNat + 2 ^ 32 * b.toNat + 1) % 2 ^ 64 = (a.toNat + 1) % 2 ^ 32 + 2 ^ 32 * b.toNat
  omega

/-! ## The encryption, one block at a time -/

theorem enc_cons (key nonce P : List (BitVec 8)) (ctr : BitVec 32) (hP : P ≠ []) :
    chacha20Encrypt key ctr nonce P =
      xorBytes (P.take 64) (chacha20Block key ctr nonce) ++
        chacha20Encrypt key (ctr + 1#32) nonce (P.drop 64) := by
  unfold chacha20Encrypt
  generalize chacha20Block = F
  have hl : 0 < P.length := List.length_pos_iff.mpr hP
  have e : (P.length + 63) / 64 = ((P.drop 64).length + 63) / 64 + 1 := by
    rw [List.length_drop]; omega
  rw [e, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have c0 : ctr + BitVec.ofNat 32 0 = ctr := BitVec.add_zero _
  rw [Nat.mul_zero, List.drop_zero, c0]
  congr 1
  unfold List.flatMap
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [List.drop_drop, show 64 * (j + 1) = 64 + 64 * j by omega, BitVec.add_assoc]
  congr 3
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem xorBytes_len (xs ks : List (BitVec 8)) (h : xs.length ≤ ks.length) :
    (xorBytes xs ks).length = xs.length := by
  simp [xorBytes, List.length_zipWith]; omega

/-- The block output from the final words. -/
theorem block_eq (key nonce : List (BitVec 8)) (ctr : BitVec 32) :
    chacha20Block key ctr nonce =
      serialize (List.zipWith (· + ·) (Q772.iter 10 (initState key ctr nonce)) (initState key ctr nonce)) := rfl

theorem serialize_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    serialize (w :: ws) = le4 w ++ serialize ws := by
  simp [serialize, le4]

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwEpi
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: the context, the frame and the two epilogues
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.code' (X : Cx E F lo out inp n) {b : Bool} {m : Memory}
    (w : Wrote (Ar F lo out n) (E b).mem m) : Code m :=
  code_wrote_q809l (X.code b) w (fun x hx => by
    rcases hx with h | h
    · exact X.rwo b x h
    · exact X.srw b x h)

theorem epi_dec1 : ∀ j (h : j < epiL.length), decode (word (0x829c + 4 * j)) = some epiL[j] :=
  dec_of (by decide +kernel)

theorem epi (X : Cx E F lo out inp n) (o : Nat) (ho : o = 0x829c ∨ o = 0x8330)
    (hdec : ∀ j (h : j < epiL.length), decode (word (o + 4 * j)) = some epiL[j])
    (V : Bool → Vw) (hF : ∀ b, Frm (E b) F lo out n (V b)) (P : Bool → Memory → Prop)
    (hP : ∀ b, P b (V b).m) :
    Reach k E (fun b => mk (E b) (V b) (BitVec.ofNat 64 (0x1001000 + o + 4 * 0)))
      (fun T => ∀ b, Ret (Ar F lo out n) (E b) (T b) ∧ P b (T b).mem) := by
  have hR := X.hR
  have hra : ∀ j, j < 8 → ∀ b, BitVec.ofNat 64 (0x1001000 + o + 4 * j) ≠ (E b).regs.read 30 := by
    intro j hj
    refine X.ra _ ?_ ?_ <;> rw [BitVec.toNat_ofNat] <;> rcases ho with rfl | rfl <;> omega
  have pcs : ∀ j, BitVec.ofNat 64 (0x1001000 + o) + BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 (0x1001000 + o + 4 * j) := by
    intro j; rw [← BitVec.ofNat_add]
  have ho4 : ∀ j, j < 8 → o + 4 * j + 4 ≤ 0xe000 ∧ (o + 4 * j + 4 ≤ 0x704 ∨ 0x197c ≤ o + 4 * j) := by
    intro j hj; rcases ho with rfl | rfl <;> omega
  have h4 : ∀ j, (o + 4 * j) % 4 = 0 := by intro j; rcases ho with rfl | rfl <;> omega
  have hpc : ∀ j, BitVec.ofNat 64 (0x1001000 + o + 4 * j) = BitVec.ofNat 64 (0x1001000 + (o + 4 * j)) := by
    intro j; rw [Nat.add_assoc]
  have nxt : ∀ j, BitVec.ofNat 64 (0x1001000 + o + 4 * j) + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4 * (j + 1)) := by
    intro j; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1
  have rd : ∀ b (c : Nat), c + 8 ≤ 160 → (V b).m.canRead (F + BitVec.ofNat 64 c) 8 = true :=
    fun b c h => canRead_rwN_q809l (X.frw_q809l (hF b).w c 8 h)
  have sv : ∀ b q, q < 12 → (V b).m.read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav (E b) q :=
    fun b => (hF b).sv
  have x29 : ∀ b, (V b).r 29#5 = F + 64#64 := fun b => (hF b).x29
  have e16 : ∀ c, F + 64#64 + BitVec.ofNat 64 c = F + BitVec.ofNat 64 (64 + c) := fun c => Cx.fadd_q809l 64 c F
  have e8 : ∀ c, F + BitVec.ofNat 64 c + 8#64 = F + BitVec.ofNat 64 (c + 8) := fun c => Cx.fadd_q809l c 8 F
  -- ldp x19, x20, [x29, #16]
  have d0 := hdec 0 (by simp [epiL])
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 0)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (0 + 1))) (o + 4 * 0) 19#5 20#5 29#5 0x10#64 (F + BitVec.ofNat 64 80) (fun b => sav (E b) 2)
    (fun b => sav (E b) 3) d0 (fun b => X.code' (hF b).w) (hra 0 (by decide)) rfl rfl rfl
    (fun b => by rw [x29 b]; exact e16 16) (fun b => rd b 80 (by omega))
    (fun b => by rw [e8]; exact rd b 88 (by omega)) (fun b => sv b 2 (by omega))
    (fun b => by rw [e8]; exact sv b 3 (by omega)) ?_ (hpc 0) (nxt 0).symm (ho4 0 (by omega)) (h4 0)
  -- add sp, sp, #0x40
  have d1 := hdec 1 (by simp [epiL])
  refine kpure_q809l hR (fun b => setSp (setR (setR (V b) 19#5 (sav (E b) 2)) 20#5 (sav (E b) 3)) (F + 64#64))
    (BitVec.ofNat 64 (0x1001000 + o + 4 * 1)) (BitVec.ofNat 64 (0x1001000 + o + 4 * 1) + 4#64) (o + 4 * 1) _ d1 (fun b => X.code' (hF b).w) (hra 1 (by decide))
    (fun b => by
      show execInstPure (.addSubImm .W64 .ADD .sp .sp 0x40#12 false) _ = _
      rw [ex_addsp_q809l]
      simp only [setR_sp, (hF b).sp]
      rfl) ?_ (hpc 1) (ho4 1 (by omega)) (h4 1) (by decide) rfl (fun _ _ => rfl)
    (fun b h => by
      show (F + 64#64).toNat ≤ (E b).sp.toNat
      rw [X.sp b, toNat_add_of_q809l F 64 (by have := X.fsz; omega), toNat_add_of_q809l F 160 (by have := X.fsz; omega)]
      omega)
  rw [nxt 1]
  -- ldp x21, x22 / x23, x24 / x25, x26 / x27, x28
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 2)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (2 + 1))) (o + 4 * 2) 21#5 22#5 29#5 0x20#64 (F + BitVec.ofNat 64 96) (fun b => sav (E b) 4)
    (fun b => sav (E b) 5) (hdec 2 (by simp [epiL])) (fun b => X.code' (hF b).w) (hra 2 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 32)
    (fun b => rd b 96 (by omega))
    (fun b => by rw [e8]; exact rd b 104 (by omega)) (fun b => sv b 4 (by omega))
    (fun b => by rw [e8]; exact sv b 5 (by omega)) ?_ (hpc 2) (nxt 2).symm (ho4 2 (by omega)) (h4 2)
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 3)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (3 + 1))) (o + 4 * 3) 23#5 24#5 29#5 0x30#64 (F + BitVec.ofNat 64 112) (fun b => sav (E b) 6)
    (fun b => sav (E b) 7) (hdec 3 (by simp [epiL])) (fun b => X.code' (hF b).w) (hra 3 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 48)
    (fun b => rd b 112 (by omega))
    (fun b => by rw [e8]; exact rd b 120 (by omega)) (fun b => sv b 6 (by omega))
    (fun b => by rw [e8]; exact sv b 7 (by omega)) ?_ (hpc 3) (nxt 3).symm (ho4 3 (by omega)) (h4 3)
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 4)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (4 + 1))) (o + 4 * 4) 25#5 26#5 29#5 0x40#64 (F + BitVec.ofNat 64 128) (fun b => sav (E b) 8)
    (fun b => sav (E b) 9) (hdec 4 (by simp [epiL])) (fun b => X.code' (hF b).w) (hra 4 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 64)
    (fun b => rd b 128 (by omega))
    (fun b => by rw [e8]; exact rd b 136 (by omega)) (fun b => sv b 8 (by omega))
    (fun b => by rw [e8]; exact sv b 9 (by omega)) ?_ (hpc 4) (nxt 4).symm (ho4 4 (by omega)) (h4 4)
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 5)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (5 + 1))) (o + 4 * 5) 27#5 28#5 29#5 0x50#64 (F + BitVec.ofNat 64 144) (fun b => sav (E b) 10)
    (fun b => sav (E b) 11) (hdec 5 (by simp [epiL])) (fun b => X.code' (hF b).w) (hra 5 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 80)
    (fun b => rd b 144 (by omega))
    (fun b => by rw [e8]; exact rd b 152 (by omega)) (fun b => sv b 10 (by omega))
    (fun b => by rw [e8]; exact sv b 11 (by omega)) ?_ (hpc 5) (nxt 5).symm (ho4 5 (by omega)) (h4 5)
  -- ldp x29, x30, [sp], #96
  have f64 : F + 64#64 = F + BitVec.ofNat 64 64 := rfl
  refine kldpPost hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 6)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (6 + 1))) (o + 4 * 6) 29#5 30#5 0x60#64 (F + 64#64) (fun b => sav (E b) 0)
    (fun b => sav (E b) 1) (hdec 6 (by simp [epiL])) (fun b => X.code' (hF b).w) (hra 6 (by decide)) rfl rfl
    (fun b => rfl) (by
      have := X.fal
      rw [align_iff] at this ⊢
      rw [toNat_add_of_q809l F 64 (by have := X.fsz; omega)]
      omega)
    (fun b => by rw [f64]; exact rd b 64 (by omega))
    (fun b => by rw [f64, e8]; exact rd b 72 (by omega))
    (fun b => by rw [f64]; exact sv b 0 (by omega))
    (fun b => by rw [f64, e8]; exact sv b 1 (by omega)) ?_
    (fun b h => by
      rw [X.sp b, BitVec.add_assoc]; exact Nat.le_refl _) (hpc 6) (nxt 6).symm (ho4 6 (by omega)) (h4 6)
  -- ret
  have ret : ∀ b, (E b).regs.read 30#5 = sav (E b) 1 := fun b => rfl
  refine kpure_q809l hR _ (BitVec.ofNat 64 (0x1001000 + o + 4 * 7)) ((E false).regs.read 30#5) (o + 4 * 7) _ (hdec 7 (by simp [epiL]))
    (fun b => X.code' (hF b).w) (hra 7 (by decide))
    (fun b => ?_) ?_ (hpc 7) (ho4 7 (by omega)) (h4 7)
  · show execInstPure (.ret (.gpr 30#5)) _ = _
    rw [ex_ret_q809l _ _ _ 30#5 rfl]
    congr 1
    simp (config := { decide := true }) only [setSp_r, setR_r, Poly.set, if_true, if_false]
    exact X.r30 b
  have hi19 : ∀ i : BitVec 5, 18 < i.toNat → i ∈ [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5,
      28#5, 29#5, 30#5, 31#5] := by decide
  refine Reach.done_q809l (fun b => Or.inl ⟨hR.status b, (X.r30 b).symm, ?_⟩) (fun b => ⟨⟨(X.r30 b).symm,
    fun i hi => ?_, ?_, fun j h1 h2 => (hF b).v j h1 h2, rfl, rfl, rfl, rfl, rfl, rfl, (hF b).w⟩, hP b⟩)
  · show F + 64#64 + 0x60#64 = (E b).sp
    rw [X.sp b, BitVec.add_assoc]; rfl
  · have h := hi19 i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rw [show ∀ E V pc i, (mk E V pc).regs.read i = V.r i from fun _ _ _ _ => rfl]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [setSp_r, setR_r, Poly.set, if_true, if_false] <;>
    first | rfl | exact (hF b).r31
  · show F + 64#64 + 0x60#64 = (E b).sp
    rw [X.sp b, BitVec.add_assoc]; rfl

end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwTail
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: the loop invariants and the tail (`0x10092c4`)

Both are stated on register and stack contents only (`LH`, `TL`), so the NEON function, which
branches to `0x1009018` (at `0x100ab34`) and to `0x10092c4` (at `0x10098d0`), can reuse them.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem initState_eq (K N : List (BitVec 8)) (c : BitVec 32) : initState K c N =
    [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32, leWord K 0, leWord K 1, leWord K 2,
      leWord K 3, leWord K 4, leWord K 5, leWord K 6, leWord K 7, c, leWord N 0, leWord N 1,
      leWord N 2] := rfl

theorem st16 (S : List (BitVec 32)) (h : S.length = 16) :
    S = [S.getD 0 0, S.getD 1 0, S.getD 2 0, S.getD 3 0, S.getD 4 0, S.getD 5 0, S.getD 6 0,
      S.getD 7 0, S.getD 8 0, S.getD 9 0, S.getD 10 0, S.getD 11 0, S.getD 12 0, S.getD 13 0,
      S.getD 14 0, S.getD 15 0] := by
  match S, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ => rfl

theorem initState_len (K N : List (BitVec 8)) (c : BitVec 32) : (initState K c N).length = 16 := by
  simp [initState, leWords, constants]

theorem iter_len (n : Nat) (S : List (BitVec 32)) (h : S.length = 16) : (Q772.iter n S).length = 16 := by
  induction n with
  | zero => simpa [Q772.iter] using h
  | succ n ih => rw [iter_succ]; simp only [innerBlock, qround, List.length_set]; exact ih

/-- The merged keystream from the registers after the final additions. -/
theorem ks_regs (R S : List (BitVec 32)) (hR : R.length = 16) (hS : S.length = 16) (q : Nat) (hq : q < 8) :
    sw (List.zipWith (· + ·) R S) q = pk (R.getD (2 * q) 0 + S.getD (2 * q) 0) (R.getD (2 * q + 1) 0 + S.getD (2 * q + 1) 0) := by
  rw [st16 R hR, st16 S hS]
  obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | rfl

theorem sreg_ok : ∀ j ∈ sreg, j ∉ wregs ∧ j ≠ 4#5 ∧ j ≠ 2#5 := by decide

theorem ks_q (a b y : BitVec 64) (ra rb s0 s1 : BitVec 32) (ha : lo32 a = ra) (hb : b = zx rb)
    (hy : y = pk s0 s1) : zx (lo32 a + lo32 y) + ((b + (y >>> 32)) <<< 32) = pk (ra + s0) (rb + s1) := by
  subst ha hb hy
  rw [merge, lo32_pk, hi_pk, lo32_zx_q809l]

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem adr_eq (A : BitVec 64) (j : Nat) (hj : j < 8) : adr A j = A + BitVec.ofNat 64 (8 * j) := by
  obtain _|_|_|_|_|_|_|_|j := j
  all_goals first
    | omega
    | rfl
    | (show A = _; simp)
    | (show A + BitVec.ofNat 64 _ + BitVec.ofNat 64 8 = _; rw [Cx.fadd_q809l])

theorem rd_wpre (m : Memory) (O : BitVec 64) (D : Nat → BitVec 64) (k : Nat) (hk : k < 64) :
    ∀ t, t ≤ 8 → (wpre m O D t).read8 (O + BitVec.ofNat 64 k) =
      if k / 8 < t then (D (k / 8)).extractLsb' (8 * (k % 8)) 8 else m.read8 (O + BitVec.ofNat 64 k) := by
  intro t ht
  induction t with
  | zero => simp [wpre]
  | succ t ih =>
    show ((wpre m O D t).write64 (adr O t) (D t)).read8 _ = _
    rw [adr_eq _ _ (by omega)]
    by_cases e : k / 8 = t
    · have ea : O + BitVec.ofNat 64 k = O + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 (k % 8) := by
        rw [Cx.fadd_q809l]; congr 2; omega
      rw [ea, read8_write64_in_q809l _ _ _ _ (by omega), if_pos (by omega), e]
    · rw [read8_write64_off_q809l _ _ _ _ (off_of_out O (8 * t) 8 k (by omega) (by omega) (by omega)), ih (by omega)]
      by_cases h2 : k / 8 < t
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem ser_get (L : List (BitVec 32)) : ∀ k, k < 4 * L.length →
    (serialize L).getD k 0 = (L.getD (k / 4) 0).extractLsb' (8 * (k % 4)) 8 := by
  induction L with
  | nil => intro k hk; simp at hk
  | cons w ws ih =>
    intro k hk
    rw [serialize_cons]
    by_cases h4 : k < 4
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [le4]; omega)]
      simp [le4, h4, Nat.div_eq_of_lt h4, Nat.mod_eq_of_lt h4]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [le4]; omega)]
      simp only [le4, List.length_map, List.length_range]
      rw [← List.getD_eq_getElem?_getD, ih (k - 4) (by simp at hk; omega)]
      have e1 : k / 4 = (k - 4) / 4 + 1 := by omega
      have e2 : k % 4 = (k - 4) % 4 := by omega
      rw [e1, e2]; rfl

theorem blk_len (key nonce : List (BitVec 8)) (c : BitVec 32) : (chacha20Block key c nonce).length = 64 := by
  have hs : ∀ l, (serialize l).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons w ws ih => rw [serialize_cons, List.length_append, ih]; simp [le4]; omega
  rw [block_eq, hs, List.length_zipWith, iter_len _ _ (initState_len _ _ _), initState_len]; rfl

theorem enc_drop (key nonce P : List (BitVec 8)) (ctr : BitVec 32) : ∀ i, 64 * i ≤ P.length →
    (chacha20Encrypt key ctr nonce P).drop (64 * i) = chacha20Encrypt key (ctr + BitVec.ofNat 32 i) nonce (P.drop (64 * i)) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have hne : P.drop (64 * i) ≠ [] := by
      intro e; have := congrArg List.length e; simp at this; omega
    rw [show 64 * (i + 1) = 64 * i + 64 by omega, ← List.drop_drop, ih (by omega), enc_cons _ _ _ _ hne,
      List.drop_left' (xorBytes_len _ _ (by rw [blk_len]; simp) |>.trans (by simp; omega)), List.drop_drop]
    congr 1
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem rbD (m : Memory) (a : BitVec 64) (len j : Nat) (h : j < len) :
    (readBytes m a len).getD j 0 = m.read8 (a + BitVec.ofNat 64 j) := by
  rw [← List.getElem_eq_getD (h := by rw [len_rb]; exact h) 0]
  simp [readBytes]

theorem pk_byte (a b : BitVec 32) (c : Nat) (hc : c < 8) : (pk a b).extractLsb' (8 * c) 8 =
    if c < 4 then a.extractLsb' (8 * c) 8 else b.extractLsb' (8 * (c - 4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold pk
  split
  · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
    rw [if_pos (by omega)]
  · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
    rw [if_neg (by omega)]; congr 1; omega

/-- The bytes of a full block: what the stores do to the output, the input still to come and the
frame. -/
theorem blk_mem (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i : Nat} {V : Vw} (h : Sh (E b) F lo out inp n key nonce P ctr i V) (hge : 64 ≤ n - 64 * i)
    (D : Nat → BitVec 64)
    (hD : ∀ j, j < 8 → D j = sw (ks key nonce (ctr + BitVec.ofNat 32 i)) j ^^^
      V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * i)) j)) :
    Wrote (Ar F lo out n) (E b).mem (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D) ∧
    (∀ q, q < 12 → (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D).read64 (F + BitVec.ofNat 64 (64 + 8 * q))
      = sav (E b) q) ∧
    readBytes (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D) out (64 * (i + 1))
      = (chacha20Encrypt key ctr nonce P).take (64 * (i + 1)) ∧
    readBytes (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D) (inp + BitVec.ofNat 64 (64 * (i + 1))) (n - 64 * (i + 1))
      = P.drop (64 * (i + 1)) := by
  obtain ⟨O, hO⟩ : ∃ O, O = out + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  rw [← hO]
  have hlt := h.lt
  have hon := X.on
  have hin := X.inn
  obtain ⟨A, hA⟩ : ∃ A : BitVec 64 → Prop, A = fun x => ∃ c, c < 64 ∧ x = O + BitVec.ofNat 64 c := ⟨_, rfl⟩
  have Otn : ∀ c, c < 64 → (O + BitVec.ofNat 64 c).toNat = out.toNat + 64 * i + c := fun c hc => by
    rw [hO, Cx.fadd_q809l, toNat_add_of_q809l _ _ (by omega)]; omega
  have Ain : ∀ x, A x → InBuf (out, n) x := fun x hx => by
    rw [hA] at hx; obtain ⟨c, hc, rfl⟩ := hx
    show out.toNat ≤ _ ∧ _ < out.toNat + n
    rw [Otn c hc]; omega
  have WA : ∀ k, k ≤ 8 → Wrote A V.m (wpre V.m O D k) ∧ ∀ j, j < 8 → RwN (wpre V.m O D k) (adr O j) 8 := by
    intro k hk
    have base : ∀ j, j < 8 → RwN V.m (adr O j) 8 := fun j hj c hc => by
      rw [adr_eq _ _ hj, Cx.fadd_q809l]
      exact h.frm.w.isRw (X.rwo b _ (Ain _ (by rw [hA]; exact ⟨_, by omega, rfl⟩)))
    induction k with
    | zero => exact ⟨Wrote.refl_q809l _ _, base⟩
    | succ k ih =>
      have ih := ih (by omega)
      have w := ih.1.trans_q809l (Wrote.w64_q809l (D k) (fun c hc => by
        rw [adr_eq _ _ (by omega), Cx.fadd_q809l, hA]; exact ⟨_, by omega, rfl⟩) (ih.2 k (by omega)))
      exact ⟨w, fun j hj c hc => w.isRw (base j hj c hc)⟩
  have W8 := (WA 8 le_rfl).1
  refine ⟨h.frm.w.trans_q809l (W8.mono fun x hx => Or.inl (Ain x hx)), fun q hq => ?_, ?_, ?_⟩
  · show (wpre V.m O D 8).read64 _ = _
    rw [read64_congr_q809l (P := fun x => ¬ A x) (fun x hx => W8.rd x hx) _ ?_]
    · exact h.frm.sv q hq
    · intro c hc hx
      rw [Cx.fadd_q809l] at hx
      exact X.nso _ (Ain _ hx) (X.stk _ (by omega))
  · show readBytes (wpre V.m O D 8) _ _ = _
    rw [show 64 * (i + 1) = 64 * i + 64 by omega, rb_add, List.take_add, ← hO]
    congr 1
    · rw [← h.outm]
      unfold readBytes
      refine List.map_congr_left fun c hc => W8.rd _ ?_
      have hc := List.mem_range.mp hc
      rw [hA]; rintro ⟨c', hc', e⟩
      have := congrArg BitVec.toNat e
      rw [Otn c' hc', toNat_add_of_q809l _ _ (by omega)] at this; omega
    · have hQ : P.drop (64 * i) ≠ [] := by
        intro e; have := congrArg List.length e; simp [h.plen] at this; omega
      have hQl : 64 ≤ (P.drop (64 * i)).length := by simp [h.plen]; omega
      rw [enc_drop _ _ _ _ i (by rw [h.plen]; omega), enc_cons _ _ _ _ hQ,
        List.take_left' (xorBytes_len _ _ (by rw [blk_len]; simp) |>.trans (by rw [List.length_take]; omega))]
      apply List.ext_getElem
      · rw [len_rb, xorBytes_len _ _ (by rw [blk_len]; simp), List.length_take]; omega
      intro c h1 h2
      rw [len_rb] at h1
      simp only [readBytes, List.getElem_map, List.getElem_range, xorBytes, List.getElem_zipWith]
      rw [rd_wpre _ _ _ c h1 8 le_rfl, if_pos (by omega), hD _ (by omega), BitVec.extractLsb'_xor,
        ext_read64_q809l _ _ _ (by omega), adr_eq _ _ (by omega), Cx.fadd_q809l, Cx.fadd_q809l,
        show 64 * i + (8 * (c / 8) + c % 8) = 64 * i + c by omega]
      have hq : (List.drop (64 * i) P).getD c 0 = V.m.read8 (inp + BitVec.ofNat 64 (64 * i + c)) := by
        rw [← h.inm, rbD _ _ _ _ (by omega), Cx.fadd_q809l]
      have key8 : ∀ L : List (BitVec 32), (sw L (c / 8)).extractLsb' (8 * (c % 8)) 8 =
          (L.getD (c / 4) 0).extractLsb' (8 * (c % 4)) 8 := by
        intro L
        unfold sw
        rw [pk_byte _ _ _ (by omega)]
        split
        · rw [show 2 * (c / 8) = c / 4 by omega, show c % 8 = c % 4 by omega]
        · rw [show 2 * (c / 8) + 1 = c / 4 by omega, show c % 8 - 4 = c % 4 by omega]
      rw [List.getElem_take, List.getElem_eq_getD 0, hq, List.getElem_eq_getD 0, block_eq,
        ser_get _ c (by rw [List.length_zipWith, iter_len _ _ (initState_len _ _ _), initState_len]; omega),
        key8]
      exact BitVec.xor_comm _ _
  · show readBytes (wpre V.m O D 8) _ _ = _
    have e : readBytes (wpre V.m O D 8) (inp + BitVec.ofNat 64 (64 * (i + 1))) (n - 64 * (i + 1)) =
        readBytes V.m (inp + BitVec.ofNat 64 (64 * (i + 1))) (n - 64 * (i + 1)) := by
      unfold readBytes
      refine List.map_congr_left fun c hc => W8.rd _ ?_
      have hc := List.mem_range.mp hc
      rw [hA]; rintro ⟨c', hc', e⟩
      have t1 : (inp + BitVec.ofNat 64 (64 * (i + 1)) + BitVec.ofNat 64 c).toNat = inp.toNat + 64 * (i + 1) + c := by
        rw [Cx.fadd_q809l, toNat_add_of_q809l _ _ (by omega)]; omega
      rcases X.sod with hs | hd
      · have := congrArg BitVec.toNat e
        rw [t1, Otn c' hc'] at this
        simp only at hs; rw [hs] at this; omega
      · refine hd (O + BitVec.ofNat 64 c') ?_ ?_
        · exact Ain _ (by rw [hA]; exact ⟨c', hc', rfl⟩)
        · rw [← e]; show inp.toNat ≤ _ ∧ _ < inp.toNat + n
          rw [t1]; omega
    rw [e, show 64 * (i + 1) = 64 * i + 64 by omega, ← Cx.fadd_q809l, show n - (64 * i + 64) = (n - 64 * i) - 64 by omega]
    rw [← slice_rb _ _ (n - 64 * i) 64 _ (by omega), h.inm, List.drop_drop, List.take_of_length_le]
    simp [h.plen]; omega

theorem sw_ctr (K N : List (BitVec 8)) (c c' : BitVec 32) (q : Nat) (hq : q < 8) (h6 : q ≠ 6) :
    sw (initState K c N) q = sw (initState K c' N) q := by
  rw [initState_eq, initState_eq]
  obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | rfl

theorem Sh.congr {E0 : State} {key nonce P : List (BitVec 8)} {ctr : BitVec 32} {i : Nat} {V V' : Vw}
    (h : Sh E0 F lo out inp n key nonce P ctr i V) (hm : V'.m = V.m) (hsp : V'.sp = V.sp) (hv : V'.v = V.v)
    (h0 : V'.r 0#5 = V.r 0#5) (h1 : V'.r 1#5 = V.r 1#5) (h29 : V'.r 29#5 = V.r 29#5)
    (h31 : V'.r 31#5 = V.r 31#5) : Sh E0 F lo out inp n key nonce P ctr i V' :=
  ⟨⟨h29.trans h.frm.x29, hsp.trans h.frm.sp, fun q hq => by rw [hm]; exact h.frm.sv q hq,
    h31.trans h.frm.r31, fun j a c => by rw [hv]; exact h.frm.v j a c, by rw [hm]; exact h.frm.w⟩,
    h0.trans h.x0, h1.trans h.x1, h.lt, h.plen, h.nw, by rw [hm]; exact h.outm, by rw [hm]; exact h.inm⟩


end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwLoop
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: the block loop (head `0x1009018`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 4000000 in
/-- The block loop from its head `0x1009018`. -/
theorem loop_q809l_oai (X : Cx E F lo out inp n) (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32)
    (i : Nat) (V : Bool → Vw) (hV : ∀ b, LH (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) :
    Reach k E (fun b => mk (E b) (V b) 0x1009018#64) (Fin E F lo out n key nonce P ctr) := by
  have hR := X.hR
  suffices H : ∀ m i (V : Bool → Vw), n - 64 * i ≤ 64 * m →
      (∀ b, LH (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) →
      Reach k E (fun b => mk (E b) (V b) 0x1009018#64) (Fin E F lo out n key nonce P ctr) from
    H n i V (by omega) hV
  intro m
  induction m with
  | zero => intro i V hm hV; have := (hV false).sh.lt; omega
  | succ m ih =>
  intro i V hm hV
  have hc : ∀ b, Code (V b).m := fun b => X.code' (hV b).sh.frm.w
  obtain ⟨S, hS⟩ : ∃ S : Bool → List (BitVec 32), S = fun b => initState (key b) (ctr + BitVec.ofNat 32 i) (nonce b) :=
    ⟨_, rfl⟩
  have S16 : ∀ b, (S b).length = 16 := fun b => by rw [hS]; exact initState_len _ _ _
  have st : ∀ b q (h : q < 8), (V b).r (sreg[q]'(by simp [sreg]; omega)) = sw (S b) q := fun b q h => by
    rw [hS]; exact (hV b).st q h
  have stx : ∀ b (j : BitVec 5) q (h : q < 8), sreg[q]'(by simp [sreg]; omega) = j → (V b).r j = sw (S b) q :=
    fun b j q h e => e ▸ st b q h
  -- the setup
  refine kops hR setupL rfl 0x8018 0x1009018#64 (dec_ops _ _ (by decide +kernel)) (by decide) (by decide)
    (by decide) hc (X.ra.seg _ 17 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => setupL.foldl (fun V op => op.f V) (V b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setupL.foldl (fun V op => op.f V) (V b))
      (0x1009018#64 + BitVec.ofNat 64 (4 * setupL.length))) = fun b => mk (E b) (V1 b) 0x100905c#64 by
    rw [hV1]; rfl]
  have r1 : ∀ b j, (V1 b).r j = if j = 4#5 then BitVec.ofNat 64 10 else if j ∈ wregs then
      (if j = 5#5 then zx (lo32 ((V b).r 22#5)) else if j = 6#5 then (V b).r 22#5 >>> 32 else
       if j = 7#5 then zx (lo32 ((V b).r 23#5)) else if j = 8#5 then (V b).r 23#5 >>> 32 else
       if j = 9#5 then zx (lo32 ((V b).r 24#5)) else if j = 10#5 then (V b).r 24#5 >>> 32 else
       if j = 11#5 then zx (lo32 ((V b).r 25#5)) else if j = 12#5 then (V b).r 25#5 >>> 32 else
       if j = 13#5 then zx (lo32 ((V b).r 26#5)) else if j = 14#5 then (V b).r 26#5 >>> 32 else
       if j = 15#5 then zx (lo32 ((V b).r 27#5)) else if j = 16#5 then (V b).r 27#5 >>> 32 else
       if j = 17#5 then zx (lo32 ((V b).r 28#5)) else if j = 19#5 then (V b).r 28#5 >>> 32 else
       if j = 20#5 then zx (lo32 ((V b).r 30#5)) else (V b).r 30#5 >>> 32)
      else (V b).r j := fun b j => by
    rw [hV1]
    simp only [setupL, List.foldl, Op.f, setR_r, Poly.set]
    by_cases h4 : j = 4#5
    · subst h4; simp (config := { decide := true })
    · by_cases hw : j ∈ wregs
      · simp only [wregs, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp (config := { decide := true })
      · have hw' := hw
        simp only [wregs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw'
        simp only [h4, hw, hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2.1, hw'.2.2.2.2.1, hw'.2.2.2.2.2.1,
          hw'.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.2.2.1,
          hw'.2.2.2.2.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hw'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hw'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, if_false]
  have m1 : ∀ b, (V1 b).m = (V b).m ∧ (V1 b).sp = (V b).sp ∧ (V1 b).ps = (V b).ps ∧ (V1 b).v = (V b).v :=
    fun b => by rw [hV1]; exact ⟨rfl, rfl, rfl, rfl⟩
  have nv1 : ∀ b, nv (V1 b).r = S b := fun b => by
    unfold nv nvec
    simp (config := { decide := true }) only [r1, wregs, List.mem_cons, List.not_mem_nil, or_false,
      if_true, if_false, true_or, or_true]
    rw [stx b 22#5 0 (by omega) rfl, stx b 23#5 1 (by omega) rfl, stx b 24#5 2 (by omega) rfl, stx b 25#5 3 (by omega) rfl, stx b 26#5 4 (by omega) rfl,
      stx b 27#5 5 (by omega) rfl, stx b 28#5 6 (by omega) rfl, stx b 30#5 7 (by omega) rfl]
    simp only [sw, lo32_zx_q809l, lo32_pk, hi_pk]
    exact (st16 (S b) (S16 b)).symm
  have x2 : ∀ b, (V1 b).r 2#5 = BitVec.ofNat 64 (n - 64 * i) := fun b => by
    rw [r1]; simp (config := { decide := true }) only [wregs, List.mem_cons, List.not_mem_nil, or_false,
      if_false]; exact (hV b).x2
  -- subs x2, x2, #64
  refine kpure_q809l hR _ 0x100905c#64 0x1009060#64 0x805c _ (by decide +kernel)
    (fun b => by rw [(m1 b).1]; exact hc b) (X.ra.at _) (fun b => ex_subsi _ _ _ 2#5 2#5 0x040#12 rfl rfl) ?_
  -- the double rounds
  refine rounds hR X.ra 10 _ (by omega) (by omega) (fun b => by
      simp only [setPs_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [r1]; rfl)
    (fun b => by simp only [setPs_m, setR_m]; rw [(m1 b).1]; exact hc b) (fun T hT => ?_)
  have Tvec : ∀ b, nv (T b).r = Q772.iter 10 (S b) := fun b => by
    rw [(hT b).vec, ← nv1 b]
    simp only [setPs_r, setR_r]
    simp (config := { decide := true }) only [nv, nvec, Poly.set, if_false]
  have Toth : ∀ b j, j ∉ wregs → j ≠ 4#5 → j ≠ 2#5 → (T b).r j = (V b).r j := fun b j h1 h2 h3 => by
    rw [(hT b).oth j h1 h2]; simp only [setPs_r, setR_r, Poly.set, if_neg h3]; rw [r1, if_neg h2, if_neg h1]
  have Tc : ∀ b, Code (T b).m := fun b => by rw [(hT b).m]; simp only [setPs_m, setR_m]; rw [(m1 b).1]; exact hc b
  -- the final additions
  refine kops hR seg2L rfl 0x81e8 0x10091e8#64 (dec_ops _ _ (by decide +kernel)) (by decide) (by decide)
    (by decide) Tc (X.ra.seg _ 16 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b => seg2L.foldl (fun V op => op.f V) (T b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (seg2L.foldl (fun V op => op.f V) (T b))
      (0x10091e8#64 + BitVec.ofNat 64 (4 * seg2L.length))) = fun b => mk (E b) (V3 b) 0x1009228#64 by
    rw [hV3]; rfl]
  have KS : ∀ b q (hq : q < 8), (V3 b).r (kra[q]'(by simp [kra]; omega)) + ((V3 b).r (krb[q]'(by simp [krb]; omega)) <<< 32)
      = sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) q := by
    intro b q hq
    have e : ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i) = List.zipWith (· + ·) (nv (T b).r) (S b) := by
      rw [Tvec, hS]; rfl
    rw [e, ks_regs _ _ (by simp [nv, nvec]) (S16 b) q hq]
    have zt : ∀ j ∈ wregs, (T b).r j = zx (lo32 ((T b).r j)) := (hT b).zx
    have so : ∀ (j : BitVec 5) (p : Nat) (hp : p < 8), sreg[p]'(by simp [sreg]; omega) = j → (T b).r j = sw (S b) p :=
      fun j p hp e => by
        have hj : j ∉ wregs ∧ j ≠ 4#5 ∧ j ≠ 2#5 := sreg_ok _ (e ▸ List.getElem_mem _)
        rw [Toth b j hj.1 hj.2.1 hj.2.2]
        exact stx b j p hp e
    rw [hV3]
    obtain _|_|_|_|_|_|_|_|q := q
    all_goals first
      | omega
      | simp (config := { decide := true }) only [seg2L, List.foldl, Op.f, setR_r, Poly.set, if_true, if_false]
        refine ks_q _ _ _ _ _ _ _ rfl (zt _ (by decide)) (so _ _ (by omega) rfl)
  have V3T : ∀ b, (V3 b).m = (T b).m ∧ (V3 b).sp = (T b).sp ∧ (V3 b).ps = (T b).ps ∧ (V3 b).v = (T b).v ∧
      ∀ j, j ∉ wregs → (V3 b).r j = (T b).r j := fun b => by
    rw [hV3]
    refine ⟨rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    simp only [wregs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [seg2L, List.foldl, Op.f, setR_r, Poly.set, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1,
      hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, if_false]
  have V3V : ∀ b, (V3 b).m = (V b).m ∧ (V3 b).sp = (V b).sp ∧ (V3 b).v = (V b).v ∧
      ∀ j, j ∉ wregs → j ≠ 4#5 → j ≠ 2#5 → (V3 b).r j = (V b).r j := fun b => by
    obtain ⟨a1, a2, -, a4, a5⟩ := V3T b
    refine ⟨a1.trans ((hT b).m.trans (m1 b).1), a2.trans ((hT b).sp.trans (m1 b).2.1),
      a4.trans ((hT b).v.trans (m1 b).2.2.2), fun j h1 h2 h3 => (a5 j h1).trans (Toth b j h1 h2 h3)⟩
  have V3c : ∀ b, Code (V3 b).m := fun b => by rw [(V3V b).1]; exact hc b
  have nr : n - 64 * i < 2 ^ 64 := by have := X.hn; omega
  have psC : ∀ b, (V3 b).ps = cmpf (BitVec.ofNat 64 (n - 64 * i)) ((0x040#12).zeroExtend 64) := fun b => by
    rw [(V3T b).2.2.1, (hT b).ps, ← x2 b]; rfl
  have cC : ∀ b, (V3 b).ps.c = decide (64 ≤ n - 64 * i) := fun b => by
    rw [psC, cmpf_c_q809l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr]; rfl
  by_cases hlt : n - 64 * i < 64
  · -- b.cc taken: the tail
    refine kpure_q809l hR (fun b => V3 b) 0x1009228#64 0x10092c0#64 0x8228 _ (by decide +kernel) V3c (X.ra.at _)
      (fun b => ex_bcond_q809l _ _ _ 0x98#64 _ .CC true (by
        show (!(V3 b).ps.c) = true; rw [cC b]; simp; omega) rfl) ?_
    refine kops hR [.addi 2#5 2#5 0x040#12] rfl 0x82c0 0x10092c0#64 (dec_ops _ _ (by decide +kernel))
      (by decide) (by decide) (by decide) V3c (X.ra.seg _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    refine tail_q809l X key nonce P ctr i _ (fun b => ⟨(hV b).sh.congr (V3V b).1 (V3V b).2.1 (V3V b).2.2.1
      ((V3V b).2.2.2 _ (by decide) (by decide) (by decide)) ((V3V b).2.2.2 _ (by decide) (by decide) (by decide))
      ((V3V b).2.2.2 _ (by decide) (by decide) (by decide)) ((V3V b).2.2.2 _ (by decide) (by decide) (by decide)),
      ?_, hlt, fun q hq => ?_⟩)
    · simp only [List.foldl, Op.f, setR_r, Poly.set, if_true]
      rw [(V3T b).2.2.2.2 _ (by decide), (hT b).oth 2#5 (by decide) (by decide)]
      simp only [setPs_r, setR_r, Poly.set, if_true]
      rw [x2 b, BitVec.sub_add_cancel]
    · obtain _|_|_|_|_|_|_|_|q := q
      all_goals first
        | omega
        | simp (config := { decide := true }) only [List.foldl, Op.f, setR_r, Poly.set, if_false]
          exact KS b _ hq
  · -- the full block
    have hge : 64 ≤ n - 64 * i := by omega
    obtain ⟨I, hI⟩ : ∃ I, I = inp + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
    obtain ⟨O, hO⟩ : ∃ O, O = out + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
    have RDI : ∀ b j, j < 8 → (V b).m.canRead (adr I j) 8 = true := fun b j hj => by
      rw [adr_eq _ _ hj]
      refine canRead_of 8 _ (fun c hc => ?_)
      rw [hI, Cx.fadd_q809l, Cx.fadd_q809l]
      refine readable_congr ((hV b).sh.frm.w.perm _) ((hV b).sh.frm.w.vm _) (X.rdi b _ ?_)
      show inp.toNat ≤ _ ∧ _ < inp.toNat + n
      rw [toNat_add_of_q809l _ _ (by have := X.inn; omega)]; omega
    have RWO : ∀ b j, j < 8 → RwN (V b).m (adr O j) 8 := fun b j hj c hc => by
      rw [adr_eq _ _ hj, hO, Cx.fadd_q809l, Cx.fadd_q809l]
      refine (hV b).sh.frm.w.isRw (X.rwo b _ ?_)
      show out.toNat ≤ _ ∧ _ < out.toNat + n
      rw [toNat_add_of_q809l _ _ (by have := X.on; omega)]; omega
    have rr : ∀ b (j : BitVec 5), j ∉ wregs → j ≠ 4#5 → j ≠ 2#5 → (V3 b).r j = (V b).r j :=
      fun b => (V3V b).2.2.2
    have KSx : ∀ b (j1 j2 : BitVec 5) q (hq : q < 8), kra[q]'(by simp [kra]; omega) = j1 →
        krb[q]'(by simp [krb]; omega) = j2 →
        (V3 b).r j1 + ((V3 b).r j2 <<< 32) = sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) q :=
      fun b j1 j2 q hq e1 e2 => e1 ▸ e2 ▸ KS b q hq
    obtain ⟨D, hD⟩ : ∃ D : Bool → Nat → BitVec 64, D = fun b j =>
        sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) j ^^^ (V b).m.read64 (adr I j) := ⟨_, rfl⟩
    refine kpure_q809l hR (fun b => V3 b) 0x1009228#64 0x100922c#64 0x8228 _ (by decide +kernel) V3c (X.ra.at _)
      (fun b => ex_bcond_q809l _ _ _ 0x98#64 _ .CC false (by
        show (!(V3 b).ps.c) = false; rw [cC b]; simp; omega) rfl) ?_
    refine kops hR [.addLsl 5#5 5#5 6#5, .addLsl 7#5 7#5 8#5] rfl 0x822c 0x100922c#64
      (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) V3c
      (X.ra.seg _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    refine kldpX hR 0x1009234#64 0x1009238#64 0x8234 6#5 8#5 1#5 0#64 (adr I 0)
      (fun b => (V b).m.read64 (adr I 0)) (fun b => (V b).m.read64 (adr I 1)) (by decide +kernel)
      V3c (X.ra.at _) rfl rfl rfl
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 1#5 (by decide) (by decide) (by decide), (hV b).sh.x1, ← hI]; exact BitVec.add_zero _)
      (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 0 (by omega))
      (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 1 (by omega))
      (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl)
      (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl) ?_
    refine kops hR [.addLsl 9#5 9#5 10#5, .addLsl 11#5 11#5 12#5] rfl 0x8238 0x1009238#64
      (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) V3c
      (X.ra.seg _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    refine kldpX hR 0x1009240#64 0x1009244#64 0x8240 10#5 12#5 1#5 0x10#64 (adr I 2)
      (fun b => (V b).m.read64 (adr I 2)) (fun b => (V b).m.read64 (adr I 3)) (by decide +kernel)
      V3c (X.ra.at _) rfl rfl rfl
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 1#5 (by decide) (by decide) (by decide), (hV b).sh.x1, ← hI]; rfl)
      (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 2 (by omega))
      (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 3 (by omega))
      (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl)
      (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl) ?_
    refine kops hR [.addLsl 13#5 13#5 14#5, .addLsl 15#5 15#5 16#5] rfl 0x8244 0x1009244#64
      (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) V3c
      (X.ra.seg _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    refine kldpX hR 0x100924c#64 0x1009250#64 0x824c 14#5 16#5 1#5 0x20#64 (adr I 4)
      (fun b => (V b).m.read64 (adr I 4)) (fun b => (V b).m.read64 (adr I 5)) (by decide +kernel)
      V3c (X.ra.at _) rfl rfl rfl
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 1#5 (by decide) (by decide) (by decide), (hV b).sh.x1, ← hI]; rfl)
      (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 4 (by omega))
      (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 5 (by omega))
      (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl)
      (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl) ?_
    refine kops hR [.addLsl 17#5 17#5 19#5, .addLsl 20#5 20#5 21#5] rfl 0x8250 0x1009250#64
      (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) V3c
      (X.ra.seg _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    refine kldpX hR 0x1009258#64 0x100925c#64 0x8258 19#5 21#5 1#5 0x30#64 (adr I 6)
      (fun b => (V b).m.read64 (adr I 6)) (fun b => (V b).m.read64 (adr I 7)) (by decide +kernel)
      V3c (X.ra.at _) rfl rfl rfl
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 1#5 (by decide) (by decide) (by decide), (hV b).sh.x1, ← hI]; rfl)
      (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 6 (by omega))
      (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 7 (by omega))
      (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl)
      (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl) ?_
    refine kops hR [.addi 1#5 1#5 0x040#12, .eor64 5#5 5#5 6#5, .eor64 7#5 7#5 8#5, .eor64 9#5 9#5 10#5,
      .eor64 11#5 11#5 12#5, .eor64 13#5 13#5 14#5, .eor64 15#5 15#5 16#5, .eor64 17#5 17#5 19#5,
      .eor64 20#5 20#5 21#5] rfl 0x825c 0x100925c#64
      (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) V3c
      (X.ra.seg _ 9 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    have DD : ∀ b j, j < 8 → D b j = sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) j ^^^ (V b).m.read64 (adr I j) :=
      fun b j _ => by rw [hD]
    have MC : ∀ b k, k ≤ 8 → Code (wpre (V3 b).m O (D b) k) ∧
        ∀ j, j < 8 → RwN (wpre (V3 b).m O (D b) k) (adr O j) 8 := by
      intro b k hk
      induction k with
      | zero => exact ⟨V3c b, fun j hj => by show RwN (V3 b).m _ _; rw [(V3V b).1]; exact RWO b j hj⟩
      | succ k ih =>
        have ih := ih (by omega)
        exact ⟨code_write64_q809l _ ih.1 (ih.2 k (by omega)), fun j hj => rwN_write64_q809l _ _ (ih.2 j hj)⟩
    refine kstpX hR 0x1009280#64 0x1009284#64 0x8280 5#5 7#5 0#5 0#64 (adr O 0)
      (fun b => D b 0) (fun b => D b 1) (fun b => wpre (V3 b).m O (D b) 2) (by decide +kernel) (fun b => (MC b 0 (by omega)).1) (X.ra.at _) rfl rfl rfl
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 0#5 (by decide) (by decide) (by decide), (hV b).sh.x0, ← hO] <;> first | rfl | exact BitVec.add_zero _)
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 5#5 6#5 0 (by omega) rfl rfl, DD b 0 (by omega)])
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 7#5 8#5 1 (by omega) rfl rfl, DD b 1 (by omega)])
      (fun b => (MC b 0 (by omega)).2 0 (by omega)) (fun b => (MC b 0 (by omega)).2 1 (by omega)) (fun b => rfl) ?_
    refine kops hR [.addi 28#5 28#5 0x001#12] rfl 0x8284 0x1009284#64
      (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (fun b => (MC b 2 (by omega)).1)
      (X.ra.seg _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    refine kstpX hR 0x1009288#64 0x100928c#64 0x8288 9#5 11#5 0#5 0x10#64 (adr O 2)
      (fun b => D b 2) (fun b => D b 3) (fun b => wpre (V3 b).m O (D b) 4) (by decide +kernel) (fun b => (MC b 2 (by omega)).1) (X.ra.at _) rfl rfl rfl
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 0#5 (by decide) (by decide) (by decide), (hV b).sh.x0, ← hO] <;> first | rfl | exact BitVec.add_zero _)
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 9#5 10#5 2 (by omega) rfl rfl, DD b 2 (by omega)])
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 11#5 12#5 3 (by omega) rfl rfl, DD b 3 (by omega)])
      (fun b => (MC b 2 (by omega)).2 2 (by omega)) (fun b => (MC b 2 (by omega)).2 3 (by omega)) (fun b => rfl) ?_
    refine kstpX hR 0x100928c#64 0x1009290#64 0x828c 13#5 15#5 0#5 0x20#64 (adr O 4)
      (fun b => D b 4) (fun b => D b 5) (fun b => wpre (V3 b).m O (D b) 6) (by decide +kernel) (fun b => (MC b 4 (by omega)).1) (X.ra.at _) rfl rfl rfl
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 0#5 (by decide) (by decide) (by decide), (hV b).sh.x0, ← hO] <;> first | rfl | exact BitVec.add_zero _)
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 13#5 14#5 4 (by omega) rfl rfl, DD b 4 (by omega)])
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 15#5 16#5 5 (by omega) rfl rfl, DD b 5 (by omega)])
      (fun b => (MC b 4 (by omega)).2 4 (by omega)) (fun b => (MC b 4 (by omega)).2 5 (by omega)) (fun b => rfl) ?_
    refine kstpX hR 0x1009290#64 0x1009294#64 0x8290 17#5 20#5 0#5 0x30#64 (adr O 6)
      (fun b => D b 6) (fun b => D b 7) (fun b => wpre (V3 b).m O (D b) 8) (by decide +kernel) (fun b => (MC b 6 (by omega)).1) (X.ra.at _) rfl rfl rfl
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 0#5 (by decide) (by decide) (by decide), (hV b).sh.x0, ← hO] <;> first | rfl | exact BitVec.add_zero _)
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 17#5 19#5 6 (by omega) rfl rfl, DD b 6 (by omega)])
      (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 20#5 21#5 7 (by omega) rfl rfl, DD b 7 (by omega)])
      (fun b => (MC b 6 (by omega)).2 6 (by omega)) (fun b => (MC b 6 (by omega)).2 7 (by omega)) (fun b => rfl) ?_
    refine kops hR [.addi 0#5 0#5 0x040#12] rfl 0x8294 0x1009294#64
      (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (fun b => (MC b 8 (by omega)).1)
      (X.ra.seg _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    suffices H : ∀ W : Bool → Vw, (∀ b, (W b).m = wblk (V b).m O (D b) ∧ (W b).sp = (V b).sp ∧
        (W b).v = (V b).v ∧ (W b).ps = (V3 b).ps ∧ (W b).r 0#5 = O + BitVec.ofNat 64 64 ∧
        (W b).r 1#5 = I + BitVec.ofNat 64 64 ∧ (W b).r 2#5 = (V3 b).r 2#5 ∧
        (∀ j : BitVec 5, j ∈ [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 30#5, 29#5, 31#5] → (W b).r j = (V b).r j) ∧
        (W b).r 28#5 = (V b).r 28#5 + (0x001#12).zeroExtend 64) →
        Reach k E (fun b => mk (E b) (W b) (0x1009294#64 + BitVec.ofNat 64 (4 * 1))) (Fin E F lo out n key nonce P ctr) by
      refine H _ (fun b => ⟨?_, (V3V b).2.1, (V3V b).2.2.1, rfl, ?_, ?_, ?_, fun j hj => ?_, ?_⟩)
      · show wpre (V3 b).m O (D b) 8 = _
        rw [(V3V b).1]; rfl
      · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 0#5 (by decide) (by decide) (by decide), (hV b).sh.x0, ← hO]; rfl
      · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 1#5 (by decide) (by decide) (by decide), (hV b).sh.x1, ← hI]; rfl
      · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          (simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; exact rr b _ (by decide) (by decide) (by decide))
      · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 28#5 (by decide) (by decide) (by decide)]
    intro W hW
    have BM := fun b => blk_mem X b (hV b).sh hge (D b) (fun j hj => by rw [DD b j hj, ← hI])
    have Wc : ∀ b, Code (W b).m := fun b => by
      rw [(hW b).1, ← (V3V b).1]; exact (MC b 8 (by omega)).1
    have Wm : ∀ b, (W b).m = wblk (V b).m (out + BitVec.ofNat 64 (64 * i)) (D b) := fun b => by
      rw [(hW b).1, hO]
    have frm : ∀ b, Frm (E b) F lo out n (W b) := fun b =>
      ⟨((hW b).2.2.2.2.2.2.2.1 29#5 (by decide)).trans (hV b).sh.frm.x29, (hW b).2.1.trans (hV b).sh.frm.sp,
        by rw [Wm]; exact (BM b).2.1, ((hW b).2.2.2.2.2.2.2.1 31#5 (by decide)).trans (hV b).sh.frm.r31,
        fun j a c => by rw [(hW b).2.2.1]; exact (hV b).sh.frm.v j a c, by rw [Wm]; exact (BM b).1⟩
    have psZ : ∀ b, (W b).ps.z = decide (n - 64 * i = 64) := fun b => by
      rw [(hW b).2.2.2.1, psC, cmpf_z]
      apply decide_eq_decide.mpr
      constructor
      · intro e; have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr] at this; exact this
      · intro e; rw [e]; rfl
    have psc : ∀ b, (W b).ps.c = true := fun b => by
      rw [(hW b).2.2.2.1, cC b]; simp; omega
    by_cases heq : n - 64 * i = 64
    · refine kpure_q809l hR (fun b => W b) _ 0x100929c#64 0x8298 _ (by decide +kernel) Wc (X.ra.at _)
        (fun b => ex_bcond_q809l _ _ _ 0xfffffffffffffd80#64 _ .HI false (by
          show ((W b).ps.c && !(W b).ps.z) = false; rw [psc, psZ]; simp [heq]) rfl) ?_
      refine epi X 0x829c (Or.inl rfl) epi_dec1 W frm (fun b m => readBytes m out n = chacha20Encrypt (key b) ctr (nonce b) (P b))
        (fun b => ?_)
      have h := (BM b).2.2.1
      rw [show 64 * (i + 1) = n by omega] at h
      rw [Wm, h, List.take_of_length_le]
      rw [enc_len_q809l, (hV b).sh.plen]
    · refine kpure_q809l hR (fun b => W b) _ 0x1009018#64 0x8298 _ (by decide +kernel) Wc (X.ra.at _)
        (fun b => ex_bcond_q809l _ _ _ 0xfffffffffffffd80#64 _ .HI true (by
          show ((W b).ps.c && !(W b).ps.z) = true; rw [psc, psZ]; simp [heq]) rfl) ?_
      refine ih (i + 1) W (by omega) (fun b => ⟨⟨frm b, ?_, ?_, by omega, (hV b).sh.plen, (hV b).sh.nw,
        by rw [Wm]; exact (BM b).2.2.1, by rw [Wm]; exact (BM b).2.2.2⟩, ?_, fun q hq => ?_⟩)
      · rw [(hW b).2.2.2.2.1, hO, Cx.fadd_q809l]; congr 2 <;> omega
      · rw [(hW b).2.2.2.2.2.1, hI, Cx.fadd_q809l]; congr 2 <;> omega
      · rw [(hW b).2.2.2.2.2.2.1, (V3T b).2.2.2.2 _ (by decide), (hT b).oth 2#5 (by decide) (by decide)]
        simp only [setPs_r, setR_r, Poly.set, if_true]
        rw [x2 b]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr]
        show (2 ^ 64 - 64 + (n - 64 * i)) % 2 ^ 64 = (n - 64 * (i + 1)) % 2 ^ 64
        omega
      · by_cases h6 : q = 6
        · subst h6
          show (W b).r 28#5 = _
          rw [(hW b).2.2.2.2.2.2.2.2, stx b 28#5 6 (by omega) rfl, hS]
          simp only [sw, initState_eq, List.getD]
          show pk (ctr + BitVec.ofNat 32 i) _ + _ = pk (ctr + BitVec.ofNat 32 (i + 1)) _
          rw [pk_inc _ _ ?_]
          · congr 1
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          · have := (hV b).sh.nw
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : i + 1 < (n + 63) / 64 := by omega
            omega
        · have hj := sreg_ok _ (List.getElem_mem (show q < sreg.length by simp [sreg]; omega))
          have hm : sreg[q]'(by simp [sreg]; omega) ∈ [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 30#5, 29#5, 31#5] := by
            obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | simp [sreg]
          rw [(hW b).2.2.2.2.2.2.2.1 _ hm, st b q hq, hS]
          exact sw_ctr _ _ _ _ q hq h6


end

end Q783.ChN
end

theorem solution : type_of% @Q783.ChN.loop_q809l_oai := @Q783.ChN.loop_q809l_oai
