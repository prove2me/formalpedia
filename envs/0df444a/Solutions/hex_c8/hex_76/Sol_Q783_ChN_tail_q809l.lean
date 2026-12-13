-- Prove2me | solution 1 for Q783.ChN.tail_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:34.427709+00:00
-- url     : https://prove2.me/submissions/e39d3c3f-bf43-4782-bbf8-d1df3aaabc3d

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_8a.hex_50.Thm_Q772_Poly_ex_ret_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_5a.hex_aa.Thm_Q772_Reach_done_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_b0.hex_1a.Thm_Q772_Wrote_w64_q809l
import Theorems.hex_90.hex_97.Thm_Q772_canWrite_rw_q809l
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_69.hex_bd.Thm_Q772_clean_read_q809l
import Theorems.hex_26.hex_ec.Thm_Q772_clean_write2_q809l
import Theorems.hex_b0.hex_2d.Thm_Q772_clean_write_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_fd.hex_70.Thm_Q772_read8_write64_in_q809l
import Theorems.hex_13.hex_00.Thm_Q772_read8_write64_off_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l
import Theorems.hex_2a.hex_29.Thm_Q783_ChN_Cx_frw_q809l
import Theorems.hex_12.hex_9b.Thm_Q783_ChN_canRead_rwN_q809l
import Theorems.hex_99.hex_34.Thm_Q783_ChN_ex_addsp_q809l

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
-- module Solutions.Q809L.Q772.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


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

theorem canRead1 {m : Memory} {a : BitVec 64} (h : IsReadable m a) : m.canRead a 1 = true := by
  obtain ⟨⟨p, hp, hr⟩, hm⟩ := h
  unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
  rw [hp]
  simp [Mem.allPerm, Mem.allMetaReadable, hr, hm]

/-! ## What a leaf call keeps -/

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


theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem vmMeta_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    obtain ⟨hp, hr⟩ := h
    unfold Mem.perm at hp
    unfold Mem.metaReadable at hr
    unfold Mem.vmMeta Mem.write8
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> rw [hc] at hp hr <;> simp at hp
    simp only [Option.some.injEq]
    have : w.lazyFree = false := by
      simp only [VmMeta.readable, Bool.not_eq_true'] at hr
      exact hr
    show { w with lazyFree := false } = w
    rw [← this]
  · exact vmMeta_write8_ne m a x v e

theorem Wrote.w8 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 8) (ha : A a)
    (h : IsRw m a) : Wrote A m (m.write8 a v) :=
  ⟨fun x => perm_write8 m a x v, fun x => vmMeta_write8 m a x v h, fun x hx => by
    rw [read8_write8, if_neg]
    intro e; exact hx (e ▸ ha)⟩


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
-- module Solutions.Q809L.Q772.PolyBlkCall
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem alSp (E : State) (V : Vw) (pc off : BitVec 64) (h : (V.sp &&& 0b1111#64) = 0#64) :
    checkAddrSPAligned (mk E V pc) (.Offset .sp off) = true := by
  show ((V.sp &&& 0b1111#64) == 0#64) = true
  rw [h]; rfl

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

/-- `stp xzr, xzr, [sp, #off]`. -/
theorem kstpZ {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (off ea : BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stp .W64 .xzr .xzr (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hw1 : ∀ b, RwN (V b).m ea 8) (hw2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hm : ∀ b, m' b = ((V b).m.write64 ea 0#64).write64 (ea + 8#64) 0#64)
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset .sp off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 .sp = (V b).sp := rfl
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset .sp off) = true :=
    fun b => alSp _ _ _ _ (hsp b)
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 8 = true := fun b => canWrite_rw_q809l (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 8#64) 8 = true :=
    fun b => canWrite_rw_q809l (hw2 b)
  have rv : ∀ b, (mk (E b) (V b) pcv).readReg64 .xzr = 0#64 := fun b => rfl
  have wz : ∀ (mm : Memory) (a x : BitVec 64), mm.writeSized .X64 a x = mm.write64 a x :=
    fun _ _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execStp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rv b, wz, hm b, hpc]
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

/-- `ldrb w_d, [x_n, x_m]`. -/
theorem kldrbR {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d n m : BitVec 5) (ea : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (hea : ∀ b, (V b).r n + (V b).r m = ea)
    (hr : ∀ b, IsReadable (V b).m ea)
    (h : Reach k s₀ (fun b => mk (E b) (setR (V b) d (((V b).m.read8 ea).zeroExtend 64)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.RegOffset (.gpr n) (.gpr m) .UXTX 0) = (ea, none) := by
    intro b
    have r1 : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    have r2 : (mk (E b) (V b) pcv).readReg64 (.gpr m) = (V b).r m := r64_q809l _ _ _ m hm
    simp only [evalAddrMode, r1, r2, extendVal, BitVec.shiftLeft_zero, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.RegOffset (.gpr n) (.gpr m) .UXTX 0) = true :=
    fun _ => rfl
  have c : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 1 = true := fun b => canRead1 (hr b)
  refine kstep hR _ pcv pc' o _ [.memRead ea 1] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp)
  · have hv : (mk (E b) (V b) pcv).mem.readSized .B8 false ea = ((V b).m.read8 ea).zeroExtend 64 := rfl
    simp only [execInstPure, execLdr, hal b, hev b, MemWidth.bytes, c b, Bool.not_true,
      Bool.false_eq_true, if_false, hv]
    rw [w32 (E b) (V b) pcv pc' d _ hd hpc]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [lo32, zx, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := ((V b).m.read8 ea).isLt
    omega
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, c b, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false]

/-- `strb w_t, [x_n, x_m]`. -/
theorem kstrbR {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (t n m : BitVec 5) (ea : BitVec 64)
    (hdec : decode (word o) = some (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (ht : (t == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (hea : ∀ b, (V b).r n + (V b).r m = ea)
    (hw : ∀ b, IsRw (V b).m ea)
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) ((V b).m.write8 ea (((V b).r t).truncate 8))) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.RegOffset (.gpr n) (.gpr m) .UXTX 0) = (ea, none) := by
    intro b
    have r1 : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    have r2 : (mk (E b) (V b) pcv).readReg64 (.gpr m) = (V b).r m := r64_q809l _ _ _ m hm
    simp only [evalAddrMode, r1, r2, extendVal, BitVec.shiftLeft_zero, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.RegOffset (.gpr n) (.gpr m) .UXTX 0) = true :=
    fun _ => rfl
  have c : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 1 = true := fun b =>
    canWrite_rw_q809l (fun i hi => by
      have : i = 0 := by omega
      subst this
      have e : ea + BitVec.ofNat 64 0 = ea := BitVec.add_zero _
      rw [e]; exact hw b)
  have rt : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr t) = (V b).r t := fun b => r64_q809l _ _ _ t ht
  refine kstep hR _ pcv pc' o _ [.memWrite ea 1] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_write_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execStr, hal b, hev b, MemWidth.bytes, c b, Bool.not_true,
      Bool.false_eq_true, if_false, rt b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, c b, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false]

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

theorem enc_nil (key nonce : List (BitVec 8)) (ctr : BitVec 32) :
    chacha20Encrypt key ctr nonce [] = [] := by
  simp [chacha20Encrypt]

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

theorem Cx.fin (X : Cx E F lo out inp n) (c : Nat) (h : c < 160) :
    Ar F lo out n (F + BitVec.ofNat 64 c) := Or.inr (X.stk c h)

theorem epi_dec2 : ∀ j (h : j < epiL.length), decode (word (0x8330 + 4 * j)) = some epiL[j] :=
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

/-- `stp x_r1, x_r2, [sp, #off]`. -/
theorem kstpS {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (r1 r2 : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hv1 : ∀ b, (V b).r r1 = v1 b) (hv2 : ∀ b, (V b).r r2 = v2 b)
    (hw1 : ∀ b, RwN (V b).m ea 8) (hw2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hm : ∀ b, m' b = ((V b).m.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset .sp off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 .sp = (V b).sp := rfl
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset .sp off) = true :=
    fun b => alSp _ _ _ _ (hsp b)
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


theorem initState_len (K N : List (BitVec 8)) (c : BitVec 32) : (initState K c N).length = 16 := by
  simp [initState, leWords, constants]

theorem iter_len (n : Nat) (S : List (BitVec 32)) (h : S.length = 16) : (Q772.iter n S).length = 16 := by
  induction n with
  | zero => simpa [Q772.iter] using h
  | succ n ih => rw [iter_succ]; simp only [innerBlock, qround, List.length_set]; exact ih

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

theorem tr8 (a c : BitVec 8) :
    BitVec.truncate 8 (zx (lo32 ((a.zeroExtend 64 : BitVec 64)) ^^^ lo32 ((c.zeroExtend 64 : BitVec 64)))) = a ^^^ c := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [zx, lo32, hj]

/-- The byte loop (`0x1009308 .. 0x100931c`). -/
theorem bloop (X : Cx E F lo out inp n) (i r : Nat) (hr : r = n - 64 * i) (hr0 : 0 < r) (hr64 : r < 64)
    (m0 : Bool → Memory) (hm0 : ∀ b, Wrote (Ar F lo out n) (E b).mem (m0 b))
    (R0 : Bool → BitVec 5 → BitVec 64) (v0 : Bool → BitVec 5 → BitVec 128) (G : (Bool → State) → Prop)
    (cont : ∀ W : Bool → Vw, (∀ b, (W b).m = tm (m0 b) (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F r ∧
      (W b).sp = F ∧ (W b).v = v0 b ∧
      ∀ j : BitVec 5, j ∉ [0#5, 1#5, 2#5, 4#5, 10#5, 11#5] → (W b).r j = R0 b j) →
      Reach k E (fun b => mk (E b) (W b) 0x1009320#64) G) :
    ∀ d j (W : Bool → Vw), j + d = r → j < r →
      (∀ b, (W b).m = tm (m0 b) (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F j ∧
        (W b).sp = F ∧ (W b).v = v0 b ∧
        (∀ j : BitVec 5, j ∉ [0#5, 1#5, 2#5, 4#5, 10#5, 11#5] → (W b).r j = R0 b j) ∧
        (W b).r 0#5 = out + BitVec.ofNat 64 (64 * i) - 1#64 + BitVec.ofNat 64 r ∧
        (W b).r 1#5 = inp + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 r ∧
        (W b).r 4#5 = F + BitVec.ofNat 64 r ∧
        (W b).r 2#5 = BitVec.ofNat 64 j - BitVec.ofNat 64 r) →
      Reach k E (fun b => mk (E b) (W b) 0x1009308#64) G := by
  have hR := X.hR
  have lt : 64 * i < n := by omega
  have inO : ∀ j, j < r → InBuf (out, n) (out + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [Cx.fadd_q809l]; show out.toNat ≤ _ ∧ _ < out.toNat + n
    rw [toNat_add_of_q809l _ _ (by have := X.on; omega)]; omega
  have inI : ∀ j, j < r → InBuf (inp, n) (inp + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [Cx.fadd_q809l]; show inp.toNat ≤ _ ∧ _ < inp.toNat + n
    rw [toNat_add_of_q809l _ _ (by have := X.inn; omega)]; omega
  have TW : ∀ b j, j ≤ r → Wrote (Ar F lo out n) (E b).mem
      (tm (m0 b) (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F j) := by
    intro b j hj
    induction j with
    | zero => exact hm0 b
    | succ j ih =>
      have ih := ih (by omega)
      exact ih.trans_q809l (Wrote.w8 _ (Or.inl (inO j (by omega))) (ih.isRw (X.rwo b _ (inO j (by omega)))))
  intro d
  induction d with
  | zero => intro j W h1 h2; omega
  | succ d ih =>
  intro j W hj hjr hW
  have Wc : ∀ b, Code (W b).m := fun b => by rw [(hW b).1]; exact X.code' (TW b j (by omega))
  have rdI : ∀ b, IsReadable (W b).m (inp + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) := fun b => by
    rw [(hW b).1]
    exact readable_congr ((TW b j (by omega)).perm _) ((TW b j (by omega)).vm _) (X.rdi b _ (inI j hjr))
  have rdF : ∀ b, IsReadable (W b).m (F + BitVec.ofNat 64 j) := fun b => by
    rw [(hW b).1]
    have := (TW b j (by omega)).isRw (X.srw b _ (X.stk j (by omega)))
    exact ⟨⟨_, this.1, rfl⟩, this.2⟩
  have rwO : ∀ b, IsRw (W b).m (out + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) := fun b => by
    rw [(hW b).1]; exact (TW b j (by omega)).isRw (X.rwo b _ (inO j hjr))
  refine kldrbR hR 0x1009308#64 0x100930c#64 0x8308 10#5 1#5 2#5 (inp + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j)
    (by decide +kernel) Wc (X.ra.at _) rfl rfl rfl (fun b => by rw [(hW b).2.2.2.2.2.1, (hW b).2.2.2.2.2.2.2]; bv_omega)
    rdI ?_
  refine kldrbR hR 0x100930c#64 0x1009310#64 0x830c 11#5 4#5 2#5 (F + BitVec.ofNat 64 j)
    (by decide +kernel) Wc (X.ra.at _) rfl rfl rfl (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hW b).2.2.2.2.2.2.1, (hW b).2.2.2.2.2.2.2]; bv_omega)
    rdF ?_
  refine kops hR [.addi 2#5 2#5 0x001#12, .eor32 10#5 10#5 11#5] rfl 0x8310 0x1009310#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) Wc
    (X.ra.seg _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kstrbR hR 0x1009318#64 0x100931c#64 0x8318 10#5 0#5 2#5 (out + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j)
    (by decide +kernel) Wc (X.ra.at _) rfl rfl rfl (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hW b).2.2.2.2.1, (hW b).2.2.2.2.2.2.2]; bv_omega)
    rwO ?_
  have x2z : (BitVec.ofNat 64 j - BitVec.ofNat 64 r + (0x001#12).zeroExtend 64 = 0#64) ↔ j + 1 = r := by
    rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl]
    constructor
    · intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
    · intro e; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have mem1 : ∀ b, ((W b).m.write8 (out + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j)
      (BitVec.truncate 8 (zx (lo32 (((W b).m.read8 (inp + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j)).zeroExtend 64) ^^^
        lo32 (((W b).m.read8 (F + BitVec.ofNat 64 j)).zeroExtend 64)))))
      = tm (m0 b) (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F (j + 1) := fun b => by
    rw [tr8, (hW b).1]; rfl
  have dcb : decode (word 0x831c) = some (.cbz .W64 true (.gpr 2#5) 0xffffffffffffffec#64) := by decide +kernel
  by_cases hl : j + 1 = r
  · refine kpure_q809l hR _ 0x100931c#64 0x1009320#64 0x831c _ dcb (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [mem1]; exact X.code' (TW b _ (by omega)))
      (X.ra.at _) (fun b => ex_cbnz _ _ _ _ 2#5 rfl _ (by
        simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hW b).2.2.2.2.2.2.2, if_pos (x2z.mpr hl)]; rfl)) ?_
    refine cont _ (fun b => ⟨by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [mem1, hl], by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.1, by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.2.1,
      fun q hq => ?_⟩)
    have hq' := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    simp only [setR_r, setM_r, Poly.set, hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1, hq'.2.2.2.2.1, hq'.2.2.2.2.2, if_false]
    exact (hW b).2.2.2.1 q hq
  · refine kpure_q809l hR _ 0x100931c#64 0x1009308#64 0x831c _ dcb (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [mem1]; exact X.code' (TW b _ (by omega)))
      (X.ra.at _) (fun b => ex_cbnz _ _ _ _ 2#5 rfl _ (by
        simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hW b).2.2.2.2.2.2.2, if_neg (fun e => hl (x2z.mp e))]; rfl)) ?_
    refine ih (j + 1) _ (by omega) (by omega) (fun b => ⟨by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [mem1], by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.1,
      by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.2.1, fun q hq => ?_, by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.2.2.2.1,
      by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.2.2.2.2.1, by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.2.2.2.2.2.1, ?_⟩)
    · have hq' := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      simp only [setR_r, setM_r, Poly.set, hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1, hq'.2.2.2.2.1, hq'.2.2.2.2.2, if_false]
      exact (hW b).2.2.2.1 q hq
    · simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hW b).2.2.2.2.2.2.2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl]
      omega

theorem tmW (X : Cx E F lo out inp n) (b : Bool) (i r : Nat) (hr : r = n - 64 * i) (hr64 : r < 64) (hlt : 64 * i < n)
    (m0 : Memory) (hm0 : Wrote (Ar F lo out n) (E b).mem m0) :
    ∀ j, j ≤ r → Wrote (Ar F lo out n) (E b).mem
      (tm m0 (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F j) := by
  have inO : ∀ j, j < r → InBuf (out, n) (out + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [Cx.fadd_q809l]; show out.toNat ≤ _ ∧ _ < out.toNat + n
    rw [toNat_add_of_q809l _ _ (by have := X.on; omega)]; omega
  intro j hj
  induction j with
  | zero => exact hm0
  | succ j ih =>
    have ih := ih (by omega)
    exact ih.trans_q809l (Wrote.w8 _ (Or.inl (inO j (by omega))) (ih.isRw (X.rwo b _ (inO j (by omega)))))

theorem wpreW (X : Cx E F lo out inp n) (b : Bool) (m : Memory) (D : Nat → BitVec 64)
    (hm : Wrote (Ar F lo out n) (E b).mem m) : ∀ k, k ≤ 8 → Wrote (Ar F lo out n) (E b).mem (wpre m F D k) ∧
      ∀ j, j < 8 → RwN (wpre m F D k) (adr F j) 8 := by
  intro k hk
  induction k with
  | zero => exact ⟨hm, fun j hj => by rw [adr_eq _ _ hj]; exact X.frw_q809l hm _ 8 (by omega)⟩
  | succ k ih =>
    have ih := ih (by omega)
    have w := ih.1.trans_q809l (Wrote.w64_q809l (D k) (fun c hc => by
      rw [adr_eq _ _ (by omega), Cx.fadd_q809l]; exact X.fin _ (by omega)) (ih.2 k (by omega)))
    exact ⟨w, fun j hj => by rw [adr_eq _ _ hj]; exact X.frw_q809l w _ 8 (by omega)⟩

theorem rd_wpre_out (m : Memory) (F : BitVec 64) (D : Nat → BitVec 64) (x : BitVec 64)
    (hx : ∀ k, k < 64 → x ≠ F + BitVec.ofNat 64 k) : ∀ t, t ≤ 8 → (wpre m F D t).read8 x = m.read8 x := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    show ((wpre m F D t).write64 (adr F t) (D t)).read8 _ = _
    rw [adr_eq _ _ (by omega), read8_write64_off_q809l, ih (by omega)]
    unfold Off
    apply Classical.byContradiction
    intro hlt
    refine hx (8 * t + (x - (F + BitVec.ofNat 64 (8 * t))).toNat) (by omega) ?_
    rw [← Cx.fadd_q809l, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega

theorem tm_rd' (m0 : Memory) (O I K x : BitVec 64) :
    ∀ t, (∀ j, j < t → x ≠ O + BitVec.ofNat 64 j) → (tm m0 O I K t).read8 x = m0.read8 x := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    show ((tm m0 O I K t).write8 _ _).read8 x = _
    rw [read8_write8, if_neg (h t (by omega)), ih (fun j hj => h j (by omega))]

theorem tm_val (m0 : Memory) (O I K : BitVec 64) (j : Nat) (hj : j < 64) :
    ∀ t, j < t → t ≤ 64 → O.toNat + t ≤ 2 ^ 64 → (tm m0 O I K t).read8 (O + BitVec.ofNat 64 j) =
      (tm m0 O I K j).read8 (I + BitVec.ofNat 64 j) ^^^ (tm m0 O I K j).read8 (K + BitVec.ofNat 64 j) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro h1 h2 hO
    show ((tm m0 O I K t).write8 _ _).read8 _ = _
    rw [read8_write8]
    by_cases e : j = t
    · subst e; rw [if_pos rfl]
    · rw [if_neg, ih (by omega) (by omega) (by omega)]
      intro e2
      have := congrArg BitVec.toNat e2
      rw [toNat_add_of_q809l _ _ (by omega), toNat_add_of_q809l _ _ (by omega)] at this
      omega

/-- The bytes of the tail: the keystream block on the stack, the output bytes, the scrub. -/
theorem tail_mem (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i : Nat} {V : Vw} (h : TL (E b) F lo out inp n key nonce P ctr i V) :
    Wrote (Ar F lo out n) (E b).mem (wpre (tm (wpre V.m F (sw (ks key nonce (ctr + BitVec.ofNat 32 i))) 8)
      (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F (n - 64 * i)) F (fun _ => 0#64) 8) ∧
    (∀ q, q < 12 → (wpre (tm (wpre V.m F (sw (ks key nonce (ctr + BitVec.ofNat 32 i))) 8)
      (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F (n - 64 * i)) F (fun _ => 0#64) 8).read64
        (F + BitVec.ofNat 64 (64 + 8 * q)) = sav (E b) q) ∧
    readBytes (wpre (tm (wpre V.m F (sw (ks key nonce (ctr + BitVec.ofNat 32 i))) 8)
      (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F (n - 64 * i)) F (fun _ => 0#64) 8) out n
      = chacha20Encrypt key ctr nonce P := by
  obtain ⟨r, hr⟩ : ∃ r, r = n - 64 * i := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = out + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = inp + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = sw (ks key nonce (ctr + BitVec.ofNat 32 i)) := ⟨_, rfl⟩
  rw [← hr, ← hO, ← hI, ← hK]
  have hlt := h.sh.lt
  have hr64 : r < 64 := hr ▸ h.last
  have hon := X.on
  have hin := X.inn
  have hfs := X.fsz
  have W1 := (wpreW X b V.m K h.sh.frm.w 8 le_rfl).1
  have W2 := tmW X b i r hr hr64 hlt _ W1 r le_rfl
  rw [← hO, ← hI] at W2
  have W3 := (wpreW X b _ (fun _ => 0#64) W2 8 le_rfl).1
  -- the stack and the buffers apart
  have outT : ∀ c, c < n → (out + BitVec.ofNat 64 c).toNat = out.toNat + c := fun c hc => toNat_add_of_q809l _ _ (by omega)
  have Ot : ∀ j, j < 64 → O + BitVec.ofNat 64 j = out + BitVec.ofNat 64 (64 * i + j) := fun j hj => by rw [hO, Cx.fadd_q809l]
  have It : ∀ j, j < 64 → I + BitVec.ofNat 64 j = inp + BitVec.ofNat 64 (64 * i + j) := fun j hj => by rw [hI, Cx.fadd_q809l]
  have inOut : ∀ c, c < n → InBuf (out, n) (out + BitVec.ofNat 64 c) := fun c hc => by
    show out.toNat ≤ _ ∧ _ < out.toNat + n; rw [outT c hc]; omega
  have inInp : ∀ c, c < n → InBuf (inp, n) (inp + BitVec.ofNat 64 c) := fun c hc => by
    show inp.toNat ≤ _ ∧ _ < inp.toNat + n; rw [toNat_add_of_q809l _ _ (by omega)]; omega
  have stkNe : ∀ c k, c < n → k < 160 → out + BitVec.ofNat 64 c ≠ F + BitVec.ofNat 64 k := fun c k hc hk e =>
    X.nso _ (inOut c hc) (e ▸ X.stk k hk)
  have stkNeI : ∀ c k, c < n → k < 160 → inp + BitVec.ofNat 64 c ≠ F + BitVec.ofNat 64 k := fun c k hc hk e =>
    X.nsi _ (inInp c hc) (e ▸ X.stk k hk)
  have Ftn : ∀ k, k < 160 → (F + BitVec.ofNat 64 k).toNat = F.toNat + k := fun k hk => toNat_add_of_q809l _ _ (by omega)
  refine ⟨W3, fun q hq => ?_, ?_⟩
  · -- the saved registers
    show (wpre _ F _ 8).read64 _ = _
    rw [read64_congr_q809l (P := fun a => ∃ k, 64 ≤ k ∧ k < 160 ∧ a = F + BitVec.ofNat 64 k) (m := V.m) ?_ _ ?_]
    · exact h.sh.frm.sv q hq
    · rintro a ⟨k, hk1, hk2, rfl⟩
      rw [rd_wpre_out _ _ _ _ (fun k' hk' e => by
          have := congrArg BitVec.toNat e; rw [Ftn k hk2, Ftn k' (by omega)] at this; omega) 8 le_rfl,
        tm_rd' _ _ _ _ _ r (fun j hj e => stkNe (64 * i + j) k (by omega) hk2 (by rw [← Ot j (by omega)]; exact e.symm)),
        rd_wpre_out _ _ _ _ (fun k' hk' e => by
          have := congrArg BitVec.toNat e; rw [Ftn k hk2, Ftn k' (by omega)] at this; omega) 8 le_rfl]
    · intro c hc; rw [Cx.fadd_q809l]; exact ⟨_, by omega, by omega, rfl⟩
  · have hn : n = 64 * i + r := by omega
    have hQ : P.drop (64 * i) ≠ [] := by
      intro e; have := congrArg List.length e; simp [h.sh.plen] at this; omega
    have hQl : (P.drop (64 * i)).length = r := by simp [h.sh.plen]; omega
    have Otn : ∀ j, j < r → (O + BitVec.ofNat 64 j).toNat = out.toNat + 64 * i + j := fun j hj => by
      rw [Ot j (by omega), outT _ (by omega)]; omega
    have Itn : ∀ j, j < r → (I + BitVec.ofNat 64 j).toNat = inp.toNat + 64 * i + j := fun j hj => by
      rw [It j (by omega), toNat_add_of_q809l _ _ (by omega)]; omega
    rw [← List.take_append_drop (64 * i) (chacha20Encrypt key ctr nonce P), ← h.sh.outm]
    conv_lhs => rw [hn]
    rw [rb_add]
    congr 1
    · unfold readBytes
      refine List.map_congr_left fun c hc => ?_
      have hc := List.mem_range.mp hc
      rw [rd_wpre_out _ _ _ _ (fun k hk => stkNe c k (by omega) (by omega)) 8 le_rfl,
        tm_rd' _ _ _ _ _ r (fun j hj e => by
          have := congrArg BitVec.toNat e; rw [Otn j (by omega), outT c (by omega)] at this; omega),
        rd_wpre_out _ _ _ _ (fun k hk => stkNe c k (by omega) (by omega)) 8 le_rfl]
    · rw [← hO, enc_drop _ _ _ _ i (by rw [h.sh.plen]; omega), enc_cons _ _ _ _ hQ,
        List.drop_of_length_le (l := P.drop (64 * i)) (by rw [hQl]; omega), enc_nil, List.append_nil,
        List.take_of_length_le (l := P.drop (64 * i)) (by rw [hQl]; omega)]
      apply List.ext_getElem
      · rw [len_rb, xorBytes_len _ _ (by rw [blk_len]; omega), hQl]
      intro j h1 h2
      rw [len_rb] at h1
      simp only [readBytes, List.getElem_map, List.getElem_range, xorBytes, List.getElem_zipWith]
      have OF : ∀ j' k, j' < r → k < 160 → O + BitVec.ofNat 64 j' ≠ F + BitVec.ofNat 64 k := fun j' k hj hk => by
        rw [Ot j' (by omega)]; exact stkNe _ k (by omega) hk
      have IF : ∀ k, k < 160 → I + BitVec.ofNat 64 j ≠ F + BitVec.ofNat 64 k := fun k hk => by
        rw [It j (by omega)]; exact stkNeI _ k (by omega) hk
      have IO : ∀ j', j' < j → I + BitVec.ofNat 64 j ≠ O + BitVec.ofNat 64 j' := fun j' hj' e => by
        rcases X.sod with hs | hd
        · simp only at hs
          have := congrArg BitVec.toNat e
          rw [Itn j (by omega), Otn j' (by omega), hs] at this; omega
        · refine hd (O + BitVec.ofNat 64 j') ?_ ?_
          · show out.toNat ≤ _ ∧ _ < out.toNat + n; rw [Otn j' (by omega)]; omega
          · rw [← e]; show inp.toNat ≤ _ ∧ _ < inp.toNat + n; rw [Itn j (by omega)]; omega
      rw [rd_wpre_out _ _ _ _ (fun k hk => OF j k h1 (by omega)) 8 le_rfl,
        tm_val _ _ _ _ j (by omega) r h1 (by omega) (by rw [hO, toNat_add_of_q809l _ _ (by omega)]; omega),
        tm_rd' _ _ _ _ _ j IO,
        tm_rd' _ _ _ _ _ j (fun j' hj' e => OF j' j (by omega) (by omega) e.symm),
        rd_wpre_out _ _ _ _ (fun k hk => IF k (by omega)) 8 le_rfl,
        rd_wpre _ _ _ j (by omega) 8 le_rfl, if_pos (by omega)]
      have hq : (List.drop (64 * i) P).getD j 0 = V.m.read8 (I + BitVec.ofNat 64 j) := by
        rw [← h.sh.inm, rbD _ _ _ _ (by omega), ← hI]
      have key8 : ∀ L : List (BitVec 32), (sw L (j / 8)).extractLsb' (8 * (j % 8)) 8 =
          (L.getD (j / 4) 0).extractLsb' (8 * (j % 4)) 8 := by
        intro L
        unfold sw
        rw [pk_byte _ _ _ (by omega)]
        split
        · rw [show 2 * (j / 8) = j / 4 by omega, show j % 8 = j % 4 by omega]
        · rw [show 2 * (j / 8) + 1 = j / 4 by omega, show j % 8 - 4 = j % 4 by omega]
      rw [List.getElem_eq_getD 0, hq, List.getElem_eq_getD 0, block_eq,
        ser_get _ j (by rw [List.length_zipWith, iter_len _ _ (initState_len _ _ _), initState_len]; omega),
        hK, key8]
      rfl


/-- The tail from `0x10092c4`: the last partial block, the stack scrub and the epilogue. -/
theorem tail_q809l_oai (X : Cx E F lo out inp n) (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32)
    (i : Nat) (V : Bool → Vw) (hV : ∀ b, TL (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) :
    Reach k E (fun b => mk (E b) (V b) 0x10092c4#64) (Fin E F lo out n key nonce P ctr) := by
  have hR := X.hR
  obtain ⟨r, hr⟩ : ∃ r, r = n - 64 * i := ⟨_, rfl⟩
  have hlt := (hV false).sh.lt
  have hr64 : r < 64 := hr ▸ (hV false).last
  have hr0 : 0 < r := by omega
  obtain ⟨K, hK⟩ : ∃ K : Bool → Nat → BitVec 64, K = fun b => sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) :=
    ⟨_, rfl⟩
  have Vc : ∀ b, Code (V b).m := fun b => X.code' (hV b).sh.frm.w
  have WP := fun b => wpreW X b (V b).m (K b) (hV b).sh.frm.w
  refine kops hR [.subi 0#5 0#5 0x001#12, .add64 1#5 1#5 2#5, .add64 0#5 0#5 2#5, .addSp 4#5 2#5, .neg 2#5 2#5,
    .addLsl 5#5 5#5 6#5, .addLsl 7#5 7#5 8#5, .addLsl 9#5 9#5 10#5, .addLsl 11#5 11#5 12#5, .addLsl 13#5 13#5 14#5,
    .addLsl 15#5 15#5 16#5, .addLsl 17#5 17#5 19#5, .addLsl 20#5 20#5 21#5] rfl 0x82c4 0x10092c4#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) Vc
    (X.ra.seg _ 13 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  have spF : ∀ b, (V b).sp = F := fun b => (hV b).sh.frm.sp
  refine kstpS hR 0x10092f8#64 0x10092fc#64 0x82f8 5#5 7#5 0#64 (adr F 0)
    (fun b => K b 0) (fun b => K b 1) (fun b => wpre (V b).m F (K b) 2) (by decide +kernel)
    (fun b => X.code' (WP b 0 (by omega)).1) (X.ra.at _) rfl rfl
    (fun b => by show ((V b).sp &&& _) = _; rw [spF b]; exact X.fal)
    (fun b => by show (V b).sp + _ = _; rw [spF b]; exact BitVec.add_zero _)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [hK]; exact (hV b).ks 0 (by omega))
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [hK]; exact (hV b).ks 1 (by omega))
    (fun b => (WP b 0 (by omega)).2 0 (by omega)) (fun b => (WP b 0 (by omega)).2 1 (by omega)) (fun b => rfl) ?_
  refine kstpS hR 0x10092fc#64 0x1009300#64 0x82fc 9#5 11#5 0x10#64 (adr F 2)
    (fun b => K b 2) (fun b => K b 3) (fun b => wpre (V b).m F (K b) 4) (by decide +kernel)
    (fun b => X.code' (WP b 2 (by omega)).1) (X.ra.at _) rfl rfl
    (fun b => by show ((V b).sp &&& _) = _; rw [spF b]; exact X.fal)
    (fun b => by show (V b).sp + _ = _; rw [spF b]; rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [hK]; exact (hV b).ks 2 (by omega))
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [hK]; exact (hV b).ks 3 (by omega))
    (fun b => (WP b 2 (by omega)).2 2 (by omega)) (fun b => (WP b 2 (by omega)).2 3 (by omega)) (fun b => rfl) ?_
  refine kstpS hR 0x1009300#64 0x1009304#64 0x8300 13#5 15#5 0x20#64 (adr F 4)
    (fun b => K b 4) (fun b => K b 5) (fun b => wpre (V b).m F (K b) 6) (by decide +kernel)
    (fun b => X.code' (WP b 4 (by omega)).1) (X.ra.at _) rfl rfl
    (fun b => by show ((V b).sp &&& _) = _; rw [spF b]; exact X.fal)
    (fun b => by show (V b).sp + _ = _; rw [spF b]; rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [hK]; exact (hV b).ks 4 (by omega))
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [hK]; exact (hV b).ks 5 (by omega))
    (fun b => (WP b 4 (by omega)).2 4 (by omega)) (fun b => (WP b 4 (by omega)).2 5 (by omega)) (fun b => rfl) ?_
  refine kstpS hR 0x1009304#64 0x1009308#64 0x8304 17#5 20#5 0x30#64 (adr F 6)
    (fun b => K b 6) (fun b => K b 7) (fun b => wpre (V b).m F (K b) 8) (by decide +kernel)
    (fun b => X.code' (WP b 6 (by omega)).1) (X.ra.at _) rfl rfl
    (fun b => by show ((V b).sp &&& _) = _; rw [spF b]; exact X.fal)
    (fun b => by show (V b).sp + _ = _; rw [spF b]; rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [hK]; exact (hV b).ks 6 (by omega))
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [hK]; exact (hV b).ks 7 (by omega))
    (fun b => (WP b 6 (by omega)).2 6 (by omega)) (fun b => (WP b 6 (by omega)).2 7 (by omega)) (fun b => rfl) ?_
  refine bloop X i r hr hr0 hr64 (fun b => wpre (V b).m F (K b) 8) (fun b => (WP b 8 (by omega)).1) _ _ _ ?_ r 0 _
    (by omega) hr0 (fun b => ⟨rfl, by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact spF b, rfl, fun j _ => rfl, ?_, ?_, ?_, ?_⟩)
  rotate_left
  · simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hV b).sh.x0, (hV b).x2, ← hr]; rfl
  · simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hV b).sh.x1, (hV b).x2, ← hr]
  · simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [spF b, (hV b).x2, ← hr]
  · simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hV b).x2, ← hr]
  intro W hW
  have TW := fun b => tmW X b i r hr hr64 hlt _ (WP b 8 (by omega)).1
  have ZP := fun b => wpreW X b (W b).m (fun _ => 0#64) (by rw [(hW b).1]; exact TW b r le_rfl)
  have Wsp : ∀ b, (W b).sp = F := fun b => (hW b).2.1
  refine kstpZ hR 0x1009320#64 0x1009324#64 0x8320 0#64 (adr F 0)
    (fun b => wpre (W b).m F (fun _ => 0#64) 2) (by decide +kernel)
    (fun b => X.code' (ZP b 0 (by omega)).1) (X.ra.at _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp b]; exact X.fal)
    (fun b => by show (W b).sp + _ = _; rw [Wsp b]; exact BitVec.add_zero _)
    (fun b => (ZP b 0 (by omega)).2 0 (by omega)) (fun b => (ZP b 0 (by omega)).2 1 (by omega)) (fun b => rfl) ?_
  refine kstpZ hR 0x1009324#64 0x1009328#64 0x8324 0x10#64 (adr F 2)
    (fun b => wpre (W b).m F (fun _ => 0#64) 4) (by decide +kernel)
    (fun b => X.code' (ZP b 2 (by omega)).1) (X.ra.at _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp b]; exact X.fal)
    (fun b => by show (W b).sp + _ = _; rw [Wsp b]; rfl)
    (fun b => (ZP b 2 (by omega)).2 2 (by omega)) (fun b => (ZP b 2 (by omega)).2 3 (by omega)) (fun b => rfl) ?_
  refine kstpZ hR 0x1009328#64 0x100932c#64 0x8328 0x20#64 (adr F 4)
    (fun b => wpre (W b).m F (fun _ => 0#64) 6) (by decide +kernel)
    (fun b => X.code' (ZP b 4 (by omega)).1) (X.ra.at _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp b]; exact X.fal)
    (fun b => by show (W b).sp + _ = _; rw [Wsp b]; rfl)
    (fun b => (ZP b 4 (by omega)).2 4 (by omega)) (fun b => (ZP b 4 (by omega)).2 5 (by omega)) (fun b => rfl) ?_
  refine kstpZ hR 0x100932c#64 0x1009330#64 0x832c 0x30#64 (adr F 6)
    (fun b => wpre (W b).m F (fun _ => 0#64) 8) (by decide +kernel)
    (fun b => X.code' (ZP b 6 (by omega)).1) (X.ra.at _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp b]; exact X.fal)
    (fun b => by show (W b).sp + _ = _; rw [Wsp b]; rfl)
    (fun b => (ZP b 6 (by omega)).2 6 (by omega)) (fun b => (ZP b 6 (by omega)).2 7 (by omega)) (fun b => rfl) ?_
  have TM := fun b => tail_mem X b (hV b)
  refine epi X 0x8330 (Or.inr rfl) epi_dec2 _ (fun b => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)
    (fun b m => readBytes m out n = chacha20Encrypt (key b) ctr (nonce b) (P b)) (fun b => ?_)
  · show (W b).r 29#5 = _
    rw [(hW b).2.2.2 29#5 (by decide)]; simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hV b).sh.frm.x29
  · exact Wsp b
  · intro q hq
    show (wpre (W b).m F (fun _ => 0#64) 8).read64 _ = _
    rw [(hW b).1, hr, hK]; exact (TM b).2.1 q hq
  · show (W b).r 31#5 = _
    rw [(hW b).2.2.2 31#5 (by decide)]; simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hV b).sh.frm.r31
  · intro j a c; show (W b).v j = _; rw [(hW b).2.2.1]; exact (hV b).sh.frm.v j a c
  · show Wrote _ _ (wpre (W b).m F (fun _ => 0#64) 8)
    rw [(hW b).1, hr, hK]; exact (TM b).1
  · show readBytes (wpre (W b).m F (fun _ => 0#64) 8) out n = _
    rw [(hW b).1, hr, hK]; exact (TM b).2.2


end

end Q783.ChN
end

theorem solution : type_of% @Q783.ChN.tail_q809l_oai := @Q783.ChN.tail_q809l_oai
