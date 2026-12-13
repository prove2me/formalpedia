-- Prove2me | solution 1 for Q794N.mid512_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:30.497731+00:00
-- url     : https://prove2.me/submissions/b139dbdd-167b-4209-99d1-239827834e1e

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_b0.hex_1a.Thm_Q772_Wrote_w64_q809l
import Theorems.hex_90.hex_97.Thm_Q772_canWrite_rw_q809l
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_26.hex_ec.Thm_Q772_clean_write2_q809l
import Theorems.hex_c7.hex_a8.Thm_Q772_code_write64_q809l
import Theorems.hex_a8.hex_07.Thm_Q772_ext_read64_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_fd.hex_70.Thm_Q772_read8_write64_in_q809l
import Theorems.hex_13.hex_00.Thm_Q772_read8_write64_off_q809l
import Theorems.hex_3b.hex_fa.Thm_Q772_rwN_write64_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l
import Theorems.hex_04.hex_c4.Thm_Q794N_RaOutN_at_q809l
import Theorems.hex_1a.hex_a1.Thm_Q794N_RaOutN_seg_q809l
import Theorems.hex_61.hex_40.Thm_Q794N_gadd_q809l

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

/-! ## Loads and stores -/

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

/-! ## Other register and control instructions -/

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


end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q794N.FullC
/-!
# q794n: the 256-byte output, part C (`0x1009874 .. 0x10098a4`) and the loop branch

The three NEON blocks' stores (the third block's input loaded after the first two blocks'
outputs), then `b.hi` back to the loop head or on to the epilogue.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- The shape after a full block, for any view with the right memory and pointers. -/
theorem sh_next (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i : Nat} {V W : Vw} (h : Sh (E b) F lo out inp n key nonce P ctr i V) (hlt : 64 * (i + 1) < n)
    (hm : W.m = wblk V.m (out + BitVec.ofNat 64 (64 * i)) (dI key nonce ctr i V.m inp))
    (hsp : W.sp = V.sp) (hv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat ≤ 15 → W.v j = V.v j)
    (h0 : W.r 0#5 = out + BitVec.ofNat 64 (64 * (i + 1))) (h1 : W.r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 1)))
    (h29 : W.r 29#5 = V.r 29#5) (h31 : W.r 31#5 = V.r 31#5) :
    Sh (E b) F lo out inp n key nonce P ctr (i + 1) W := by
  have BM := blk_mem X b h (by omega) _ (fun j _ => rfl)
  exact ⟨⟨h29.trans h.frm.x29, hsp.trans h.frm.sp, by rw [hm]; exact BM.2.1, h31.trans h.frm.r31,
    fun j a c => by rw [hv j a c]; exact h.frm.v j a c, by rw [hm]; exact BM.1⟩,
    h0, h1, hlt, h.plen, h.nw, by rw [hm]; exact BM.2.2.1, by rw [hm]; exact BM.2.2.2⟩

theorem sh_shv (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i j : Nat} {V : Vw} (M : Memory) (h : Sh (E b) F lo out inp n key nonce P ctr (i + j) (shv out inp V (i + j) M))
    (hlt : 64 * (i + j + 1) < n) :
    Sh (E b) F lo out inp n key nonce P ctr (i + j + 1)
      (shv out inp V (i + j + 1) (wblk M (out + BitVec.ofNat 64 (64 * (i + j))) (dI key nonce ctr (i + j) M inp))) :=
  by
  refine sh_next X b h hlt ?_ rfl (fun _ _ _ => rfl) ?_ ?_ ?_ ?_
  · rfl
  all_goals simp (config := { decide := true }) only [shv, Poly.set, if_true, if_false]

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Setup
/-!
# q794n: the 256-byte path's setup (`0x100938c .. 0x10093bc`), into the loop head `0x10093c0`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem rd128_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 16 → P (x + BitVec.ofNat 64 i)) : m'.read128 x = m.read128 x := by
  unfold Mem.read128
  rw [Q772.read64_congr_q809l h x (fun i hi => hx i (by omega)),
    Q772.read64_congr_q809l h (x + 8#64) (fun i hi => by rw [Cx.fadd_q809l 8 i x]; exact hx _ (by omega))]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Inv512
/-!
# q794n: invariants of the 512-byte loop

The loop keeps `sp = F - 128`: `G = F - 128` holds the rows `A, B, C` (and, during a pass, the
counter rows `D` of the first three NEON blocks); `F .. F + 64` the saved `d8 .. d15`.

The shared shape `Sh` is kept at a virtual view `shv out inp (rv E F) j m` (the frame as the
256-byte path keeps it) with only the memory real.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem off_out (x a : BitVec 64) (o len : Nat) (hx : ¬ (o ≤ x.toNat ∧ x.toNat < o + len))
    (ha1 : o ≤ a.toNat) (ha2 : a.toNat + 8 ≤ o + len) (hn : o + len ≤ 2 ^ 64) : Off x a 8 := by
  unfold Off
  have := x.isLt
  rw [BitVec.toNat_sub]
  by_cases h : x.toNat < o
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - a.toNat + x.toNat = 2 ^ 64 + (x.toNat - a.toNat) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- A full output block leaves the bytes outside the output buffer alone. -/
theorem wblk_rd8 (hon : out.toNat + n ≤ 2 ^ 64) (m : Memory) (j : Nat) (D : Nat → BitVec 64)
    (hj : 64 * (j + 1) ≤ n) (x : BitVec 64) (hx : ¬ InBuf (out, n) x) :
    (wblk m (out + BitVec.ofNat 64 (64 * j)) D).read8 x = m.read8 x := by
  have hx' : ¬ (out.toNat ≤ x.toNat ∧ x.toNat < out.toNat + n) := hx
  have ad : ∀ q, q < 8 → (adr (out + BitVec.ofNat 64 (64 * j)) q).toNat = out.toNat + 64 * j + 8 * q := by
    intro q hq
    rw [adr_eq _ _ hq, Cx.fadd_q809l, toNat_add_of_q809l _ _ (by omega)]; omega
  have of : ∀ q, q < 8 → Off x (adr (out + BitVec.ofNat 64 (64 * j)) q) 8 := fun q hq =>
    off_out x _ out.toNat n hx' (by rw [ad q hq]; omega) (by rw [ad q hq]; omega) hon
  unfold wblk
  rw [read8_write64_off_q809l _ _ _ _ (of 7 (by omega)), read8_write64_off_q809l _ _ _ _ (of 6 (by omega)),
    read8_write64_off_q809l _ _ _ _ (of 5 (by omega)), read8_write64_off_q809l _ _ _ _ (of 4 (by omega)),
    read8_write64_off_q809l _ _ _ _ (of 3 (by omega)), read8_write64_off_q809l _ _ _ _ (of 2 (by omega)),
    read8_write64_off_q809l _ _ _ _ (of 1 (by omega)), read8_write64_off_q809l _ _ _ _ (of 0 (by omega))]

/-- Stack addresses of the 512-byte frame. -/
theorem gtn (hlo : 128 ≤ F.toNat) (c : Nat) (hc : c < 288) (fs : F.toNat + 160 < 2 ^ 64) :
    (F - 128#64 + BitVec.ofNat 64 c).toNat = F.toNat - 128 + c := by
  have e : (F - 128#64).toNat = F.toNat - 128 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [toNat_add_of_q809l _ _ (by omega), e]

theorem gstk (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (c : Nat) (hc : c < 288) :
    stackBelow lo (F + 160#64) (F - 128#64 + BitVec.ofNat 64 c) := by
  have fs := X.fsz
  show lo.toNat ≤ _ ∧ _ < (F + BitVec.ofNat 64 160).toNat
  rw [gtn (by omega) c hc fs, toNat_add_of_q809l _ _ (by omega)]; omega

/-- Out-of-buffer bytes of the 512-byte frame. -/
theorem gno (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (c : Nat) (hc : c < 288) :
    ¬ InBuf (out, n) (F - 128#64 + BitVec.ofNat 64 c) := fun h => X.nso _ h (gstk X hlo c hc)

/-- A full output block leaves a stack quadword alone. -/
theorem wblk_rd128 (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (m : Memory) (j : Nat)
    (D : Nat → BitVec 64) (hj : 64 * (j + 1) ≤ n) (c : Nat) (hc : c + 16 ≤ 288) :
    (wblk m (out + BitVec.ofNat 64 (64 * j)) D).read128 (F - 128#64 + BitVec.ofNat 64 c) =
      m.read128 (F - 128#64 + BitVec.ofNat 64 c) :=
  rd128_congr (P := fun x => ¬ InBuf (out, n) x) (fun x hx => wblk_rd8 X.on m j D hj x hx) _
    (fun t ht => by rw [gadd_q809l]; exact gno X hlo _ (by omega))

theorem wblk_rd64 (X : Cx E F lo out inp n) (m : Memory) (j : Nat)
    (D : Nat → BitVec 64) (hj : 64 * (j + 1) ≤ n) (c : Nat) (hc : c + 8 ≤ 160) :
    (wblk m (out + BitVec.ofNat 64 (64 * j)) D).read64 (F + BitVec.ofNat 64 c) =
      m.read64 (F + BitVec.ofNat 64 c) :=
  Q772.read64_congr_q809l (P := fun x => ¬ InBuf (out, n) x) (fun x hx => wblk_rd8 X.on m j D hj x hx) _
    (fun t ht => by rw [Cx.fadd_q809l]; exact fun h => X.nso _ h (X.stk _ (by omega)))

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Head512
/-!
# q794n: the head of a 512-byte pass (`0x1009a9c .. 0x1009b48`)

The six NEON threads and the scalar block set up, the counter rows of the first three threads
stored at `G + 0x30 .. G + 0x60`, `x4 = 5`, `subs x2, x2, #0x200`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem nv_kr (r : BitVec 5 → BitVec 64) (S : List (BitVec 32)) (hS : S.length = 16)
    (h : ∀ q (hq : q < 8), r (kra[q]'(by simp [kra]; omega)) = zx (lo32 (sw S q)) ∧
      r (krb[q]'(by simp [krb]; omega)) = sw S q >>> 32) : nv r = S := by
  have a0 : r 5#5 = zx (lo32 (sw S 0)) := (h 0 (by omega)).1
  have b0 : r 6#5 = sw S 0 >>> 32 := (h 0 (by omega)).2
  have a1 : r 7#5 = zx (lo32 (sw S 1)) := (h 1 (by omega)).1
  have b1 : r 8#5 = sw S 1 >>> 32 := (h 1 (by omega)).2
  have a2 : r 9#5 = zx (lo32 (sw S 2)) := (h 2 (by omega)).1
  have b2 : r 10#5 = sw S 2 >>> 32 := (h 2 (by omega)).2
  have a3 : r 11#5 = zx (lo32 (sw S 3)) := (h 3 (by omega)).1
  have b3 : r 12#5 = sw S 3 >>> 32 := (h 3 (by omega)).2
  have a4 : r 13#5 = zx (lo32 (sw S 4)) := (h 4 (by omega)).1
  have b4 : r 14#5 = sw S 4 >>> 32 := (h 4 (by omega)).2
  have a5 : r 15#5 = zx (lo32 (sw S 5)) := (h 5 (by omega)).1
  have b5 : r 16#5 = sw S 5 >>> 32 := (h 5 (by omega)).2
  have a6 : r 17#5 = zx (lo32 (sw S 6)) := (h 6 (by omega)).1
  have b6 : r 19#5 = sw S 6 >>> 32 := (h 6 (by omega)).2
  have a7 : r 20#5 = zx (lo32 (sw S 7)) := (h 7 (by omega)).1
  have b7 : r 21#5 = sw S 7 >>> 32 := (h 7 (by omega)).2
  unfold nv nvec
  simp only [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7]
  simp only [sw, lo32_zx_q809l, lo32_pk, hi_pk]
  exact (st16 S hS).symm

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Mid512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the middle of a 512-byte pass (`0x100a1b4 .. 0x100a2a0`)

The scalar block `i` finished, xored with its input and stored at `out + 64 i`; the scalar block
`i + 1` set up; `x4 = 5`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 8000000 in
theorem mid512_q809l_oai (X : Cx E F lo out inp n) (raN : RaOutN E) (hlo : lo.toNat + 128 ≤ F.toNat)
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, A5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i i 5 (V b))
    (cont : ∀ W : Bool → Vw, (∀ b, B5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (i + 1) 5 (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x100a2a4#64) Q) :
    Reach k E (fun b => mk (E b) (V b) 0x100a1b4#64) Q := by
  have hR := X.hR
  have hc : ∀ b, Code (V b).m := fun b => X.code' (hV b).c5.sh.frm.w
  have hge : 512 ≤ n - 64 * i := (hV false).c5.ge
  obtain ⟨S, hS⟩ : ∃ S : Bool → List (BitVec 32), S = fun b => initState (key b) (ctr + BitVec.ofNat 32 i) (nonce b) :=
    ⟨_, rfl⟩
  have S16 : ∀ b, (S b).length = 16 := fun b => by rw [hS]; exact initState_len _ _ _
  have st : ∀ b q (h : q < 8), (V b).r (sreg[q]'(by simp [sreg]; omega)) = sw (S b) q := fun b q h => by
    rw [hS]; exact (hV b).c5.st q h
  have stx : ∀ b (j : BitVec 5) q (h : q < 8), sreg[q]'(by simp [sreg]; omega) = j → (V b).r j = sw (S b) q :=
    fun b j q h e => e ▸ st b q h
  -- the final additions
  refine kops hR seg2L rfl 0x91b4 0x100a1b4#64 (dec_ops _ _ (by decide +kernel)) (by decide) (by decide)
    (by decide) hc (raN.seg_q809l _ 16 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b => seg2L.foldl (fun V op => op.f V) (V b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (seg2L.foldl (fun V op => op.f V) (V b))
      (0x100a1b4#64 + BitVec.ofNat 64 (4 * seg2L.length))) = fun b => mk (E b) (V3 b) 0x100a1f4#64 by
    rw [hV3]; rfl]
  have KS : ∀ b q (hq : q < 8), (V3 b).r (kra[q]'(by simp [kra]; omega)) + ((V3 b).r (krb[q]'(by simp [krb]; omega)) <<< 32)
      = sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) q := by
    intro b q hq
    have e : ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i) = List.zipWith (· + ·) (nv (V b).r) (S b) := by
      rw [(hV b).nv, hS]; rfl
    rw [e, ks_regs _ _ (by simp [nv, nvec]) (S16 b) q hq]
    have zt : ∀ j ∈ wregs, (V b).r j = zx (lo32 ((V b).r j)) := (hV b).zx
    have so : ∀ (j : BitVec 5) (p : Nat) (hp : p < 8), sreg[p]'(by simp [sreg]; omega) = j → (V b).r j = sw (S b) p :=
      fun j p hp e => stx b j p hp e
    rw [hV3]
    obtain _|_|_|_|_|_|_|_|q := q
    all_goals first
      | omega
      | simp (config := { decide := true }) only [seg2L, List.foldl, Op.f, setR_r, Poly.set, if_true, if_false]
        refine ks_q _ _ _ _ _ _ _ rfl (zt _ (by decide)) (so _ _ (by omega) rfl)
  have V3V : ∀ b, (V3 b).m = (V b).m ∧ (V3 b).sp = (V b).sp ∧ (V3 b).ps = (V b).ps ∧ (V3 b).v = (V b).v ∧
      ∀ j, j ∉ wregs → (V3 b).r j = (V b).r j := fun b => by
    rw [hV3]
    refine ⟨rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    simp only [wregs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [seg2L, List.foldl, Op.f, setR_r, Poly.set, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1,
      hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, if_false]
  have V3c : ∀ b, Code (V3 b).m := fun b => by rw [(V3V b).1]; exact hc b
  have rr : ∀ b (j : BitVec 5), j ∉ wregs → (V3 b).r j = (V b).r j := fun b => (V3V b).2.2.2.2
  -- the block output
  obtain ⟨I, hI⟩ : ∃ I, I = inp + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = out + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  have RDI : ∀ b j, j < 8 → (V b).m.canRead (adr I j) 8 = true := fun b j hj => by
    rw [adr_eq _ _ hj]
    refine canRead_of 8 _ (fun c hc => ?_)
    rw [hI, Cx.fadd_q809l, Cx.fadd_q809l]
    refine readable_congr ((hV b).c5.sh.frm.w.perm _) ((hV b).c5.sh.frm.w.vm _) (X.rdi b _ ?_)
    show inp.toNat ≤ _ ∧ _ < inp.toNat + n
    rw [toNat_add_of_q809l _ _ (by have := X.inn; omega)]; omega
  have RWO : ∀ b j, j < 8 → RwN (V b).m (adr O j) 8 := fun b j hj c hc => by
    rw [adr_eq _ _ hj, hO, Cx.fadd_q809l, Cx.fadd_q809l]
    refine (hV b).c5.sh.frm.w.isRw (X.rwo b _ ?_)
    show out.toNat ≤ _ ∧ _ < out.toNat + n
    rw [toNat_add_of_q809l _ _ (by have := X.on; omega)]; omega
  have KSx : ∀ b (j1 j2 : BitVec 5) q (hq : q < 8), kra[q]'(by simp [kra]; omega) = j1 →
      krb[q]'(by simp [krb]; omega) = j2 →
      (V3 b).r j1 + ((V3 b).r j2 <<< 32) = sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) q :=
    fun b j1 j2 q hq e1 e2 => e1 ▸ e2 ▸ KS b q hq
  obtain ⟨D, hD⟩ : ∃ D : Bool → Nat → BitVec 64, D = fun b j => dI (key b) (nonce b) ctr i (V b).m inp j :=
    ⟨_, rfl⟩
  have DD : ∀ b j, j < 8 → D b j = sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) j ^^^ (V b).m.read64 (adr I j) :=
    fun b j _ => by rw [hD, hI]; rfl
  refine kops hR [.addLsl 5#5 5#5 6#5, .addLsl 7#5 7#5 8#5] rfl 0x91f4 0x100a1f4#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) V3c
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x100a1fc#64 0x100a200#64 0x91fc 6#5 8#5 1#5 0#64 (adr I 0)
    (fun b => (V b).m.read64 (adr I 0)) (fun b => (V b).m.read64 (adr I 1)) (by decide +kernel)
    V3c (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 1#5 (by decide), (hV b).c5.x1, ← hI]; exact BitVec.add_zero _)
    (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 0 (by omega))
    (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 1 (by omega))
    (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl)
    (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl) ?_
  refine kops hR [.addLsl 9#5 9#5 10#5, .addLsl 11#5 11#5 12#5] rfl 0x9200 0x100a200#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) V3c
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x100a208#64 0x100a20c#64 0x9208 10#5 12#5 1#5 0x10#64 (adr I 2)
    (fun b => (V b).m.read64 (adr I 2)) (fun b => (V b).m.read64 (adr I 3)) (by decide +kernel)
    V3c (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 1#5 (by decide), (hV b).c5.x1, ← hI]; rfl)
    (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 2 (by omega))
    (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 3 (by omega))
    (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl)
    (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl) ?_
  refine kops hR [.addLsl 13#5 13#5 14#5, .addLsl 15#5 15#5 16#5] rfl 0x920c 0x100a20c#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) V3c
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x100a214#64 0x100a218#64 0x9214 14#5 16#5 1#5 0x20#64 (adr I 4)
    (fun b => (V b).m.read64 (adr I 4)) (fun b => (V b).m.read64 (adr I 5)) (by decide +kernel)
    V3c (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 1#5 (by decide), (hV b).c5.x1, ← hI]; rfl)
    (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 4 (by omega))
    (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 5 (by omega))
    (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl)
    (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl) ?_
  refine kops hR [.addLsl 17#5 17#5 19#5, .addLsl 20#5 20#5 21#5] rfl 0x9218 0x100a218#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) V3c
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x100a220#64 0x100a224#64 0x9220 19#5 21#5 1#5 0x30#64 (adr I 6)
    (fun b => (V b).m.read64 (adr I 6)) (fun b => (V b).m.read64 (adr I 7)) (by decide +kernel)
    V3c (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 1#5 (by decide), (hV b).c5.x1, ← hI]; rfl)
    (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 6 (by omega))
    (fun b => by show (V3 b).m.canRead _ _ = _; rw [(V3V b).1]; exact RDI b 7 (by omega))
    (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl)
    (fun b => by show (V3 b).m.read64 _ = _; rw [(V3V b).1] <;> rfl) ?_
  refine kops hR [.addi 1#5 1#5 0x040#12, .eor64 5#5 5#5 6#5, .eor64 7#5 7#5 8#5, .eor64 9#5 9#5 10#5,
    .eor64 11#5 11#5 12#5, .eor64 13#5 13#5 14#5, .eor64 15#5 15#5 16#5, .eor64 17#5 17#5 19#5,
    .eor64 20#5 20#5 21#5] rfl 0x9224 0x100a224#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) V3c
    (raN.seg_q809l _ 9 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  have MC : ∀ b k, k ≤ 8 → Code (wpre (V3 b).m O (D b) k) ∧
      ∀ j, j < 8 → RwN (wpre (V3 b).m O (D b) k) (adr O j) 8 := by
    intro b k hk
    induction k with
    | zero => exact ⟨V3c b, fun j hj => by show RwN (V3 b).m _ _; rw [(V3V b).1]; exact RWO b j hj⟩
    | succ k ih =>
      have ih := ih (by omega)
      exact ⟨code_write64_q809l _ ih.1 (ih.2 k (by omega)), fun j hj => rwN_write64_q809l _ _ (ih.2 j hj)⟩
  refine kstpX hR 0x100a248#64 0x100a24c#64 0x9248 5#5 7#5 0#5 0#64 (adr O 0)
    (fun b => D b 0) (fun b => D b 1) (fun b => wpre (V3 b).m O (D b) 2) (by decide +kernel) (fun b => (MC b 0 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 0#5 (by decide), (hV b).c5.x0, ← hO] <;> first | rfl | exact BitVec.add_zero _)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 5#5 6#5 0 (by omega) rfl rfl, DD b 0 (by omega)])
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 7#5 8#5 1 (by omega) rfl rfl, DD b 1 (by omega)])
    (fun b => (MC b 0 (by omega)).2 0 (by omega)) (fun b => (MC b 0 (by omega)).2 1 (by omega)) (fun b => rfl) ?_
  refine kops hR [.addi 28#5 28#5 0x001#12, .movw 5#5 22#5, .lsr32 6#5 22#5] rfl 0x924c 0x100a24c#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (fun b => (MC b 2 (by omega)).1)
    (raN.seg_q809l _ 3 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kstpX hR 0x100a258#64 0x100a25c#64 0x9258 9#5 11#5 0#5 0x10#64 (adr O 2)
    (fun b => D b 2) (fun b => D b 3) (fun b => wpre (V3 b).m O (D b) 4) (by decide +kernel) (fun b => (MC b 2 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 0#5 (by decide), (hV b).c5.x0, ← hO] <;> first | rfl | exact BitVec.add_zero _)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 9#5 10#5 2 (by omega) rfl rfl, DD b 2 (by omega)])
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 11#5 12#5 3 (by omega) rfl rfl, DD b 3 (by omega)])
    (fun b => (MC b 2 (by omega)).2 2 (by omega)) (fun b => (MC b 2 (by omega)).2 3 (by omega)) (fun b => rfl) ?_
  refine kops hR [.movw 7#5 23#5, .lsr32 8#5 23#5] rfl 0x925c 0x100a25c#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (fun b => (MC b 4 (by omega)).1)
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kstpX hR 0x100a264#64 0x100a268#64 0x9264 13#5 15#5 0#5 0x20#64 (adr O 4)
    (fun b => D b 4) (fun b => D b 5) (fun b => wpre (V3 b).m O (D b) 6) (by decide +kernel) (fun b => (MC b 4 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 0#5 (by decide), (hV b).c5.x0, ← hO] <;> first | rfl | exact BitVec.add_zero _)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 13#5 14#5 4 (by omega) rfl rfl, DD b 4 (by omega)])
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 15#5 16#5 5 (by omega) rfl rfl, DD b 5 (by omega)])
    (fun b => (MC b 4 (by omega)).2 4 (by omega)) (fun b => (MC b 4 (by omega)).2 5 (by omega)) (fun b => rfl) ?_
  refine kops hR [.movw 9#5 24#5, .lsr32 10#5 24#5] rfl 0x9268 0x100a268#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (fun b => (MC b 6 (by omega)).1)
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kstpX hR 0x100a270#64 0x100a274#64 0x9270 17#5 20#5 0#5 0x30#64 (adr O 6)
    (fun b => D b 6) (fun b => D b 7) (fun b => wpre (V3 b).m O (D b) 8) (by decide +kernel) (fun b => (MC b 6 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [rr b 0#5 (by decide), (hV b).c5.x0, ← hO] <;> first | rfl | exact BitVec.add_zero _)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 17#5 19#5 6 (by omega) rfl rfl, DD b 6 (by omega)])
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [KSx b 20#5 21#5 7 (by omega) rfl rfl, DD b 7 (by omega)])
    (fun b => (MC b 6 (by omega)).2 6 (by omega)) (fun b => (MC b 6 (by omega)).2 7 (by omega)) (fun b => rfl) ?_
  refine kops hR [.addi 0#5 0#5 0x040#12, .movw 11#5 25#5, .lsr32 12#5 25#5, .movw 13#5 26#5, .lsr32 14#5 26#5,
    .movw 15#5 27#5, .lsr32 16#5 27#5, .movw 17#5 28#5, .lsr32 19#5 28#5, .movw 20#5 30#5, .lsr32 21#5 30#5,
    .movz 4#5 0x0005#16] rfl 0x9274 0x100a274#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (fun b => (MC b 8 (by omega)).1)
    (raN.seg_q809l _ 12 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  suffices H : ∀ W : Bool → Vw, (∀ b, (W b).m = wblk (V b).m O (D b) ∧ (W b).sp = (V b).sp ∧
      (W b).v = (V b).v ∧ (W b).ps = (V b).ps ∧ (W b).r 0#5 = O + BitVec.ofNat 64 64 ∧
      (W b).r 1#5 = I + BitVec.ofNat 64 64 ∧ (W b).r 4#5 = BitVec.ofNat 64 5 ∧
      (∀ j : BitVec 5, j ∈ [2#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 30#5, 29#5, 31#5] → (W b).r j = (V b).r j) ∧
      (W b).r 28#5 = (V b).r 28#5 + (0x001#12).zeroExtend 64 ∧
      (∀ q (hq : q < 8), (W b).r (kra[q]'(by simp [kra]; omega)) = zx (lo32 ((W b).r (sreg[q]'(by simp [sreg]; omega)))) ∧
        (W b).r (krb[q]'(by simp [krb]; omega)) = (W b).r (sreg[q]'(by simp [sreg]; omega)) >>> 32)) →
      Reach k E (fun b => mk (E b) (W b) 0x100a2a4#64) Q by
    refine H _ (fun b => ⟨?_, (V3V b).2.1, (V3V b).2.2.2.1, (V3V b).2.2.1, ?_, ?_, ?_, fun j hj => ?_, ?_,
      fun q hq => ?_⟩)
    · show wpre (V3 b).m O (D b) 8 = _
      rw [(V3V b).1]; rfl
    · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; rw [rr b 0#5 (by decide), (hV b).c5.x0, ← hO]; rfl
    · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; rw [rr b 1#5 (by decide), (hV b).c5.x1, ← hI]; rfl
    · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact rr b _ (by decide))
    · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; rw [rr b 28#5 (by decide)]
    · obtain _|_|_|_|_|_|_|_|q := q
      all_goals first
        | omega
        | (simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, kra, krb, sreg,
            List.getElem_cons_zero, List.getElem_cons_succ] <;> exact ⟨rfl, rfl⟩)
  intro W hW
  refine cont W (fun b => ?_)
  obtain ⟨Wm, Wsp, Wv, Wps, W0, W1, W4, Wr, W28, Wk⟩ := hW b
  have hlt : 64 * (i + 0 + 1) < n := by omega
  have SH := sh_shv X b (i := i) (j := 0) (V := rv (E b) F) (V b).m (hV b).c5.sh hlt
  have st' : ∀ q (hq : q < 8), (W b).r (sreg[q]'(by simp [sreg]; omega)) =
      sw (initState (key b) (ctr + BitVec.ofNat 32 (i + 1)) (nonce b)) q := by
    intro q hq
    by_cases h6 : q = 6
    · subst h6
      show (W b).r 28#5 = _
      rw [W28, stx b 28#5 6 (by omega) rfl, hS]
      simp only [sw, initState_eq, List.getD]
      show pk (ctr + BitVec.ofNat 32 i) _ + _ = pk (ctr + BitVec.ofNat 32 (i + 1)) _
      rw [pk_inc _ _ ?_]
      · congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · have := (hV b).c5.sh.nw
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : i + 1 < (n + 63) / 64 := by omega
        omega
    · have hm : sreg[q]'(by simp [sreg]; omega) ∈ [2#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 30#5, 29#5, 31#5] := by
        obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | simp [sreg]
      rw [Wr _ hm, st b q hq, hS]
      exact sw_ctr _ _ _ _ q hq h6
  have e0 : F - 128#64 = F - 128#64 + BitVec.ofNat 64 0 := by simp
  have RD : ∀ c, c + 16 ≤ 288 → (W b).m.read128 (F - 128#64 + BitVec.ofNat 64 c) =
      (V b).m.read128 (F - 128#64 + BitVec.ofNat 64 c) := fun c hc => by
    rw [Wm, hO]; exact wblk_rd128 X hlo _ i _ (by omega) c hc
  have RD0 : (W b).m.read128 (F - 128#64) = (V b).m.read128 (F - 128#64) := by
    rw [e0]; exact RD 0 (by omega)
  have RD16 := RD 16 (by omega)
  have RD32 := RD 32 (by omega)
  refine ⟨⟨?_, ?_, ?_, (hV b).c5.ge, ?_, ?_, ?_, ?_, ?_, st', fun t ht => ?_, ?_, ?_, fun q hq => ?_⟩, W4, ?_, ?_⟩
  · rw [Wm, hO, hD]; exact SH
  · rw [W0, hO, Cx.fadd_q809l, show 64 * i + 64 = 64 * (i + 1) by omega]
  · rw [W1, hI, Cx.fadd_q809l, show 64 * i + 64 = 64 * (i + 1) by omega]
  · rw [Wr 2#5 (by decide)]; exact (hV b).c5.x2
  · rw [Wps]; exact (hV b).c5.ps
  · rw [Wr 29#5 (by decide)]; exact (hV b).c5.x29
  · rw [Wr 31#5 (by decide)]; exact (hV b).c5.r31
  · rw [Wsp]; exact (hV b).c5.sp
  · rw [RD0, RD16, RD32, RD (48 + 16 * t) (by omega)]; exact (hV b).c5.sd t ht
  · rw [RD0, RD16, RD32, Wv]; exact (hV b).c5.d30
  · rw [Wv]; exact (hV b).c5.one
  · rw [Wm, hO, wblk_rd64 X _ i _ (by omega) (8 * q) (by omega)]; exact (hV b).c5.dsv q hq
  · exact nv_kr _ _ (initState_len _ _ _) (fun q hq => by rw [(Wk q hq).1, (Wk q hq).2, st' q hq]; exact ⟨rfl, rfl⟩)
  · rw [Wv]; exact (hV b).t

end

end Q794N
end

theorem solution : type_of% @Q794N.mid512_q809l_oai := @Q794N.mid512_q809l_oai
