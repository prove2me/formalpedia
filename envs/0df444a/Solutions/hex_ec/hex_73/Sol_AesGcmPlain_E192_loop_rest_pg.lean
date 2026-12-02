-- Prove2me | solution 1 for AesGcmPlain.E192.loop_rest_pg
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:51:58.66047+00:00
-- url     : https://prove2.me/submissions/090c37b6-e1f3-4083-8fb3-da2683abd7ca

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_16.hex_24.Def_PlnG000

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.MkS
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Int
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Sym
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmPlain.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmPlain

namespace T

open Arm64 AesGcmAllFw

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl, rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f,
    hs.trans h.sp⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmAllFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl rfl

/-- An integer instruction that writes one register and moves `pc`. -/
theorem agree_int {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0)
    (e : s' = (s.writeReg64 (.gpr n) x).advancePC) : Agree s0 s' (σ.setX n a) := by
  subst e
  exact agree_same (agree_writeX h n hn a x hx) rfl rfl rfl rfl rfl

theorem eff_int (i : Instr) (s : State) (hi : isMem i = false) : eff i s = execInstWithSvc id i s := by
  cases i <;> first | rfl | (simp [isMem] at hi)

theorem eff_mk (i : Instr) (s : State) (hi : isMem i = false) :
    eff i s = execInstWithSvc id i (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
  rw [AesGcmAllFw.mkS_self, eff_int i s hi]

theorem mk_int (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    mkS s (s.pc + 4#64) (upd s.regs.regs n x) s.sp s.pstate s.mem s.vregs.regs =
      (s.writeReg64 (.gpr n) x).advancePC := by
  rw [writeGpr s n hn]; rfl

theorem sound1A {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstepA i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstepA at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 24#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 8#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d
    have e : eff (.simdInsDup true true 8#5 8#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (getSimdLane (s.vregs.regs n) 64 1))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i n d
    have e : eff (.simdInsDup true true 24#5 0#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (getSimdLane (s.vregs.regs n) 64 0))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]
  · rename_i t n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show ((s.writeVReg128 a (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).writeVReg128 c
      (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off + 16#64))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i a c n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 a (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) c (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine agree_same (agree_write h t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i _ n t hn
    have h0 : Agree s0 (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs t)))
        { σ with m := .w128 σ.m (σ.x n) (σ.v t) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + (s.regs.regs k >>> 3)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift d n k hd hn hk]; exact mk_int s d hd _

theorem sound1B {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstepB i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstepB at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (0#64 - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
      AesGcmAllFw.awc_sub, hd, hk]
  · rename_i n imm hn
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_imm n hn]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~(imm.zeroExtend 64)) true).2
    rw [← h.x]; rfl
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d imm hd
    refine agree_int h d hd _ (s.sp + imm.zeroExtend 64) (by simp only [A.den, h.sp]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_gpr_sp d hd]; exact mk_int s d hd _
  · rename_i d n mask hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& mask) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_and_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs k) (by simp only [← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_mov d k hd hk]; exact mk_int s d hd _
  · rename_i d hd
    refine agree_int h d hd _ (~~~(0#64)) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
      shift64, hd]
  · rename_i d imm k hd
    refine agree_int h d hd _ ((imm.zeroExtend 64) <<< k) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execMoveWide, State.writeReg, hd]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> ((s.regs.regs k).toNat % 64))
      (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64, hd, hn, hk]
  · rename_i d n k c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else s.regs.regs k)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    exact AesGcmAllFw.ex_csel c d n k hd hn hk
  · rename_i d n c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else 0#64)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    by_cases hc : ConditionHolds c s.pstate = true <;>
      simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hc]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n ^^^ s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& ~~~(s.regs.regs k)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]
  · rename_i d n k a hg
    simp only [not_or, Nat.not_le] at hg
    obtain ⟨hd, hn, hk, ha⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n ||| (s.regs.regs k <<< a)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk,
      Nat.mod_eq_of_lt ha]
  · rename_i d n k hg
    simp only [not_or, not_not] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    subst hk
    refine agree_int h d hd _ (zw (s.regs.regs k)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32,
      shiftVal, shift32, hd, hn, zw]
  · rename_i d n hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (revW (s.regs.regs n)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, State.readReg, State.writeReg, State.readReg32, hd, hn, revW, zw]
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (addW (s.regs.regs n) imm) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd, hn, addW, zw]
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (subW (s.regs.regs n) imm) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd, hn, subW, zw]
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d n r hg
    simp only [not_or, Nat.not_le] at hg
    obtain ⟨hd, hn, hr⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> r) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_bitfield .UBFM d n hd hn r 63, ← mk_int s d hd]
    simp +decide [evalBitfield, Nat.mod_eq_of_lt hr]
  · rename_i n d hn
    have e : eff (.fmovGprVec true 1#2 0#2 7#3 n d) s =
        (s.writeVReg128 d ((s.readReg64 (.gpr n)).zeroExtend 128)).advancePC := by
      simp [eff, execInstWithSvc, State.writeVReg64, Reg.fromZRBits, hn]
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, A.den, ← hx n hn]
  · rename_i n d hn
    have e : eff (.fmovGprVec true 2#2 1#2 7#3 n d) s =
        (s.writeVReg128 d (s.readReg64 (.gpr n) ++ (s.vregs.regs d).truncate 64)).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read, Reg.fromZRBits, hn]
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, A.den, ← hx n hn, ← h.v]
  · rename_i n d
    have e : eff (.simdDupScalar 24#5 n d) s =
        (s.writeVReg128 d (evalSimdDupScalar 24#5 (s.vregs.regs n))).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read]
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i d
    have e : eff (.simdImmShift false false 0#4 6#3 28#5 2#5 d) s = (s.writeVReg128 d c2c2).advancePC := by
      simp [eff, execInstWithSvc, c2c2]
    rw [e]
    exact agree_same (agree_write h d _ _ rfl) rfl rfl rfl rfl rfl
  · rename_i n d hd
    have e : eff (.simdInsDup true false 8#5 7#4 n d) s =
        (s.writeReg64 (.gpr d) ((getSimdLane (s.vregs.regs n) 64 0).truncate 64)).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read, State.writeReg, Reg.fromZRBits, hd]
    rw [e]
    exact agree_same (agree_writeX h d hd _ _ (by simp only [A.den, ← h.v])) rfl rfl rfl rfl rfl
  · rename_i n d hd
    have e : eff (.simdInsDup true false 24#5 7#4 n d) s =
        (s.writeReg64 (.gpr d) ((getSimdLane (s.vregs.regs n) 64 1).truncate 64)).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read, State.writeReg, Reg.fromZRBits, hd]
    rw [e]
    exact agree_same (agree_writeX h d hd _ _ (by simp only [A.den, ← h.v])) rfl rfl rfl rfl rfl
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    have e : eff (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off)) s =
        ((s.writeReg64 (.gpr a) (s.mem.read64 (s.readReg64 (.gpr n) + off))).writeReg64 (.gpr b)
          (s.mem.read64 (s.readReg64 (.gpr n) + off + 8#64))).advancePC := rfl
    rw [e]
    refine agree_same (agree_writeX (agree_writeX h a ha _ _ ?_) b hb _ _ ?_) rfl rfl rfl rfl rfl
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    have e : eff (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr n) off)) s =
        (((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 (.gpr a)
          (s.mem.read64 (s.readReg64 (.gpr n)))).writeReg64 (.gpr b)
          (s.mem.read64 (s.readReg64 (.gpr n) + 8#64))).advancePC := rfl
    rw [e]
    refine agree_same (agree_writeX (agree_writeX (agree_writeX h n hn _ _ ?_) a ha _ _ ?_) b hb _ _ ?_)
      rfl rfl rfl rfl rfl
    · simp only [A.den, ← hx n hn]
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← hx n hn, ← hx a ha, ← hx b hb]; rfl
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    have h0 : Agree s0 (s.setMem ((s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 (.gpr a))).write64
        (s.readReg64 (.gpr n) + 8#64) (s.readReg64 (.gpr b))))
        { σ with m := .w64 (.w64 σ.m (σ.x n) (σ.x a)) (.add (σ.x n) 8#64) (σ.x b) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← hx n hn, ← hx a ha, ← hx b hb]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ht⟩ := hg
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← hx n hn, ← hx t ht]; rfl
  · rename_i _ n t hn
    have h1 := agree_writeX h n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n t hn
    have h1 := agree_writeX h n hn (.add (σ.x n) 32#64) (s.readReg64 (.gpr n) + 32#64)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) (t + 1#5) (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  unfold sstep at hs
  cases hA : sstepA i σ with
  | some r => simp only [hA, Option.some.injEq] at hs; subst hs; exact sound1A hA h
  | none =>
    simp only [hA] at hs
    exact sound1B hs h

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end T
end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E192.E192L1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `E192L1`
(function offsets 0x348 to 0x4dc of `aes_gcm_enc_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.E192L1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem sym_ok : (T.run iE192L1 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iE192L1 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iE192L1 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) ((0x040#12).zeroExtend 64)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iE192L1 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + ((0x040#12).zeroExtend 64)) := by
  rw [(agree s).x, sym_x0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x2 : sym.x 2#5 = (.reg 2#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iE192L1 s).regs.regs 2#5 =
    (s.regs.regs 2#5) := by
  rw [(agree s).x, sym_x2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x5 : sym.x 5#5 = (.reg 5#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x5 (s : State) : (runI iE192L1 s).regs.regs 5#5 =
    (s.regs.regs 5#5) := by
  rw [(agree s).x, sym_x5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x9 : sym.x 9#5 = (.orl (.reg 11#5) (.revw (.addw (.reg 12#5) 0x001#12)) 32) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x9 (s : State) : (runI iE192L1 s).regs.regs 9#5 =
    ((s.regs.regs 11#5) ||| ((revW (addW (s.regs.regs 12#5) 0x001#12)) <<< 32)) := by
  rw [(agree s).x, sym_x9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iE192L1 s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x11 : sym.x 11#5 = (.reg 11#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x11 (s : State) : (runI iE192L1 s).regs.regs 11#5 =
    (s.regs.regs 11#5) := by
  rw [(agree s).x, sym_x11]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x12 : sym.x 12#5 = (.addw (.reg 12#5) 0x001#12) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x12 (s : State) : (runI iE192L1 s).regs.regs 12#5 =
    (addW (s.regs.regs 12#5) 0x001#12) := by
  rw [(agree s).x, sym_x12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

/-- The general registers the segment writes are among `[0#5, 6#5, 7#5, 9#5, 12#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 6#5, 7#5, 9#5, 12#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5] : List (BitVec 5))) :
    (runI iE192L1 s).regs.regs r = s.regs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([0#5, 6#5, 7#5, 9#5, 12#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5] : List (BitVec 5)) → decide (sym.x r = .reg r) = true := by
    decide +kernel
  rw [(agree s).x, of_decide_eq_true (h' r h)]; simp only [T.A.den]
/-- The vector registers the segment writes are among `[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 30#5, 31#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 30#5, 31#5] : List (BitVec 5))) :
    (runI iE192L1 s).vregs.regs r = s.vregs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 30#5, 31#5] : List (BitVec 5)) → decide (sym.v r = .v r) = true := by
    decide +kernel
  rw [(agree s).v, of_decide_eq_true (h' r h)]; simp only [T.E.den]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iE192L1 s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmPlain.E192L1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainF.E192.E192L2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `E192L2`
(function offsets 0x4e0 to 0x644 of `aes_gcm_enc_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.E192L2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem sym_ok : (T.run iE192L2 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iE192L2 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iE192L2 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.fmovHi (.reg 9#5) (.fmovD (.reg 10#5))) := by decide +kernel
theorem out_v0 (s : State) : (runI iE192L2 s).vregs.regs 0#5 =
    ((s.regs.regs 9#5) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64) := by
  rw [(agree s).v, sym_v0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v1 : sym.v 1#5 = (.fmovHi (.orl (.reg 11#5) (.revw (.addw (.reg 12#5) 0x001#12)) 32) (.fmovD (.reg 10#5))) := by decide +kernel
theorem out_v1 (s : State) : (runI iE192L2 s).vregs.regs 1#5 =
    (((s.regs.regs 11#5) ||| ((revW (addW (s.regs.regs 12#5) 0x001#12)) <<< 32)) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v2 : sym.v 2#5 = (.fmovHi (.orl (.reg 11#5) (.revw (.addw (.addw (.reg 12#5) 0x001#12) 0x001#12)) 32) (.fmovD (.reg 10#5))) := by decide +kernel
theorem out_v2 (s : State) : (runI iE192L2 s).vregs.regs 2#5 =
    (((s.regs.regs 11#5) ||| ((revW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12)) <<< 32)) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.xor (.fmovHi (.reg 7#5) (.fmovD (.reg 6#5))) (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.v 0#5))))))))))) := by decide +kernel
theorem out_v4 (s : State) : (runI iE192L2 s).vregs.regs 4#5 =
    (((s.regs.regs 7#5) ++ ((((s.regs.regs 6#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (s.vregs.regs 0#5))))))) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.xor (.fmovHi (.reg 20#5) (.fmovD (.reg 19#5))) (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.v 1#5))))))))))) := by decide +kernel
theorem out_v5 (s : State) : (runI iE192L2 s).vregs.regs 5#5 =
    (((s.regs.regs 20#5) ++ ((((s.regs.regs 19#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (s.vregs.regs 1#5))))))) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.xor (.fmovHi (.reg 22#5) (.fmovD (.reg 21#5))) (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.v 2#5))))))))))))) := by decide +kernel
theorem out_v6 (s : State) : (runI iE192L2 s).vregs.regs 6#5 =
    (((s.regs.regs 22#5) ++ ((((s.regs.regs 21#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (s.vregs.regs 2#5)))))))) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.xor (.fmovHi (.reg 24#5) (.fmovD (.reg 23#5))) (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.mc (.aese (.v 23#5) (.v 3#5))))))))))))))) := by decide +kernel
theorem out_v7 (s : State) : (runI iE192L2 s).vregs.regs 7#5 =
    (((s.regs.regs 24#5) ++ ((((s.regs.regs 23#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (rnd (s.vregs.regs 23#5) (s.vregs.regs 3#5))))))))) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.reg 0#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iE192L2 s).regs.regs 0#5 =
    (s.regs.regs 0#5) := by
  rw [(agree s).x, sym_x0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x2 : sym.x 2#5 = (.add (.add (.add (.add (.reg 2#5) 16#64) 16#64) 16#64) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iE192L2 s).regs.regs 2#5 =
    (((((s.regs.regs 2#5) + 16#64) + 16#64) + 16#64) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x9 : sym.x 9#5 = (.orl (.reg 11#5) (.revw (.addw (.addw (.addw (.reg 12#5) 0x001#12) 0x001#12) 0x001#12)) 32) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x9 (s : State) : (runI iE192L2 s).regs.regs 9#5 =
    ((s.regs.regs 11#5) ||| ((revW (addW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12) 0x001#12)) <<< 32)) := by
  rw [(agree s).x, sym_x9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x12 : sym.x 12#5 = (.addw (.addw (.addw (.reg 12#5) 0x001#12) 0x001#12) 0x001#12) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x12 (s : State) : (runI iE192L2 s).regs.regs 12#5 =
    (addW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12) 0x001#12) := by
  rw [(agree s).x, sym_x12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

/-- The general registers the segment writes are among `[2#5, 9#5, 12#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([2#5, 9#5, 12#5] : List (BitVec 5))) :
    (runI iE192L2 s).regs.regs r = s.regs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([2#5, 9#5, 12#5] : List (BitVec 5)) → decide (sym.x r = .reg r) = true := by
    decide +kernel
  rw [(agree s).x, of_decide_eq_true (h' r h)]; simp only [T.A.den]
/-- The vector registers the segment writes are among `[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 9#5, 10#5, 11#5, 30#5, 31#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 9#5, 10#5, 11#5, 30#5, 31#5] : List (BitVec 5))) :
    (runI iE192L2 s).vregs.regs r = s.vregs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 9#5, 10#5, 11#5, 30#5, 31#5] : List (BitVec 5)) → decide (sym.v r = .v r) = true := by
    decide +kernel
  rw [(agree s).v, of_decide_eq_true (h' r h)]; simp only [T.E.den]

theorem sym_m : sym.m = (.w128 (.w128 (.w128 (.w128 .init (.reg 2#5) (.xor (.fmovHi (.reg 7#5) (.fmovD (.reg 6#5))) (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.v 0#5)))))))))))) (.add (.reg 2#5) 16#64) (.xor (.fmovHi (.reg 20#5) (.fmovD (.reg 19#5))) (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.v 1#5)))))))))))) (.add (.add (.reg 2#5) 16#64) 16#64) (.xor (.fmovHi (.reg 22#5) (.fmovD (.reg 21#5))) (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.v 2#5)))))))))))))) (.add (.add (.add (.reg 2#5) 16#64) 16#64) 16#64) (.xor (.fmovHi (.reg 24#5) (.fmovD (.reg 23#5))) (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.mc (.aese (.v 23#5) (.v 3#5)))))))))))))))) := by decide +kernel
theorem out_mem (s : State) : (runI iE192L2 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) (((s.regs.regs 7#5) ++ ((((s.regs.regs 6#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (s.vregs.regs 0#5)))))))) ((s.regs.regs 2#5) + 16#64) (((s.regs.regs 20#5) ++ ((((s.regs.regs 19#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (s.vregs.regs 1#5)))))))) (((s.regs.regs 2#5) + 16#64) + 16#64) (((s.regs.regs 22#5) ++ ((((s.regs.regs 21#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (s.vregs.regs 2#5))))))))) ((((s.regs.regs 2#5) + 16#64) + 16#64) + 16#64) (((s.regs.regs 24#5) ++ ((((s.regs.regs 23#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (rnd (s.vregs.regs 23#5) (s.vregs.regs 3#5)))))))))) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 0#5) ∧ p.2 = (.reg 5#5))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.reg 0#5), (.reg 5#5)) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iE192L2 s).pstate =
    (AddWithCarry64 (s.regs.regs 0#5) (~~~(s.regs.regs 5#5)) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmPlain.E192L2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainF.PCtrW
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The plain kernels' counter registers, in the generated terms' shape

The generated segment terms build counter block `j` as
`(zw h ||| (revW c <<< 32)) ++ (l.zeroExtend 128).truncate 64`, where `h = read64 (iv + 8)`,
`l = read64 iv` and `c` is `revW (h >>> 32)` advanced by `addW · 0x001#12` (`subW` in the tail).
`cnt h j` is that counter word after `j` increments; `blk_ctrW` identifies the block with
`ctrW (h ++ l) j` (`PMath`), and `wb_word` gives the word stored by `str w9, [x16, #12]`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmKdec (bswap32)

theorem addW_one (x : BitVec 64) : addW x 0x001#12 = (x.truncate 32 + 1#32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [addW, zw, Arm64.AddWithCarry32, BitVec.toNat_add]
  omega

theorem revW_eq (x : BitVec 64) : revW x = (bswap32 (x.truncate 32)).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [revW, zw, Arm64.rev32_64, bswap32, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    interval_cases i <;> simp
  · simp only [h32, decide_false, Bool.false_and]
    split_ifs <;>
      (simp only [Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
       first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)))

theorem cnt_succ (h : BitVec 64) (j : Nat) : addW (cnt h j) 0x001#12 = cnt h (j + 1) := by
  rw [addW_one, cnt, cnt]
  congr 1
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem revW_cnt (h : BitVec 64) (j : Nat) :
    revW (cnt h j) = (bswap32 (bswap32 (h.extractLsb' 32 32) + BitVec.ofNat 32 j)).zeroExtend 64 := by
  rw [revW_eq, cnt, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq]

/-- **Counter block `j`** as the generated terms build it from `h = read64 (iv + 8)` and
`l = read64 iv`. -/
theorem blk_ctrW (h l : BitVec 64) (j : Nat) :
    (zw h ||| (revW (cnt h j) <<< 32)) ++ (l.zeroExtend 128).truncate 64 = ctrW (h ++ l) j := by
  have e1 : (h ++ l).extractLsb' 96 32 = h.extractLsb' 32 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬ 96 + i < 64 by omega, show 96 + i - 64 = 32 + i by omega]
  rw [revW_cnt, ctrW, e1]
  generalize bswap32 (bswap32 (h.extractLsb' 32 32) + BitVec.ofNat 32 j) = t
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [zw, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth]
  by_cases h1 : i < 64
  · simp [h1, hi]
  · by_cases h2 : i - 64 < 32
    · simp [h1, h2, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    · simp [h1, h2, show i - 64 < 64 by omega, show i - 64 - 32 = i - 96 by omega, show i - 96 < 64 by omega]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E192.Inv
/-! # Invariants of the enc-128 kernel (`aes_gcm_enc_192_kernel`, text offset 20624)

After the head the general registers are `g.r0` except the scratch registers `scr`; `REnv` says
what `g.r0` holds. `VEnv` is the vector part fixed from the head on: hash-key registers
`v12 … v17` and round keys `0 … 9` in `v18 … v27`.

* `At off k`: at the loop head (`+0x300`, text 21464) or the last batch (`+0x5c0`, text 22232),
  `k ≥ 4` blocks written, the last four (`k-4 … k-1`) in `v4 … v7` and not yet hashed, the
  counter blocks `k, k+1, k+2` in `v0 … v2` and the word of block `k+3` in `x9`/`x12`.
* `TailIn k`: at the tail (`+0x7c0`, text 22808), `k` blocks written and hashed, the AES states
  of the counter blocks `k … k+3` (before the last round key) in `v0 … v3`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-! ## The loop iteration's remaining outputs -/

theorem notin_mid {r : BitVec 5} (h1 : 12 ≤ r.toNat) (h2 : r.toNat < 30) (l : List (BitVec 5))
    (hl : ∀ x ∈ l, x.toNat < 12 ∨ 30 ≤ x.toNat) : r ∉ l :=
  fun hm => (hl r hm).elim (by omega) (by omega)

open E192L1Seg E192L2Seg in
theorem loop_rest_pg_oai (s : State) (pc : BitVec 64) (h l : BitVec 64) (j : Nat)
    (h11 : s.regs.regs 11#5 = zw h) (h10 : s.regs.regs 10#5 = l)
    (h12 : s.regs.regs 12#5 = cnt h (j + 3)) :
    let s' := runI iE192L2 (shlS (runI iE192L1 s) pc)
    s'.vregs.regs 0#5 = ctrW (h ++ l) (j + 4) ∧ s'.vregs.regs 1#5 = ctrW (h ++ l) (j + 5) ∧
    s'.vregs.regs 2#5 = ctrW (h ++ l) (j + 6) ∧
    s'.regs.regs 12#5 = cnt h (j + 7) ∧
    s'.regs.regs 9#5 = zw h ||| (revW (cnt h (j + 7)) <<< 32) ∧
    s'.regs.regs 0#5 = s.regs.regs 0#5 + 64#64 ∧
    s'.regs.regs 2#5 = s.regs.regs 2#5 + 64#64 ∧
    s'.pstate = (AddWithCarry64 (s.regs.regs 0#5 + 64#64) (~~~(s.regs.regs 5#5)) true).2 ∧
    s'.mem = writeBlocks s.mem (s.regs.regs 2#5) (fun i => s'.vregs.regs (BitVec.ofNat 5 (4 + i))) 4 ∧
    s'.sp = s.sp ∧
    (∀ r, r ∉ scr → s'.regs.regs r = s.regs.regs r) ∧
    (∀ r : BitVec 5, 12 ≤ r.toNat → r.toNat < 30 → s'.vregs.regs r = s.vregs.regs r) := by
  intro s'
  have e : ∀ i, ctrW (h ++ l) i = (zw h ||| (revW (cnt h i) <<< 32)) ++ (l.zeroExtend 128).truncate 64 :=
    fun i => (blk_ctrW h l i).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simp only [s', E192L2Seg.out_v0, shlS_regs, E192L1Seg.out_x9, E192L1Seg.out_x10, h11,
      h10, h12, cnt_succ]
  · rw [e]; simp only [s', E192L2Seg.out_v1, shlS_regs, E192L1Seg.out_x11, E192L1Seg.out_x12,
      E192L1Seg.out_x10, h11, h10, h12, cnt_succ]
  · rw [e]; simp only [s', E192L2Seg.out_v2, shlS_regs, E192L1Seg.out_x11, E192L1Seg.out_x12,
      E192L1Seg.out_x10, h11, h10, h12, cnt_succ]
  · simp only [s', E192L2Seg.out_x12, shlS_regs, E192L1Seg.out_x12, h12, cnt_succ]
  · simp only [s', E192L2Seg.out_x9, shlS_regs, E192L1Seg.out_x11, E192L1Seg.out_x12, h11, h12,
      cnt_succ]
  · simp only [s', E192L2Seg.out_x0, shlS_regs, E192L1Seg.out_x0]; rfl
  · simp only [s', E192L2Seg.out_x2, shlS_regs, E192L1Seg.out_x2, BitVec.add_assoc,
      BitVec.reduceAdd]
  · simp only [s', E192L2Seg.out_flags, shlS_regs, E192L1Seg.out_x0, E192L1Seg.out_x5]; rfl
  · simp only [s', E192L2Seg.out_mem, E192L2Seg.out_v4, E192L2Seg.out_v5, E192L2Seg.out_v6,
      E192L2Seg.out_v7, shlS_regs, shlS_mem, E192L1Seg.out_mem, E192L1Seg.out_x2, writeBlocks,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfNat, Nat.reduceMul, Nat.reduceAdd,
      BitVec.add_zero]
  · simp only [s', (E192L2Seg.agree _).sp, shlS_sp, (E192L1Seg.agree _).sp]
  · intro r hr
    have hr' : ∀ x ∈ [0#5, 2#5, 6#5, 7#5, 9#5, 12#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5], r ≠ x :=
      fun x hx e => hr (e ▸ hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
    obtain ⟨a0, a2, a6, a7, a9, a12, a19, a20, a21, a22, a23, a24⟩ := hr'
    simp only [s']
    rw [E192L2Seg.x_keep _ r (by simp [a0, a2, a6, a7, a9, a12, a19, a20, a21, a22, a23, a24]), shlS_regs,
      E192L1Seg.x_keep _ r (by simp [a0, a2, a6, a7, a9, a12, a19, a20, a21, a22, a23, a24])]
  · intro r h1 h2
    have h8 : r ≠ 8#5 := fun e => by subst e; simp at h1
    simp only [s']
    rw [E192L2Seg.v_keep _ r (notin_mid h1 h2 _ (by decide)), shlS_vregs, if_neg h8,
      E192L1Seg.v_keep _ r (notin_mid h1 h2 _ (by decide))]

end AesGcmPlain.E192
end

theorem solution : type_of% @AesGcmPlain.E192.loop_rest_pg_oai := @AesGcmPlain.E192.loop_rest_pg_oai
