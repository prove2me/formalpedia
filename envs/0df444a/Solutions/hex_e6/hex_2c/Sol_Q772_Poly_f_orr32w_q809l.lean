-- Prove2me | solution 1 for Q772.Poly.f_orr32w_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:51.427839+00:00
-- url     : https://prove2.me/submissions/93a38076-a595-4420-bcdc-fc5fac3a3586

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l

section
-- module Solutions.Q809L.Q772.PolyStep
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register instructions

Each is stated as a new value of one register. -/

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

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMul
/-!
# q772 Poly1305: the multiply-and-reduce segment `0x1006410 … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register values -/

theorem sem_of {i : Instr} {V W : Vw} {pc : BitVec 64}
    (h : execInstPure i (mk default V 0#64) = mk default W pc) : sem i V = W := by
  unfold sem
  rw [h]
  rfl

/-! ## Loads -/

/-! ## The segment -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyFinS
/-!
# q772 Poly1305: `sem` lemmas for the instructions of the final reduction
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

theorem f_log (op : LogicalOp) (V : Vw) (d n m : BitVec 5) (a : Nat) (ha : a < 32)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (x : BitVec 32) (h : (op = .AND ∧ x = lo32 (V.r n) &&& lo32 (V.r m) <<< a) ∨
      (op = .ORR ∧ x = lo32 (V.r n) ||| lo32 (V.r m) <<< a)) :
    sem (.logicalShift .W32 op (.gpr d) (.gpr n) (.gpr m) .LSL a) V = setR V d (zx x) := by
  refine sem_of (pc := 4#64) ?_
  have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL a = zx (lo32 (V.r m) <<< a) := by
    show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL a) = _
    rw [lo32_zx_q809l]
    show zx (lo32 (V.r m) <<< (a % 32)) = _
    rw [Nat.mod_eq_of_lt ha]
  have key : ∀ y : BitVec 64, y.truncate 32 = x → ((mk default V 0#64).writeReg .W32 (.gpr d)
      (y.truncate 32 |>.zeroExtend 64)).advancePC = mk default (setR V d (zx x)) 4#64 := by
    intro y hy
    rw [hy, w32 default V 0#64 4#64 d _ hd rfl]
    exact congrArg (fun z => mk default (setR V d (zx z)) 4#64) (lo32_zx_q809l x)
  have e : ∀ u v : BitVec 32, (zx u &&& zx v).truncate 32 = u &&& v ∧
      (zx u ||| zx v).truncate 32 = u ||| v := by
    intro u v
    constructor <;>
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [zx, hi, BitVec.getLsbD_setWidth]
  simp only [execInstPure, execLogicalShift, r32 default V 0#64 n hn, r32 default V 0#64 m hm, s]
  rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · simp only [evalLogical, Bool.false_eq_true, if_false]
    exact key _ ((e _ _).1.trans hx.symm)
  · simp only [evalLogical, Bool.false_eq_true, if_false]
    exact key _ ((e _ _).2.trans hx.symm)

theorem f_orr32w_q809l_oai (V : Vw) (d n m : BitVec 5) (a : Nat) (ha : a < 32) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    sem (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr m) .LSL a) V
      = setR V d (zx (lo32 (V.r n) ||| lo32 (V.r m) <<< a)) :=
  f_log .ORR V d n m a ha hd hn hm _ (.inr ⟨rfl, rfl⟩)

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.f_orr32w_q809l_oai := @Q772.Poly.f_orr32w_q809l_oai
