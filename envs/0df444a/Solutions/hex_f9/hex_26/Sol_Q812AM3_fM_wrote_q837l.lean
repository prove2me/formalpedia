-- Prove2me | solution 1 for Q812AM3.fM_wrote_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:34:11.413812+00:00
-- url     : https://prove2.me/submissions/51c218e3-8aa7-43af-b571-7d3b666624c9

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
import Theorems.hex_27.hex_4b.Thm_Q772_Wrote_trans_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_02.hex_02.Thm_Q812AM3_AC_sp80_q837l
import Theorems.hex_98.hex_40.Thm_Q812AM3_AC_stk_q837l
import Theorems.hex_63.hex_1a.Thm_Q812AM3_fB_nat_q837l
import Theorems.hex_9c.hex_8e.Thm_Q812AM3_win50_set_q837l

section
-- module Solutions.Q837L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw_q837l (hx i hi)


end Q772
end

section
-- module Solutions.Q837L.Q812.L2Step
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

/-! ## The generic step -/

/-! ## Step shapes -/

/-! ## Instruction semantics -/

/-! ## Stores and loads at the stack pointer -/

/-! ## Casting a view -/

/-! ## Stack windows -/

theorem win_set {B x : BitVec 64} {n o : Nat} (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n)
    (hn : n ≤ B.toNat) : Q772.InSet (Win B n) x 8 := by
  intro i hi
  unfold Win
  have : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := B.isLt
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega
  omega

theorem win_rw {B x : BitVec 64} {n o : Nat} {m : Memory} (hW : ∀ a, Win B n a → IsRw m a)
    (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n) (hn : n ≤ B.toNat) : Q772.RwN m x 8 :=
  fun i hi => hW _ (win_set hx ho hn i hi)

theorem toNat_addc (x : BitVec 64) (o : Nat) (h : x.toNat + o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat = x.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]; exact Nat.mod_eq_of_lt h

end Q812L2
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_A
/-!
# q812 `__malloc_alloc_meta` (Brief R): the call's context and its stop

* `APre`, `APost`: the contract's pre- and postcondition (`ml2_allocMetaOk_v3`);
* `AC`: what both runs have at the entry;
* `QA`: the stop condition `ctCallOut_of_treach` asks;
* `finalA`: `QA` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.sp (c : AC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_G
/-!
# q812 `__malloc_alloc_meta` (Brief R): the prologue, `0x100bb2c`–`0x100bb44`

`stp x29, x30, [sp, #-0x50]!; mov x29, sp; stp x19, x20, [sp, #0x10]; adrp x20, ctx; add x0,
x20, #0x218; ldr w0, [x0, #8]; cbz w0` — the frame, then `init_done` read: on to `0x100bb48`
(initialized) or `0x100bb88` (the first call's initialization). Also a pair store through a
general register (`sStpG`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## A pair store through a register -/

/-! ## The frame -/

theorem win50 {SP : BitVec 64} {m : Memory} (hB : 0x50 ≤ SP.toNat)
    (hW : ∀ a, Win SP 0x50 a → IsRw m a) (o : Nat) (ho : o + 8 ≤ 0x50) :
    Q772.RwN m (fB SP + BitVec.ofNat 64 o) 8 :=
  win_rw hW (o := o) (by rw [toNat_addc _ o (by rw [fB_nat_q837l hB]; have := SP.isLt; omega), fB_nat_q837l hB])
    ho hB

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.win (c : AC env p s) (b : Bool) {a : BitVec 64} (h : Win (s false).sp 0x50 a) :
    stackBelow p.stackLo (s b).sp a := by
  have h1 := (c.stk_q837l false).1; unfold allocMetaStack at h1
  unfold Win at h; unfold stackBelow; rw [c.sp b]; omega

theorem AC.winRw (c : AC env p s) (b : Bool) {a : BitVec 64} (h : Win (s false).sp 0x50 a) :
    IsRw (s b).mem a := ((c.stk_q837l b).2.2 a (c.win b h)).1

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_I
/-!
# q812 `__malloc_alloc_meta` (Brief R): the frame's memory, the slots' bytes, and the stop of the
free-ring pop

* `fM_wrote`, `keepF64`: the prologue's frame only writes the 80 bytes below `sp`;
* `slotByte`: the bytes of a carved or ready `meta` slot that is not in flight are read-write,
  off the image and `others`, and in the call's footprint;
* `popFin`: `QA` at the return of the pop, from the final memory's words.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem fM_wrote_q837l_oai (c : AC env p s) (b : Bool) :
    Q772.Wrote (Win (s false).sp 0x50) (s b).mem (fM (s b) (fB (s false).sp)) := by
  have h80 := c.sp80_q837l
  have st := fun o ho => win50_set_q837l (SP := (s false).sp) h80 o ho
  have r := fun o ho => win50 (SP := (s false).sp) h80 (fun a h => c.winRw b h) o ho
  have e18 : fB (s false).sp + 0x10#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x18 := by
    bv_omega
  have w1 := Q772.Wrote.w64_q837l ((s b).regs.read 29) (by simpa using st 0 (by omega))
    (by simpa using r 0 (by omega))
  have w2 := w1.trans_q837l (Q772.Wrote.w64_q837l ((s b).regs.read 30) (st 8 (by omega))
    (w1.rwN (r 8 (by omega))))
  have w3 := w2.trans_q837l (Q772.Wrote.w64_q837l ((s b).regs.read 19) (st 0x10 (by omega))
    (w2.rwN (r 0x10 (by omega))))
  have w4 := w3.trans_q837l (Q772.Wrote.w64_q837l (a := fB (s false).sp + 0x10#64 + 8#64) ((s b).regs.read 20)
    (by rw [e18]; exact st 0x18 (by omega)) (by rw [e18]; exact w3.rwN (r 0x18 (by omega))))
  exact w4

/-! ## The stop of the pop -/

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.fM_wrote_q837l_oai := @Q812AM3.fM_wrote_q837l_oai
