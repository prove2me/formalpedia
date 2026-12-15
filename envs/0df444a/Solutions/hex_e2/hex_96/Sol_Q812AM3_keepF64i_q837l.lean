-- Prove2me | solution 1 for Q812AM3.keepF64i_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:04.434347+00:00
-- url     : https://prove2.me/submissions/c54b5e1e-a906-48a5-95f1-1a08454cd700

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
import Theorems.hex_98.hex_40.Thm_Q812AM3_AC_stk_q837l
import Theorems.hex_f9.hex_26.Thm_Q812AM3_fM_wrote_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l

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

theorem AC.sec (c : AC env p s) (b : Bool) : MSecPre env p (s b) := (c.pre b).2.2.2.1

theorem AC.sp (c : AC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_B
/-!
# q812 `__malloc_alloc_meta` (Brief R): words, slots and rings

Generic word facts (`u64_w64`, `u32_w32`, `bytesAt_wrote`), the geometry of carved `meta` slots
(`SlotOf`: 40-byte slots of distinct addresses are apart, off every `meta_area` header, inside a
`meta_area` page, off groups' mappings, live blocks, `others` and the image), and the free ring with
its head removed (`ringPrev_tail`, `ringNext_tail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag)

/-! ## Words -/

theorem bytesAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (W : Q772.Wrote A m m') (h : ∀ i, i < bs.length → ¬ A (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨W.isRw_q837l (hb i hi).1, by rw [W.rd _ (h i hi)]; exact (hb i hi).2⟩

/-! ## Ranges -/

/-! ## Carved `meta` slots -/

/-! ## The free ring without its head -/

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

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.win (c : AC env p s) (b : Bool) {a : BitVec 64} (h : Win (s false).sp 0x50 a) :
    stackBelow p.stackLo (s b).sp a := by
  have h1 := (c.stk_q837l false).1; unfold allocMetaStack at h1
  unfold Win at h; unfold stackBelow; rw [c.sp b]; omega

theorem AC.winOth (c : AC env p s) (b : Bool) {a : BitVec 64} (h : Win (s false).sp 0x50 a) :
    env.others a := (c.sec b).2.2 a (c.win b h)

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

theorem keepF64 (c : AC env p s) (b : Bool) {x v : BitVec 64}
    (hx : ∀ i, i < 8 → ¬ env.others (x + BitVec.ofNat 64 i)) (h : U64At (s b).mem x v) :
    U64At (fM (s b) (fB (s false).sp)) x v :=
  bytesAt_wrote (fM_wrote_q837l c b)
    (fun i hi hw => hx i (by rw [len_leBytes64_q837l] at hi; exact hi) (c.winOth b hw)) h

theorem keepF64i_q837l_oai (c : AC env p s) (b : Bool) {x v : BitVec 64}
    (hx : ∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) (h : U64At (s b).mem x v) :
    U64At (fM (s b) (fB (s false).sp)) x v :=
  keepF64 c b (fun i hi ho => env.others_offImage _ ho (hx i hi)) h

/-! ## The stop of the pop -/

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.keepF64i_q837l_oai := @Q812AM3.keepF64i_q837l_oai
