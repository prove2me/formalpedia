-- Prove2me | solution 1 for Q812AM3.ctxW_mut_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:32.147174+00:00
-- url     : https://prove2.me/submissions/f8e251a0-7929-4159-8486-8fa1a27634c5

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZD
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `mmap` branch, `0x100bc70` to `0x100bdcc`

`mRun`: `mmap(0, 4096 << (shift + 1), PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)` through the
wrapper (`mmapRunI`), the failure check (not taken), `ctx.avail_meta_area_count = (2 << shift) - 1`,
`ctx.meta_alloc_shift = shift + 1`, `ctx.avail_meta_areas = x + 4096`, then `mpTail` (the
`mprotect` of the page `x + 4096`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ctxW_toNat {a : BitVec 64} (h : CtxW a) : 0x1011240 ≤ a.toNat ∧ a.toNat < 0x1011268 := by
  unfold CtxW InRange at h
  have e1 : (mallocCtxAddr + 0x28#64 : BitVec 64).toNat = 0x1011240 := rfl
  have e2 : (mallocCtxAddr + 0x48#64 : BitVec 64).toNat = 0x1011260 := rfl
  rw [e1, e2] at h; omega

/-! ## Memory of the mapping -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZG
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `mmap` branch with `ctx.brk = -1`

`slowM`: from `0x100bc10` (`SlowK`'s state) with `avail_meta_areas = 0` and `ctx.brk = -1`:
`pRun`, `mDirect`, `mRun` (the reservation `[x, x + 4096 * 2^(shift+1))` from `ml2_vaRoomGap`),
then `slowTail` with `mArgs p.st x`, `rs' = rs ++ [(x, 2^(shift+1))]`, `NR = [x, x + 4096 * N)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem ctxW_mut_q837l_oai {a : BitVec 64} (h : CtxW a) : CtxMut a := by
  have := ctxW_toNat h
  left; unfold InRange
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  rw [e]; omega

end Q812AM3
end

theorem solution : type_of% @Q812AM3.ctxW_mut_q837l_oai := @Q812AM3.ctxW_mut_q837l_oai
