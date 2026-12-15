-- Prove2me | solution 1 for Q812AM3.mz_cells_in_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:57.100799+00:00
-- url     : https://prove2.me/submissions/a7ffd7cd-2b1b-47cf-9691-5b7be04385ec

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZC
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch

`nimg_page`: a page-aligned unmapped range misses the image (every image page has a mapped byte).
`mz_*`: the memory of a `PROT_NONE` anonymous mapping over unmapped bytes. `wrap_eq`: the wrapped
`svc` memory when frozen cells are kept. `mpTail`: `0x100bdc8` (`cbnz w0`) through
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` to `0x100bdcc`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds Mem.readSized

theorem mz_cells_in_q837l_oai {m : Memory} {x a : BitVec 64} {n : Nat} (hu : m.perm a = none)
    (h : (a - x).toNat < n) :
    (m.mapZero x n).cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
  unfold Mem.mapZero; dsimp only
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, hu]; exact ⟨h, rfl⟩)]

end Q812AM3
end

theorem solution : type_of% @Q812AM3.mz_cells_in_q837l_oai := @Q812AM3.mz_cells_in_q837l_oai
