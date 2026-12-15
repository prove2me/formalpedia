-- Prove2me | solution 1 for Q812AM3.mz_vm_in_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:10.199519+00:00
-- url     : https://prove2.me/submissions/764db965-0bb7-4098-bf59-7c01626f4466

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_c9.hex_bb.Thm_Q812AM3_mz_cells_in_q837l
import Theorems.hex_7b.hex_fb.Thm_Q812AM3_spnf_vm_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZC
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch

`nimg_page`: a page-aligned unmapped range misses the image (every image page has a mapped byte).
`mz_*`: the memory of a `PROT_NONE` anonymous mapping over unmapped bytes. `wrap_eq`: the wrapped
`svc` memory when frozen cells are kept. `mpTail`: `0x100bdc8` (`cbnz w0`) through
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` to `0x100bdcc`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem mz_vm_in_q837l_oai {m : Memory} {x a : BitVec 64} {n : Nat} (hu : m.perm a = none)
    (h : (a - x).toNat < n) : (mzM m x n).vmMeta a = some VmMeta.defaultMeta := by
  unfold mzM
  rw [spnf_vm_q837l]; unfold Mem.vmMeta; rw [mz_cells_in_q837l hu h]

end Q812AM3
end

theorem solution : type_of% @Q812AM3.mz_vm_in_q837l_oai := @Q812AM3.mz_vm_in_q837l_oai
