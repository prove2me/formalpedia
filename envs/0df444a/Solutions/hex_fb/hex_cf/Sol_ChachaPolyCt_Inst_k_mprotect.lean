-- Prove2me | solution 1 for ChachaPolyCt.Inst.k_mprotect
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:49.379482+00:00
-- url     : https://prove2.me/submissions/62e4e08f-9a8a-4e8e-b09b-62cd50a8ab0e

import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

section
section
/-!
# Instance layer, part K: system calls under a deterministic kernel

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `svc #0`: its effects,
the kernel's result under `KernelOk` for `brk`, `munmap`, `mprotect`, `mmap`, `mremap`, normal
returns, the cross-run agreement of the non-placing calls, and one `svc #0` in lockstep. Lifted
from q812 (Svc, L2Kern).
-/

open Arm64 Arm64Ct

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## The `svc` instruction and its effects -/

/-! ## The kernel's result at each call -/

theorem k_mprotect_dev {k : State → State} (hk : Arm64Ct.KernelOk k) (s : State)
    (h8 : s.regs.read 8 = 226#64) : k s = execMprotect s := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 226#64 from h8, show Syscall.standardTable.find? (·.1 == 226#64) =
    some (226#64, SvcRel.ofFn execMprotect) from rfl] at hs
  exact hs

/-! ## Normal returns -/

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {k : State → State} (hk : Arm64Ct.KernelOk k) (s : State)
    (h8 : s.regs.read 8 = 226#64) : k s = execMprotect s := by
  apply ChachaPolyCt.Inst.k_mprotect_dev <;> assumption

end
