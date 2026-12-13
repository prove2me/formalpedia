-- Prove2me | solution 1 for Q789.SealErr.exec_movz32_q806x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:34:51.102023+00:00
-- url     : https://prove2.me/submissions/f2c82fcc-818d-4aef-9877-ff051e9bea1d

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q806X.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

/-! ## Readable loads -/

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

theorem exec_movz32_q806x_oai (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

/-! ## Frame slots -/

end Q789.SealErr
end

theorem solution : type_of% @Q789.SealErr.exec_movz32_q806x_oai := @Q789.SealErr.exec_movz32_q806x_oai
