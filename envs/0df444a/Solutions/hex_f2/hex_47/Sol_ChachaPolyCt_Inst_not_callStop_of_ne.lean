-- Prove2me | solution 1 for ChachaPolyCt.Inst.not_callStop_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:11.063479+00:00
-- url     : https://prove2.me/submissions/81e8d26e-5f47-42e1-a03a-f16fd787f94d

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

section
section
/-!
# Instance layer, part B: stops, steps and calls of the two runs; low equivalence

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about the nested stop
`NStop`, one lockstep step of the executable's code, tail calls, monotonicity of `CtCall`, leaf
contracts from lockstep runs, and low equivalence after register and memory updates. Lifted from
q812 (Wrap, Calloc1, Realloc3S, ReallocG, AllocMetaV3_ZZG, Weak, ImplW, ReallocF, ReallocN) and
q794 (Bridge).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Not a stop -/

theorem not_callStop_of_ne_dev {u : State} (hrun : u.status = .Running)
    (hne : u.pc ≠ u.regs.read 30) : ¬ Arm64Ct.CallStop u u := by
  rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
  · exact hne h1
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1

/-! ## One lockstep step of the executable's code -/

/-! ## Calls -/

/-! ## Low equivalence -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {u : State} (hrun : u.status = .Running)
    (hne : u.pc ≠ u.regs.read 30) : ¬ Arm64Ct.CallStop u u := by
  apply ChachaPolyCt.Inst.not_callStop_of_ne_dev <;> assumption

end
