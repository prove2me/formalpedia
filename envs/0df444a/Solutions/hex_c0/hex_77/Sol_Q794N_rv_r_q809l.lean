-- Prove2me | solution 1 for Q794N.rv_r_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:00.624067+00:00
-- url     : https://prove2.me/submissions/6d32bf78-f245-403e-b80c-080116cdc0bc

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q794N.Inv512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: invariants of the 512-byte loop

The loop keeps `sp = F - 128`: `G = F - 128` holds the rows `A, B, C` (and, during a pass, the
counter rows `D` of the first three NEON blocks); `F .. F + 64` the saved `d8 .. d15`.

The shared shape `Sh` is kept at a virtual view `shv out inp (rv E F) j m` (the frame as the
256-byte path keeps it) with only the memory real.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem rv_r_q809l_oai (E : State) (F : BitVec 64) : (rv E F).r 29#5 = F + 64#64 ∧ (rv E F).r 31#5 = E.regs.read 31#5 ∧
    (rv E F).sp = F ∧ ∀ j, (rv E F).v j = E.vregs.read j := by
  refine ⟨?_, ?_, rfl, fun _ => rfl⟩
  · show Poly.set E.regs.regs 29#5 (F + 64#64) 29#5 = _
    simp [Poly.set]
  · show Poly.set E.regs.regs 29#5 (F + 64#64) 31#5 = E.regs.regs 31#5
    simp (config := { decide := true }) [Poly.set]

end Q794N
end

theorem solution : type_of% @Q794N.rv_r_q809l_oai := @Q794N.rv_r_q809l_oai
