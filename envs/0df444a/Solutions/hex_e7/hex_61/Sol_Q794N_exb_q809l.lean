-- Prove2me | solution 1 for Q794N.exb_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:50.247937+00:00
-- url     : https://prove2.me/submissions/4d3e51a1-f268-45c5-b47c-5d7441e9dec6

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q794N.Tail256
/-!
# q794n: the tail of the 256-byte path (`0x10098c8 ..`)

Fewer than 256 bytes left: the scalar block, up to two NEON blocks, then either the epilogue or
the keystream of the next block on the stack and the byte loop.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem exb_q809l_oai (E : State) (V : Vw) (pc off : BitVec 64) :
    execInstPure (.b off) (mk E V pc) = mk E V (pc + off) := rfl

end Q794N
end

theorem solution : type_of% @Q794N.exb_q809l_oai := @Q794N.exb_q809l_oai
