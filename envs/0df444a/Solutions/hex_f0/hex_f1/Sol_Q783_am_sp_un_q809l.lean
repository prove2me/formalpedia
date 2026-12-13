-- Prove2me | solution 1 for Q783.am_sp_un_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:41.419115+00:00
-- url     : https://prove2.me/submissions/dfa7ee92-5f18-41e8-a1ce-4027f1319926

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q783.ChWrapPro
/-!
# q783: the prologue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

section
variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}

theorem am_sp_un_q809l_oai (off : BitVec 64) :
    evalAddrMode (st e R V M pc ps) (.UnscaledOffset .sp off) = (e.sp + off, none) := rfl

end

end Q783
end

theorem solution : type_of% @Q783.am_sp_un_q809l_oai := @Q783.am_sp_un_q809l_oai
