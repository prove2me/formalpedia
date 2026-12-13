-- Prove2me | solution 1 for Q783.ras_out_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:47.191961+00:00
-- url     : https://prove2.me/submissions/6d982dd0-63a4-49a9-b746-263f4ab6158a

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q783.ChWrapExit
/-!
# q783: the epilogue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem ras_all : (returnSites chacha20Addr).all
    (fun x => decide (x.toNat < 0x1004c0c ∨ 0x1004d34 ≤ x.toNat)) = true := by
  decide +kernel

theorem ras_out_q809l_oai : ∀ x ∈ returnSites chacha20Addr, x.toNat < 0x1004c0c ∨ 0x1004d34 ≤ x.toNat :=
  fun x hx => of_decide_eq_true (List.all_eq_true.mp ras_all x hx)

end Q783
end

theorem solution : type_of% @Q783.ras_out_q809l_oai := @Q783.ras_out_q809l_oai
