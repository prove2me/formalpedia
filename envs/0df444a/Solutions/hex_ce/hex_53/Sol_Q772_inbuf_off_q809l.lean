-- Prove2me | solution 1 for Q772.inbuf_off_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:35.123665+00:00
-- url     : https://prove2.me/submissions/d5ef5b06-8ecf-4192-91c8-c56c3023caeb

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l

section
-- module Solutions.Q809L.Q772.CopyBase
/-!
# q772: copies between disjoint buffers
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

theorem inbuf_off_q809l_oai {d : BitVec 64} {n j : Nat} (h : d.toNat + n ≤ 2 ^ 64) (hj : j < n) :
    InBuf (d, n) (d + BitVec.ofNat 64 j) := by
  show d.toNat ≤ _ ∧ _ < d.toNat + n
  rw [toNat_add_of_q809l _ _ (by omega)]
  omega

/-! ## Bytes of words -/

/-! ## Stores of loaded source bytes -/

end Q772
end

theorem solution : type_of% @Q772.inbuf_off_q809l_oai := @Q772.inbuf_off_q809l_oai
