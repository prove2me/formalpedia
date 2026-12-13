-- Prove2me | solution 1 for Q772.add_add_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:03.370639+00:00
-- url     : https://prove2.me/submissions/3a49630f-5eba-494a-9d6c-168302c4956a

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q772.CopyBase
/-!
# q772: copies between disjoint buffers
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

theorem add_add_q809l_oai (a : BitVec 64) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## Bytes of words -/

/-! ## Stores of loaded source bytes -/

end Q772
end

theorem solution : type_of% @Q772.add_add_q809l_oai := @Q772.add_add_q809l_oai
