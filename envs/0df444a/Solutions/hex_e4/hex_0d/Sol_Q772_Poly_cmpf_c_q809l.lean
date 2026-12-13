-- Prove2me | solution 1 for Q772.Poly.cmpf_c_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:22.354826+00:00
-- url     : https://prove2.me/submissions/30a6a507-e001-4ebe-8f94-ff36b026a933

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.PolyCopy
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem cmpf_c_q809l_oai (a b : BitVec 64) : (cmpf a b).c = decide (b.toNat ≤ a.toNat) := by
  have e : ((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).zeroExtend 65 + a.zeroExtend 65)).toNat = a.toNat + (2 ^ 64 - b.toNat) := by
    simp only [if_true, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_ofNat]
    have := a.isLt
    have := b.isLt
    omega
  show (((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).zeroExtend 65 + a.zeroExtend 65))).msb = _
  rw [BitVec.msb_eq_decide, e]
  have := a.isLt
  have := b.isLt
  rw [decide_eq_decide]
  omega

/-! ## Copies into the buffer -/

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.cmpf_c_q809l_oai := @Q772.Poly.cmpf_c_q809l_oai
