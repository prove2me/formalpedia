-- Prove2me | solution 1 for Q772.Poly.mkfc_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:36:00.695795+00:00
-- url     : https://prove2.me/submissions/6a849bd8-3fb8-4aa4-95a4-43568e9b1450

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.PolyFinT
/-!
# q772 Poly1305: executing the final reduction of `finish`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem mkfc_q809l_oai : lo32 0xfc000000fc000000#64 = 0xfc000000#32 := by decide

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.mkfc_q809l_oai := @Q772.Poly.mkfc_q809l_oai
