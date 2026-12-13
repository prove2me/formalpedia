-- Prove2me | solution 1 for Q794N.Cx.zx8_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:44.337199+00:00
-- url     : https://prove2.me/submissions/8d8864a2-964c-4b18-aee2-b779b810d991

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q794N.Epi5
/-!
# q794n: the 512-byte path's epilogue (`0x100ab38`) and the zero-extended `d8..d15` view

After `ldp d8..d15` the high halves of `v8..v15` are zero. `zx8 E` is `E` with those halves zeroed;
runs from `zx8 E` are runs from `E` (`reach_congr`), and its `Fin` gives `Fin'` for `E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.zx8_q809l_oai (X : Cx E F lo out inp n) : Cx (fun b => zx8 (E b)) F lo out inp n :=
  ⟨⟨X.hR.status, X.hR.dit⟩, X.ra, X.r30, X.sp, X.fal, X.fsz, X.stk, X.srw, X.code, X.on, X.inn, X.hn, X.rwo,
    X.rdi, X.nso, X.nsi, X.sod⟩

end

/-! ## The epilogue -/

/-! ## Flags and lanes -/

end Q794N
end

theorem solution : type_of% @Q794N.Cx.zx8_q809l_oai := @Q794N.Cx.zx8_q809l_oai
