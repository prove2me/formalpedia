-- Prove2me | solution 1 for Q794N.inp_ns_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:22.045703+00:00
-- url     : https://prove2.me/submissions/d163316d-b546-4fe1-bd74-b6edb1d77e3a

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l

section
-- module Solutions.Q809L.Q794N.Inv512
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

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem inb' (a : BitVec 64) (len j : Nat) (h : a.toNat + len ≤ 2 ^ 64) (hj : j < len) :
    InBuf (a, len) (a + BitVec.ofNat 64 j) := by
  show a.toNat ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < a.toNat + len
  have := a.isLt
  rw [toNat_add_of_q809l a j (by omega)]
  omega

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Exit512
/-!
# q794n: leaving the 512-byte loop (`0x100aadc ..`)

`adds x2, #0x200`; `d8..d15` reloaded (zero-extended); the stack rows wiped; then the epilogue
(no bytes left), the 256-byte loop (at least 192 left) or the scalar block loop. The runs after the
`ldp d` are taken from `zx8 E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem inp_ns_q809l_oai (X : Cx E F lo out inp n) {a len : Nat} (hl : a + len ≤ n) :
    ∀ j, j < len → ¬ stackBelow lo (F + 160#64) (inp + BitVec.ofNat 64 a + BitVec.ofNat 64 j) :=
  fun j hj => by rw [Cx.fadd_q809l]; exact X.nsi _ (inb' inp n _ X.inn (by omega))

end

end Q794N
end

theorem solution : type_of% @Q794N.inp_ns_q809l_oai := @Q794N.inp_ns_q809l_oai
