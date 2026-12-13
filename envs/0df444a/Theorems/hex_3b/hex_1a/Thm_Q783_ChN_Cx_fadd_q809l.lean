-- Prove2me | Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l
-- name    : Q783.ChN.Cx.fadd_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:18.257611+00:00
-- url     : https://prove2.me/theorems/3b1ac4a8-9ef7-5e7e-88fb-013253d32e29
-- title:
--   Q783.ChN.Cx.fadd_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q783.ChN`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl`):
--
--   ```lean
--   theorem Cx.fadd_q809l (c d : Nat) (F : BitVec 64) :
--       F + BitVec.ofNat 64 c + BitVec.ofNat 64 d = F + BitVec.ofNat 64 (c + d)
--   ```
--
--   **Used by.** The proofs of `ChachaPolyCt.chachaOk`, `Q783.ChN.loop_q809l`, `Q783.ChN.tail_q809l`, `Q794N.epi5_q809l`, `Q794N.exit512_q809l`, `Q794N.gadd_q809l`, `Q794N.gw128_q809l`, `Q794N.inp_ns_q809l`, `Q794N.lb_rd64_q809l`, `Q794N.loop256_q809l`, `Q794N.mid512_q809l`, `Q794N.path512_q809l`, `Q794N.rd_d8_q809l` and `Q794N.setup512_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.fadd_q809l (c d : Nat) (F : BitVec 64) :
    F + BitVec.ofNat 64 c + BitVec.ofNat 64 d = F + BitVec.ofNat 64 (c + d) := by
  sorry

end

end Q783.ChN
end
