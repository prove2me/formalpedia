-- Prove2me | Theorems.hex_2a.hex_29.Thm_Q783_ChN_Cx_frw_q809l
-- name    : Q783.ChN.Cx.frw_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:30.538011+00:00
-- url     : https://prove2.me/theorems/2a29a6e4-a9a8-5dec-bd54-0571244ef679
-- title:
--   Q783.ChN.Cx.frw_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q783.ChN`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly`):
--
--   ```lean
--   theorem Cx.frw_q809l (X : Cx E F lo out inp n) {b : Bool} {m : Memory}
--       (w : Wrote (Ar F lo out n) (E b).mem m) (c len : Nat) (h : c + len ≤ 160) :
--       RwN m (F + BitVec.ofNat 64 c) len
--   ```
--
--   **Definitions.** The statement is written with `Q772.RwN`, `Q772.Wrote`, `Q783.ChN.Ar` and `Q783.ChN.Cx` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.chachaOk`, `Q783.ChN.loop_q809l`, `Q783.ChN.tail_q809l`, `Q794N.epi5_q809l`, `Q794N.exit512_q809l`, `Q794N.loop256_q809l` and `Q794N.setup512_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.frw_q809l (X : Cx E F lo out inp n) {b : Bool} {m : Memory}
    (w : Wrote (Ar F lo out n) (E b).mem m) (c len : Nat) (h : c + len ≤ 160) :
    RwN m (F + BitVec.ofNat 64 c) len := by
  sorry

end

end Q783.ChN
end
