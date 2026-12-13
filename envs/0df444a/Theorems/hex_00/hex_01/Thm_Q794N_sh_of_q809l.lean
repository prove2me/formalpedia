-- Prove2me | Theorems.hex_00.hex_01.Thm_Q794N_sh_of_q809l
-- name    : Q794N.sh_of_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:38.938673+00:00
-- url     : https://prove2.me/theorems/00015928-ca40-5d61-97b5-ca6d00b53448
-- title:
--   Q794N.sh_of_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q794N`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN`):
--
--   ```lean
--   theorem sh_of_q809l {E : State} {F lo out inp : BitVec 64} {n : Nat} {key nonce P : List (BitVec 8)}
--       {ctr : BitVec 32} {j : Nat} {m : Memory}
--       (w : Wrote (Ar F lo out n) E.mem m) (sv : ∀ q, q < 12 → m.read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav E q)
--       (lt : 64 * j < n) (plen : P.length = n) (nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32)
--       (outm : readBytes m out (64 * j) = (chacha20Encrypt key ctr nonce P).take (64 * j))
--       (inm : readBytes m (inp + BitVec.ofNat 64 (64 * j)) (n - 64 * j) = P.drop (64 * j)) :
--       Sh E F lo out inp n key nonce P ctr j (shv out inp (rv E F) j m)
--   ```
--
--   **Definitions.** The statement is written with `Q772.Wrote`, `Q794N.rv`, `Q794N.shv`, `Q783.ChN.Ar`, `Q783.ChN.Sh` and `Q783.ChN.sav` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `Q794N.exit512_q809l`, `Q794N.path512_q809l` and `Q794N.setup512_q809l` of this split import it.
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

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem sh_of_q809l {E : State} {F lo out inp : BitVec 64} {n : Nat} {key nonce P : List (BitVec 8)}
    {ctr : BitVec 32} {j : Nat} {m : Memory}
    (w : Wrote (Ar F lo out n) E.mem m) (sv : ∀ q, q < 12 → m.read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav E q)
    (lt : 64 * j < n) (plen : P.length = n) (nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32)
    (outm : readBytes m out (64 * j) = (chacha20Encrypt key ctr nonce P).take (64 * j))
    (inm : readBytes m (inp + BitVec.ofNat 64 (64 * j)) (n - 64 * j) = P.drop (64 * j)) :
    Sh E F lo out inp n key nonce P ctr j (shv out inp (rv E F) j m) := by
  sorry

end Q794N
end
