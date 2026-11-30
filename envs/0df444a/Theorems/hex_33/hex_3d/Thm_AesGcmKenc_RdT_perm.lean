-- Prove2me | Theorems.hex_33.hex_3d.Thm_AesGcmKenc_RdT_perm
-- name    : AesGcmKenc.RdT.perm
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:31.805635+00:00
-- url     : https://prove2.me/theorems/333d534e-ea25-519f-828c-a193dc82ec90
-- title:
--   AesGcmKenc.RdT.perm (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem RdT.perm {s : State} {b : Option (BitVec 5)} {o len : Nat} (h : RdT s.mem (baseVal s b))
--       (h1 : 32 ≤ o) (h2 : o + len ≤ 224) : Perm0 s ⟨b, o, len, false⟩
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc.Perm0`, `AesGcmKenc.RdT`, `AesGcmKenc.baseVal` and `AesGcmKenc.Acc` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc.chainBodyT`, `AesGcmKenc.chainTailT`, `AesGcmKenc.from_cc3`, `AesGcmKenc.from_cc6`, `AesGcmKenc.from_cc7`, `AesGcmKenc.run_s6` and `AesGcmKenc.tail_run_fix` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem RdT.perm {s : State} {b : Option (BitVec 5)} {o len : Nat} (h : RdT s.mem (baseVal s b))
    (h1 : 32 ≤ o) (h2 : o + len ≤ 224) : Perm0 s ⟨b, o, len, false⟩ := by
  sorry

end AesGcmKenc
end
