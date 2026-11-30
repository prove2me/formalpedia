-- Prove2me | Theorems.hex_1d.hex_11.Thm_AesGcmKenc_one_stp_post
-- name    : AesGcmKenc.one_stp_post
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:30.492918+00:00
-- url     : https://prove2.me/theorems/1d1116a5-d106-5bbf-805a-b9f23ab5fba0
-- title:
--   AesGcmKenc.one_stp_post (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem one_stp_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
--       (hn : n ∈ B) (h31 : n ≠ 31#5) :
--       One B (.stpSimd .Q128 a b (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
--         [⟨some n, d n, 16, true⟩, ⟨some n, d n + 16, 16, true⟩]
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.upd`, `AesGcmKenc.Acc` and `AesGcmKenc.One` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc.chainBodyT` and `AesGcmKenc.front_run` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section

set_option autoImplicit false

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem one_stp_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.stpSimd .Q128 a b (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, true⟩, ⟨some n, d n + 16, 16, true⟩] := by
  sorry

end AesGcmKenc
end
