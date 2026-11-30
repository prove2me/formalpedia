-- Prove2me | Theorems.hex_48.hex_be.Thm_AesGcmKenc256_one_ldr_off_e256
-- name    : AesGcmKenc256.one_ldr_off_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:02.255056+00:00
-- url     : https://prove2.me/theorems/48bee423-64c1-527e-a6b8-52f5655b2496
-- title:
--   AesGcmKenc256.one_ldr_off_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem one_ldr_off_e256 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
--       (hn : n ∈ B) (h31 : n ≠ 31#5) :
--       One B (.ldrSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, false⟩]
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc256.Acc` and `AesGcmKenc256.One` (definitions bundle `Ke256B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc256.chainBodyT_e256`, `AesGcmKenc256.chainHead_e256`, `AesGcmKenc256.chainTailT_e256`, `AesGcmKenc256.from_cc1_e256`, `AesGcmKenc256.from_cc3_e256`, `AesGcmKenc256.from_cc5_e256`, `AesGcmKenc256.from_cc7_e256`, `AesGcmKenc256.run_s7_e256` and `AesGcmKenc256.tail_run_fix_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000

section

set_option autoImplicit false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem one_ldr_off_e256 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, false⟩] := by
  sorry

end AesGcmKenc256
end
