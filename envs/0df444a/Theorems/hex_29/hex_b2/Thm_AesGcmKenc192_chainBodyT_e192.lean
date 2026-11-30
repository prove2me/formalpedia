-- Prove2me | Theorems.hex_29.hex_b2.Thm_AesGcmKenc192_chainBodyT_e192
-- name    : AesGcmKenc192.chainBodyT_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:38:05.907746+00:00
-- url     : https://prove2.me/theorems/29b2a3a5-2c01-50d9-a134-d6e987c0b682
-- title:
--   AesGcmKenc192.chainBodyT_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem chainBodyT_e192 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
--       (hI : Rd s.mem (baseVal s (some 0#5)) 128)
--       (hO : Wr s.mem (baseVal s (some 2#5)) 128)
--       (hH : RdT s.mem (baseVal s (some 3#5)))
--       (hK : Rd s.mem (baseVal s (some 8#5)) 208)
--       (hM : Rd s.mem (baseVal s (some 10#5)) 8)
--       (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5, 8#5, 10#5] s d (runI iBody s) → d 0#5 = 128 → d 2#5 = 128 → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iBody s)) :
--       chain Q iBody s
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc192.Rd`, `AesGcmKenc192.RdT`, `AesGcmKenc192.Rel`, `AesGcmKenc192.Wr`, `AesGcmKenc192.baseVal`, `AesGcmKenc192.iBody` and `AesGcmKenc192.runI` (definitions bundle `Ke192B000` of this split); `AesGcmKenc192.chain` (definitions bundle `Ke192B002` of this split).
--
--   **Used by.** The proof of `AesGcmKenc192.loop_run_e192` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ef.hex_ff.Def_Ke192B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem chainBodyT_e192 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 128)
    (hO : Wr s.mem (baseVal s (some 2#5)) 128)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hK : Rd s.mem (baseVal s (some 8#5)) 208)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5, 8#5, 10#5] s d (runI iBody s) → d 0#5 = 128 → d 2#5 = 128 → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iBody s)) :
    chain Q iBody s := by
  sorry

end AesGcmKenc192
end
