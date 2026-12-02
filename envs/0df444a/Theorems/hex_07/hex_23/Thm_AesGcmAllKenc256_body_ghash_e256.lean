-- Prove2me | Theorems.hex_07.hex_23.Thm_AesGcmAllKenc256_body_ghash_e256
-- name    : AesGcmAllKenc256.body_ghash_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:05.485544+00:00
-- url     : https://prove2.me/theorems/072353ad-b6c9-5a88-8a80-70891699da12
-- title:
--   AesGcmAllKenc256.body_ghash_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 AesGcmAllFw`, `open BodySeg in`):
--
--   ```lean
--   theorem body_ghash_e256 (s : State) :
--       (runI iBody s).vregs.regs 19#5 =
--         red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.accH`, `AesGcmAllKenc256.accL`, `AesGcmAllKenc256.accM`, `AesGcmAllKenc256.iBody` and `AesGcmAllKenc256.runI` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.mids`, `AesGcmAllKenc256.pows`, `AesGcmAllKenc256.red8` and `AesGcmAllKenc256.redc` (definitions bundle `Kd256B002` of this split).
--
--   **Used by.** The proofs of `AesGcmAllKenc256.loop_run_e256` and `AesGcmAllKenc256.tail_ghash_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open BodySeg in
theorem body_ghash_e256 (s : State) :
    (runI iBody s).vregs.regs 19#5 =
      red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) := by
  sorry

end AesGcmAllKenc256
end
