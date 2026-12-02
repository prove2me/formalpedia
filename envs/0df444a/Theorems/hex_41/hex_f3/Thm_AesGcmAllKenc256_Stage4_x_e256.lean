-- Prove2me | Theorems.hex_41.hex_f3.Thm_AesGcmAllKenc256_Stage4_x_e256
-- name    : AesGcmAllKenc256.Stage4_x_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:51:36.945152+00:00
-- url     : https://prove2.me/theorems/41f39d9a-3f01-5e8c-a2f4-0c8bf6555ecb
-- title:
--   AesGcmAllKenc256.Stage4_x_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 AesGcmAllFw`):
--
--   ```lean
--   theorem Stage4_x_e256 (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
--       (runI iStage4 s).regs.regs r = s.regs.regs r
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.runI` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.iStage4` (definitions bundle `Kd256B001` of this split).
--
--   **Used by.** The proofs of `AesGcmAllKenc256.from_cc3_e256` and `AesGcmAllKenc256.run_s3_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_06.hex_8b.Def_Kd256B000
import Definitions.hex_9d.hex_45.Def_Kd256B001

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256
open Arm64 AesGcmAllFw

theorem Stage4_x_e256 (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iStage4 s).regs.regs r = s.regs.regs r := by
  sorry

end AesGcmAllKenc256
end
