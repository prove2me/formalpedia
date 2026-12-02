-- Prove2me | Theorems.hex_22.hex_37.Thm_AesGcmKdw256_Casc5Seg_out_flags_dd
-- name    : AesGcmKdw256.Casc5Seg.out_flags_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:30:35.466147+00:00
-- url     : https://prove2.me/theorems/22375ade-5c07-53e8-8f3e-2fa93a82873b
-- title:
--   AesGcmKdw256.Casc5Seg.out_flags_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256.Casc5Seg`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256`):
--
--   ```lean
--   theorem out_flags_dd (s : State) : (runI iCasc5 s).pstate =
--       (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x020#12).zeroExtend 64)) true).2
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.runI` and `AesGcmKdw256.iCasc5` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw256.casc5_step_dd` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Casc5Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

theorem out_flags_dd (s : State) : (runI iCasc5 s).pstate =
    (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x020#12).zeroExtend 64)) true).2 := by
  sorry

end AesGcmKdw256.Casc5Seg
end
