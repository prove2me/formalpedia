-- Prove2me | Theorems.hex_19.hex_4a.Thm_AesGcmAllFw_canRead_slice_dd
-- name    : AesGcmAllFw.canRead_slice_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:04:05.804798+00:00
-- url     : https://prove2.me/theorems/194ab757-25ad-5f67-a6db-a7a89b142be6
-- title:
--   AesGcmAllFw.canRead_slice_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllFw`, with `open Arm64 Arm64.Obj`, `open AesGcmDebian (leBytes)`):
--
--   ```lean
--   theorem canRead_slice_dd {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
--       (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.Readable` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proofs of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel`, `AesGcmKdw192.front_run_dd`, `AesGcmKdw192.loop_to_tail_dd`, `AesGcmKdw192.stage1_step_dd`, `AesGcmKdw192.stage2_step_dd`, `AesGcmKdw192.stage3_step_dd`, `AesGcmKdw192.stage4_step_dd`, `AesGcmKdw192.stage5_step_dd`, `AesGcmKdw192.stage6_step_dd`, `AesGcmKdw192.stage7_step_dd`, `AesGcmKdw192.tstart_step_dd`, `AesGcmKdw256.front_run_dd`, `AesGcmKdw256.main_nonempty_dd`, `AesGcmKdw256.run_mid_dd`, `AesGcmKdw256.tail_run_nl_dd`, `AesGcmKdw256.tstart_step_dd`, `AesGcmKdw.front_run_dd`, `AesGcmKdw.loop_to_tail_dd`, `AesGcmKdw.stage1_step_dd`, `AesGcmKdw.stage2_step_dd`, `AesGcmKdw.stage3_step_dd`, `AesGcmKdw.stage4_step_dd`, `AesGcmKdw.stage5_step_dd`, `AesGcmKdw.stage6_step_dd`, `AesGcmKdw.stage7_step_dd` and `AesGcmKdw.tstart_step_dd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem canRead_slice_dd {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  sorry

end AesGcmAllFw
end
