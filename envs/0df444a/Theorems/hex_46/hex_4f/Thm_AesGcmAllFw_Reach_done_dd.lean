-- Prove2me | Theorems.hex_46.hex_4f.Thm_AesGcmAllFw_Reach_done_dd
-- name    : AesGcmAllFw.Reach.done_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:04:04.034935+00:00
-- url     : https://prove2.me/theorems/464f9917-a6ee-5c06-ab95-cd1a28905fd8
-- title:
--   AesGcmAllFw.Reach.done_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllFw`, with `open Arm64 Arm64.Obj`):
--
--   ```lean
--   theorem Reach.done_dd {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
--       Reach cpu p s Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.Reach` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proofs of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, `AesGcmKdw192.after_loop_dd`, `AesGcmKdw192.casc1_step_dd`, `AesGcmKdw192.casc2_step_dd`, `AesGcmKdw192.casc3_step_dd`, `AesGcmKdw192.casc4_step_dd`, `AesGcmKdw192.casc5_step_dd`, `AesGcmKdw192.casc6_step_dd`, `AesGcmKdw192.fin_step_dd`, `AesGcmKdw192.front_run_dd`, `AesGcmKdw192.loop_to_tail_dd`, `AesGcmKdw192.run_mid_dd`, `AesGcmKdw192.stage1_step_dd`, `AesGcmKdw192.stage2_step_dd`, `AesGcmKdw192.stage3_step_dd`, `AesGcmKdw192.stage4_step_dd`, `AesGcmKdw192.stage5_step_dd`, `AesGcmKdw192.stage6_step_dd`, `AesGcmKdw192.stage7_step_dd`, `AesGcmKdw192.tstart_step_dd`, `AesGcmKdw256.after_loop_dd`, `AesGcmKdw256.casc1_step_dd`, `AesGcmKdw256.casc2_step_dd`, `AesGcmKdw256.casc3_step_dd`, `AesGcmKdw256.casc4_step_dd`, `AesGcmKdw256.casc5_step_dd`, `AesGcmKdw256.casc6_step_dd`, `AesGcmKdw256.casc7_step_dd`, `AesGcmKdw256.fin_step_dd`, `AesGcmKdw256.front_run_dd`, `AesGcmKdw256.main_nonempty_dd`, `AesGcmKdw256.run_mid_dd`, `AesGcmKdw256.tail_run_nl_dd`, `AesGcmKdw256.tstart_step_dd`, `AesGcmKdw.after_loop_dd`, `AesGcmKdw.casc1_step_dd`, `AesGcmKdw.casc2_step_dd`, `AesGcmKdw.casc3_step_dd`, `AesGcmKdw.casc4_step_dd`, `AesGcmKdw.casc5_step_dd`, `AesGcmKdw.casc6_step_dd`, `AesGcmKdw.fin_step_dd`, `AesGcmKdw.front_run_dd`, `AesGcmKdw.loop_to_tail_dd`, `AesGcmKdw.run_mid_dd`, `AesGcmKdw.stage1_step_dd`, `AesGcmKdw.stage2_step_dd`, `AesGcmKdw.stage3_step_dd`, `AesGcmKdw.stage4_step_dd`, `AesGcmKdw.stage5_step_dd`, `AesGcmKdw.stage6_step_dd`, `AesGcmKdw.stage7_step_dd` and `AesGcmKdw.tstart_step_dd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem Reach.done_dd {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q := by
  sorry

end AesGcmAllFw
end
