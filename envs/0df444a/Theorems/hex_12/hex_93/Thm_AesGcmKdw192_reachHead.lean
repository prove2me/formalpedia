-- Prove2me | Theorems.hex_12.hex_93.Thm_AesGcmKdw192_reachHead
-- name    : AesGcmKdw192.reachHead
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:33:38.073156+00:00
-- url     : https://prove2.me/theorems/1293b5f7-e6aa-5b7e-a75c-eef72ac89468
-- title:
--   AesGcmKdw192.reachHead (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw`):
--
--   ```lean
--   theorem reachHead {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
--       (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 44076) (hal : s.spAligned = true)
--       (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
--       (hK : Rd s.mem (baseVal s (some 8#5)) 208)
--       (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
--       (h : (runI iHead s).status = .Running →
--         (runI iHead s).pc = pl.base + BitVec.ofNat 64 44964 →
--         (P pl ex).CodeLoaded (runI iHead s).mem → (runI iHead s).sp = s.sp →
--         Mono s.mem (runI iHead s).mem → Reach (P pl ex) (runI iHead s) Q) :
--       Reach (P pl ex) s Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P`, `AesGcmFw.Reach`, `AesGcmKdw.Mono`, `AesGcmKdw.Rd`, `AesGcmKdw.baseVal`, `AesGcmKdw.runI` and `AesGcmKdw192.iHead` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw192.front_run` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem reachHead {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 44076) (hal : s.spAligned = true)
    (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
    (hK : Rd s.mem (baseVal s (some 8#5)) 208)
    (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iHead s).status = .Running →
      (runI iHead s).pc = pl.base + BitVec.ofNat 64 44964 →
      (P pl ex).CodeLoaded (runI iHead s).mem → (runI iHead s).sp = s.sp →
      Mono s.mem (runI iHead s).mem → Reach (P pl ex) (runI iHead s) Q) :
    Reach (P pl ex) s Q := by
  sorry

end AesGcmKdw192
end
