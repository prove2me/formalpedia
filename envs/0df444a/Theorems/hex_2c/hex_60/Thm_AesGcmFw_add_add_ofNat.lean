-- Prove2me | Theorems.hex_2c.hex_60.Thm_AesGcmFw_add_add_ofNat
-- name    : AesGcmFw.add_add_ofNat
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:13:10.663311+00:00
-- url     : https://prove2.me/theorems/2c60b075-197a-5245-92c7-a20c9e66cc44
-- title:
--   AesGcmFw.add_add_ofNat (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmFw`, with `open Arm64 Arm64.Obj`, `open AesGcmDebian (leBytes)`):
--
--   ```lean
--   theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
--       a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y)
--   ```
--
--   **Used by.** The proofs of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, `AesGcmFw.canRead_slice`, `AesGcmKdw192.after_loop`, `AesGcmKdw192.at_of_load`, `AesGcmKdw192.front_run`, `AesGcmKdw192.in_block`, `AesGcmKdw192.memAt_write`, `AesGcmKdw192.run_mid`, `AesGcmKdw192.seg_ghash`, `AesGcmKdw192.tab_read`, `AesGcmKdw192.tail_run_nl`, `AesGcmKdw192.tstart_step`, `AesGcmKdw256.after_loop`, `AesGcmKdw256.at_of_load`, `AesGcmKdw256.front_run`, `AesGcmKdw256.in_block`, `AesGcmKdw256.memAt_write`, `AesGcmKdw256.run_mid`, `AesGcmKdw256.seg_ghash`, `AesGcmKdw256.tab_read`, `AesGcmKdw256.tail_run_nl`, `AesGcmKdw256.tstart_step`, `AesGcmKdw.at_of_load`, `AesGcmKdw.casc5_step`, `AesGcmKdw.fin_step`, `AesGcmKdw.front_run`, `AesGcmKdw.loop_run`, `AesGcmKdw.memAt_write`, `AesGcmKdw.run_mid`, `AesGcmKdw.seg_ghash`, `AesGcmKdw.tail_run_nl` and `AesGcmKdw.tstart_step` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  sorry

end AesGcmFw
end
