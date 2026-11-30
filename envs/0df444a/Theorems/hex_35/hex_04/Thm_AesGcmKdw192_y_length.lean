-- Prove2me | Theorems.hex_35.hex_04.Thm_AesGcmKdw192_y_length
-- name    : AesGcmKdw192.y_length
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:34:03.277163+00:00
-- url     : https://prove2.me/theorems/3504f34e-2cc6-5c50-9e2e-80641e7deb98
-- title:
--   AesGcmKdw192.y_length (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw`):
--
--   ```lean
--   theorem y_length {g : LG} {m0 : Memory} (L : Layout g m0) : g.y.length = 16 * g.N
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw192.LG`, `AesGcmKdw192.Layout` and `AesGcmKdw192.LG.y` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2`, `AesGcmKdw192.at_of_load`, `AesGcmKdw192.memAt_write`, `AesGcmKdw192.run_mid` and `AesGcmKdw192.tail_run_nl` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option autoImplicit false

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

theorem y_length {g : LG} {m0 : Memory} (L : Layout g m0) : g.y.length = 16 * g.N := by
  sorry

end AesGcmKdw192
end
