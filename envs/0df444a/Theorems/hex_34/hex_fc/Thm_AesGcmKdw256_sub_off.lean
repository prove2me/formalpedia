-- Prove2me | Theorems.hex_34.hex_fc.Thm_AesGcmKdw256_sub_off
-- name    : AesGcmKdw256.sub_off
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:13:04.822133+00:00
-- url     : https://prove2.me/theorems/34fc462e-0e5c-5541-a3eb-8d6250733561
-- title:
--   AesGcmKdw256.sub_off (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open Arm64 Arm64.Obj AesGcmDebian Sp80038D Fips197`):
--
--   ```lean
--   theorem sub_off (a : BitVec 64) (n m : Nat) (h : m ≤ n) :
--       (a + BitVec.ofNat 64 n) - (a + BitVec.ofNat 64 m) = BitVec.ofNat 64 (n - m)
--   ```
--
--   **Used by.** The proof of `AesGcmKdw256.tstart_step` of this split imports it.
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

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256

open Arm64 Arm64.Obj AesGcmDebian Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem sub_off (a : BitVec 64) (n m : Nat) (h : m ≤ n) :
    (a + BitVec.ofNat 64 n) - (a + BitVec.ofNat 64 m) = BitVec.ofNat 64 (n - m) := by
  sorry

end AesGcmKdw256
end
