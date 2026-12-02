-- Prove2me | Theorems.hex_28.hex_a6.Thm_AesGcmKdw192_aes12_gctr_dd
-- name    : AesGcmKdw192.aes12_gctr_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:23:01.20498+00:00
-- url     : https://prove2.me/theorems/28a67f28-0040-5550-8f55-be3c61fe2d2a
-- title:
--   AesGcmKdw192.aes12_gctr_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw`):
--
--   ```lean
--   theorem aes12_gctr_dd (key : List (BitVec 8)) (hk : key.length = 24) (K : Nat → BitVec 128)
--       (hK : KeysOk key K) (p c0 : BitVec 128) (j : Nat) :
--       leBytes 16 (p ^^^ aes12 K (ctrBlk c0 j)) =
--         gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw192.KeysOk`, `AesGcmKdw192.aes12` and `AesGcmKdw192.ctrBlk` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw192.after_loop_dd`, `AesGcmKdw192.at_of_load_dd`, `AesGcmKdw192.front_run_dd` and `AesGcmKdw192.loop_to_tail_dd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem aes12_gctr_dd (key : List (BitVec 8)) (hk : key.length = 24) (K : Nat → BitVec 128)
    (hK : KeysOk key K) (p c0 : BitVec 128) (j : Nat) :
    leBytes 16 (p ^^^ aes12 K (ctrBlk c0 j)) =
      gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p) := by
  sorry

end AesGcmKdw192
end
