-- Prove2me | Theorems.hex_2c.hex_f5.Thm_AesGcmKdw192_tab_read_dd
-- name    : AesGcmKdw192.tab_read_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:25:06.113537+00:00
-- url     : https://prove2.me/theorems/2cf5675d-48e7-5726-b70c-0833f54c56a4
-- title:
--   AesGcmKdw192.tab_read_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw`):
--
--   ```lean
--   theorem tab_read_dd (L : Layout g m0) {m : Memory} {b : Nat} (M : MemAt g m0 m b) (hb : b ≤ g.N)
--       (o : Nat) (h1 : 32 ≤ o) (h2 : o + 16 ≤ 224) :
--       m.read128 (g.xiP + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw192.LG`, `AesGcmKdw192.Layout` and `AesGcmKdw192.MemAt` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw192.casc5_step_dd`, `AesGcmKdw192.fin_step_dd`, `AesGcmKdw192.run_mid_dd`, `AesGcmKdw192.stage2_step_dd`, `AesGcmKdw192.stage3_step_dd`, `AesGcmKdw192.stage4_step_dd`, `AesGcmKdw192.stage5_step_dd`, `AesGcmKdw192.stage6_step_dd`, `AesGcmKdw192.stage7_step_dd` and `AesGcmKdw192.tstart_step_dd` of this split import it.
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
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem tab_read_dd (L : Layout g m0) {m : Memory} {b : Nat} (M : MemAt g m0 m b) (hb : b ≤ g.N)
    (o : Nat) (h1 : 32 ≤ o) (h2 : o + 16 ≤ 224) :
    m.read128 (g.xiP + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
  sorry

end

end AesGcmKdw192
end
