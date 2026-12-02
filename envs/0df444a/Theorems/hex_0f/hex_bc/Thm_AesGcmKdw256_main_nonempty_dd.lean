-- Prove2me | Theorems.hex_0f.hex_bc.Thm_AesGcmKdw256_main_nonempty_dd
-- name    : AesGcmKdw256.main_nonempty_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:37:02.052226+00:00
-- url     : https://prove2.me/theorems/0fbc5dd7-dd58-5700-a49f-b90fe02ce54b
-- title:
--   AesGcmKdw256.main_nonempty_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open AesGcmKdw`, `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw Sp80038D`):
--
--   ```lean
--   theorem main_nonempty_dd {cpu : V2.Cpu} (pl : Placement) (ex : String → Option (State → State)) (hEnv : EnvOk pl ex)
--       (gh : BulkGhost) (R : SepProp) (s0 : State) (hne : gh.input ≠ [])
--       (hpc : s0.pc = pl.base + BitVec.ofNat 64 53056) (hrun : s0.status = .Running)
--       (hpre : s0.mem ⊨ (kernelSpecNoWrap 32 false).pre gh s0 ∗ roData pl ∗ R)
--       (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem)
--       (hcpu : CpuHas kdBits cpu := by assumption) :
--       Reach cpu (P pl ex) s0 (Done pl (kernelSpecNoWrap 32 false) gh R s0)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.Done`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach` and `AesGcmAllFw.kdBits` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel` of this split imports it.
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
import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw Sp80038D

set_option maxHeartbeats 8000000 in
theorem main_nonempty_dd {cpu : V2.Cpu} (pl : Placement) (ex : String → Option (State → State)) (hEnv : EnvOk pl ex)
    (gh : BulkGhost) (R : SepProp) (s0 : State) (hne : gh.input ≠ [])
    (hpc : s0.pc = pl.base + BitVec.ofNat 64 53056) (hrun : s0.status = .Running)
    (hpre : s0.mem ⊨ (kernelSpecNoWrap 32 false).pre gh s0 ∗ roData pl ∗ R)
    (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s0 (Done pl (kernelSpecNoWrap 32 false) gh R s0) := by
  sorry

end AesGcmKdw256
end
