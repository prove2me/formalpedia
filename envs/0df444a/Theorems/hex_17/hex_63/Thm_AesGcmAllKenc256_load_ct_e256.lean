-- Prove2me | Theorems.hex_17.hex_63.Thm_AesGcmAllKenc256_load_ct_e256
-- name    : AesGcmAllKenc256.load_ct_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:54:33.147331+00:00
-- url     : https://prove2.me/theorems/17634161-880c-51a9-ab87-729e5e9c23fd
-- title:
--   AesGcmAllKenc256.load_ct_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`, `open LoadSeg in`):
--
--   ```lean
--   theorem load_ct_e256 (s : State) :
--       let s' := runI iLoad s
--       s'.vregs.regs 8#5 = lct s 0 ∧ s'.vregs.regs 9#5 = lct s 1 ∧ s'.vregs.regs 10#5 = lct s 2 ∧
--       s'.vregs.regs 11#5 = lct s 3 ∧ s'.vregs.regs 12#5 = lct s 4 ∧ s'.vregs.regs 13#5 = lct s 5 ∧
--       s'.vregs.regs 14#5 = lct s 6 ∧ s'.vregs.regs 15#5 = lct s 7
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.iLoad` and `AesGcmAllKenc256.runI` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.lct` (definitions bundle `Kd256B001` of this split).
--
--   **Used by.** The proof of `AesGcmAllKenc256.front_run_e256` of this split imports it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_06.hex_8b.Def_Kd256B000
import Definitions.hex_9d.hex_45.Def_Kd256B001

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open LoadSeg in
theorem load_ct_e256 (s : State) :
    let s' := runI iLoad s
    s'.vregs.regs 8#5 = lct s 0 ∧ s'.vregs.regs 9#5 = lct s 1 ∧ s'.vregs.regs 10#5 = lct s 2 ∧
    s'.vregs.regs 11#5 = lct s 3 ∧ s'.vregs.regs 12#5 = lct s 4 ∧ s'.vregs.regs 13#5 = lct s 5 ∧
    s'.vregs.regs 14#5 = lct s 6 ∧ s'.vregs.regs 15#5 = lct s 7 := by
  sorry

end AesGcmAllKenc256
end
