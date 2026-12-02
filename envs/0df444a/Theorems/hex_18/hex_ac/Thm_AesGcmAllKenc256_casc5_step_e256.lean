-- Prove2me | Theorems.hex_18.hex_ac.Thm_AesGcmAllKenc256_casc5_step_e256
-- name    : AesGcmAllKenc256.casc5_step_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:53:32.563721+00:00
-- url     : https://prove2.me/theorems/18acd5e4-3521-5f3b-bad7-4b39321885b7
-- title:
--   AesGcmAllKenc256.casc5_step_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem casc5_step_e256 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (Ly : Layout g m0) {ivP : BitVec 64}
--       {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k : Nat} {s : State} (C : CC pl ex g m0 k 5 s)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 52372)  (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) s (fun t => CC pl ex g m0 k 6 t ∧ t.pc = pl.base + BitVec.ofNat 64 52392 ∧
--         t.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k))) (~~~((0x020#12).zeroExtend 64)) true).2)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllKenc256.CC`, `AesGcmAllKenc256.LG`, `AesGcmAllKenc256.Layout` and `AesGcmAllKenc256.REnv` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.kbits` (definitions bundle `Kd256B001` of this split).
--
--   **Used by.** The proof of `AesGcmAllKenc256.from_cc5_e256` of this split imports it.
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
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem casc5_step_e256 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (Ly : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k : Nat} {s : State} (C : CC pl ex g m0 k 5 s)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52372)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => CC pl ex g m0 k 6 t ∧ t.pc = pl.base + BitVec.ofNat 64 52392 ∧
      t.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k))) (~~~((0x020#12).zeroExtend 64)) true).2) := by
  sorry

end

end AesGcmAllKenc256
end
