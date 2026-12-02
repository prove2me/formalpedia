-- Prove2me | Theorems.hex_27.hex_8f.Thm_AesGcmAllKenc256_renv_of_e256
-- name    : AesGcmAllKenc256.renv_of_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:54:33.856758+00:00
-- url     : https://prove2.me/theorems/278fd9dc-e4f2-5e0d-b08d-3e3860361ceb
-- title:
--   AesGcmAllKenc256.renv_of_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem renv_of_e256 {ivP : BitVec 64} (L : Layout g m0) (hN : 1 ≤ g.N) (s : State) (hsp : s.sp = g.sp0)
--       (hcP : g.cP = g.sp0 + 64#64)
--       (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
--       (h3 : s.regs.regs 3#5 = g.xiP) (h8 : s.regs.regs 8#5 = g.keyP)
--       (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N)) (h16 : s.regs.regs 16#5 = ivP)
--       (R : BitVec 5 → BitVec 64) (hR : ∀ r, r ≠ 0#5 → r ≠ 2#5 → R r = (runI iHead s).regs.regs r) :
--       REnv { g with r0 := R } ivP s.regs.regs
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.LG`, `AesGcmAllKenc256.Layout`, `AesGcmAllKenc256.REnv` and `AesGcmAllKenc256.runI` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.iHead` (definitions bundle `Kd256B001` of this split).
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
set_option maxHeartbeats 400000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem renv_of_e256 {ivP : BitVec 64} (L : Layout g m0) (hN : 1 ≤ g.N) (s : State) (hsp : s.sp = g.sp0)
    (hcP : g.cP = g.sp0 + 64#64)
    (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h3 : s.regs.regs 3#5 = g.xiP) (h8 : s.regs.regs 8#5 = g.keyP)
    (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N)) (h16 : s.regs.regs 16#5 = ivP)
    (R : BitVec 5 → BitVec 64) (hR : ∀ r, r ≠ 0#5 → r ≠ 2#5 → R r = (runI iHead s).regs.regs r) :
    REnv { g with r0 := R } ivP s.regs.regs := by
  sorry

end

end AesGcmAllKenc256
end
