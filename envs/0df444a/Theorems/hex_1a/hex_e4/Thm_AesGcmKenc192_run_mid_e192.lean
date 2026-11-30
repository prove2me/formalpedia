-- Prove2me | Theorems.hex_1a.hex_e4.Thm_AesGcmKenc192_run_mid_e192
-- name    : AesGcmKenc192.run_mid_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:20.161743+00:00
-- url     : https://prove2.me/theorems/1ae432cb-ec77-53d3-a79b-c827dbb8b118
-- title:
--   AesGcmKenc192.run_mid_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem run_mid_e192 (hP : opensslDebianAesGcmLib.Placeable pl) (g : LG) (L : Layout g m0)
--       {ivP : BitVec 64} (M : MEnv g m0 ivP)
--       (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
--       (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
--       (houtR : Rd m0 g.out (16 * g.N))
--       (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) (s : State)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)) (hrun : s.status = .Running)
--       (hCL : (P pl ex).CodeLoaded s.mem) (hal : s.spAligned = true) (hmem : s.mem = m0)
--       (hsp : s.sp = g.sp0) (hcP : g.cP = g.sp0 + 64#64)
--       (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
--       (h2 : s.regs.regs 2#5 = g.out) (h3 : s.regs.regs 3#5 = g.xiP)
--       (h8 : s.regs.regs 8#5 = g.keyP) (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N))
--       (h16 : s.regs.regs 16#5 = ivP) :
--       Reach (P pl ex) s (fun u => ∃ r0 : BitVec 5 → BitVec 64,
--         AtEnd pl ex { g with r0 := r0 } m0 ivP s.regs.regs u)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P`, `AesGcmFw.Reach`, `AesGcmFw.Readable`, `AesGcmKenc192.AtEnd`, `AesGcmKenc192.LG`, `AesGcmKenc192.Layout`, `AesGcmKenc192.MEnv`, `AesGcmKenc192.Rd` and `AesGcmKenc192.fnOff` (definitions bundle `Ke192B000` of this split).
--
--   **Used by.** The proof of `AesGcmKenc192.main_nonempty_e192` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_a7.hex_b7.Def_Ke192B000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

section
variable {pl : Placement} {ex : String → Option (State → State)} {m0 : Memory}

theorem run_mid_e192 (hP : opensslDebianAesGcmLib.Placeable pl) (g : LG) (L : Layout g m0)
    {ivP : BitVec 64} (M : MEnv g m0 ivP)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) (s : State)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)) (hrun : s.status = .Running)
    (hCL : (P pl ex).CodeLoaded s.mem) (hal : s.spAligned = true) (hmem : s.mem = m0)
    (hsp : s.sp = g.sp0) (hcP : g.cP = g.sp0 + 64#64)
    (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : s.regs.regs 2#5 = g.out) (h3 : s.regs.regs 3#5 = g.xiP)
    (h8 : s.regs.regs 8#5 = g.keyP) (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N))
    (h16 : s.regs.regs 16#5 = ivP) :
    Reach (P pl ex) s (fun u => ∃ r0 : BitVec 5 → BitVec 64,
      AtEnd pl ex { g with r0 := r0 } m0 ivP s.regs.regs u) := by
  sorry

end

end AesGcmKenc192
end
