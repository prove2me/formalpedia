-- Prove2me | Theorems.hex_2f.hex_85.Thm_AesGcmKenc_front_run
-- name    : AesGcmKenc.front_run
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:35:43.168293+00:00
-- url     : https://prove2.me/theorems/2f8530e1-b771-5c35-9e3c-96fe4eabdb6e
-- title:
--   AesGcmKenc.front_run (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem front_run (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
--       (hN : 1 ≤ g.N) (hc0 : g.c0 = m0.read128 ivP) (hivR : Rd m0 ivP 16) (hxiR : Rd m0 g.xiP 16)
--       (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) (s : State)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)) (hrun : s.status = .Running)
--       (hCL : (P pl ex).CodeLoaded s.mem) (hal : s.spAligned = true) (hmem : s.mem = m0)
--       (hsp : s.sp = g.sp0) (hcP : g.cP = g.sp0 + 64#64)
--       (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
--       (h2 : s.regs.regs 2#5 = g.out) (h3 : s.regs.regs 3#5 = g.xiP)
--       (h8 : s.regs.regs 8#5 = g.keyP) (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N))
--       (h16 : s.regs.regs 16#5 = ivP) :
--       Reach (P pl ex) s (fun t => ∃ r0 : BitVec 5 → BitVec 64,
--         REnv { g with r0 := r0 } ivP s.regs.regs ∧
--         ((g.N ≤ 8 ∧ TailIn pl ex { g with r0 := r0 } m0 0 t) ∨
--          (9 ≤ g.N ∧ ((2 ≤ g.B ∧ At pl ex { g with r0 := r0 } m0 912 8 t) ∨
--            (g.B = 1 ∧ At pl ex { g with r0 := r0 } m0 2040 8 t)))))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P`, `AesGcmFw.Reach`, `AesGcmFw.Readable`, `AesGcmKenc.At`, `AesGcmKenc.LG`, `AesGcmKenc.Layout`, `AesGcmKenc.REnv`, `AesGcmKenc.Rd`, `AesGcmKenc.TailIn`, `AesGcmKenc.fnOff` and `AesGcmKenc.LG.B` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proof of `AesGcmKenc.run_mid` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem front_run (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    (hN : 1 ≤ g.N) (hc0 : g.c0 = m0.read128 ivP) (hivR : Rd m0 ivP 16) (hxiR : Rd m0 g.xiP 16)
    (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) (s : State)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)) (hrun : s.status = .Running)
    (hCL : (P pl ex).CodeLoaded s.mem) (hal : s.spAligned = true) (hmem : s.mem = m0)
    (hsp : s.sp = g.sp0) (hcP : g.cP = g.sp0 + 64#64)
    (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : s.regs.regs 2#5 = g.out) (h3 : s.regs.regs 3#5 = g.xiP)
    (h8 : s.regs.regs 8#5 = g.keyP) (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N))
    (h16 : s.regs.regs 16#5 = ivP) :
    Reach (P pl ex) s (fun t => ∃ r0 : BitVec 5 → BitVec 64,
      REnv { g with r0 := r0 } ivP s.regs.regs ∧
      ((g.N ≤ 8 ∧ TailIn pl ex { g with r0 := r0 } m0 0 t) ∨
       (9 ≤ g.N ∧ ((2 ≤ g.B ∧ At pl ex { g with r0 := r0 } m0 912 8 t) ∨
         (g.B = 1 ∧ At pl ex { g with r0 := r0 } m0 2040 8 t))))) := by
  sorry

end

end AesGcmKenc
end
