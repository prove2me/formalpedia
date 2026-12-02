-- Prove2me | Theorems.hex_17.hex_af.Thm_AesGcmAllKenc192_run_mid_e192
-- name    : AesGcmAllKenc192.run_mid_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:25:30.476732+00:00
-- url     : https://prove2.me/theorems/17afc8fd-a680-5559-80c6-0a4a1fa10b3e
-- title:
--   AesGcmAllKenc192.run_mid_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 24 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc192`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll`):
--
--   ```lean
--   theorem run_mid_e192 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (g : LG) (L : Layout g m0)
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
--       (h16 : s.regs.regs 16#5 = ivP)  (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) s (fun u => ∃ r0 : BitVec 5 → BitVec 64,
--         AtEnd pl ex { g with r0 := r0 } m0 ivP s.regs.regs u)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllFw.Readable`, `AesGcmAllKenc192.AtEnd`, `AesGcmAllKenc192.LG`, `AesGcmAllKenc192.Layout`, `AesGcmAllKenc192.MEnv`, `AesGcmAllKenc192.Rd`, `AesGcmAllKenc192.fnOff` and `AesGcmAllKenc192.kbits` (definitions bundle `Kd192B000` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel` of this split imports it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 24 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_02.hex_ee.Def_Kd192B000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

section
variable {pl : Placement} {ex : String → Option (State → State)} {m0 : Memory}

theorem run_mid_e192 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (g : LG) (L : Layout g m0)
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
    (h16 : s.regs.regs 16#5 = ivP)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun u => ∃ r0 : BitVec 5 → BitVec 64,
      AtEnd pl ex { g with r0 := r0 } m0 ivP s.regs.regs u) := by
  sorry

end

end AesGcmAllKenc192
end
