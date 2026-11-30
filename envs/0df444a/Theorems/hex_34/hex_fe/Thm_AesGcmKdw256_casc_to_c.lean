-- Prove2me | Theorems.hex_34.hex_fe.Thm_AesGcmKdw256_casc_to_c
-- name    : AesGcmKdw256.casc_to_c
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:46:01.428374+00:00
-- url     : https://prove2.me/theorems/34fe6b01-d200-5c7d-b089-40a5f4508a50
-- title:
--   AesGcmKdw256.casc_to_c (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open AesGcmKdw`, `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem casc_to_c {k c : Nat} (hc : c ≤ 6) {s t : State} (I : CIn pl ex g m0 k c s)
--       (hpc : t.pc = pl.base + BitVec.ofNat 64 (cOff (c + 1))) (hrun : t.status = .Running)
--       (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = s.sp)
--       (hr : g.N + (c + 1) ≤ k + 8) (hx : ∀ r, t.regs.regs r = s.regs.regs r) (hm : t.mem = s.mem)
--       (h9 : t.vregs.regs 9#5 = s.vregs.regs 9#5) (h12 : t.vregs.regs 12#5 = s.vregs.regs 12#5)
--       (h16 : t.vregs.regs 16#5 = s.vregs.regs 16#5) (h29 : t.vregs.regs 29#5 = s.vregs.regs 29#5)
--       (h1 : t.vregs.regs 1#5 = s.vregs.regs 1#5)
--       (hs1 : t.vregs.regs (BitVec.ofNat 5 (c + 1)) = s.vregs.regs 1#5)
--       (hsh : ∀ j, c + 2 ≤ j → j < 8 →
--         t.vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 (j - 1)))
--       (hz : t.vregs.regs 17#5 = 0 ∧ t.vregs.regs 18#5 = 0 ∧ t.vregs.regs 19#5 = 0)
--       (h25 : t.vregs.regs 25#5 = s.vregs.regs 25#5) (h23 : t.vregs.regs 23#5 = s.vregs.regs 23#5)
--       (h22 : t.vregs.regs 22#5 = s.vregs.regs 22#5) (h20 : t.vregs.regs 20#5 = s.vregs.regs 20#5)
--       (h21 : t.vregs.regs 21#5 = s.vregs.regs 21#5)
--       (h24 : t.vregs.regs 24#5 = if c + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
--         else kara (pw g.H 4) ++ kara (pw g.H 3))
--       (h30 : t.vregs.regs 30#5 = sub4s (s.vregs.regs 30#5) (s.vregs.regs 31#5))
--       (h31 : t.vregs.regs 31#5 = s.vregs.regs 31#5) :
--       CIn pl ex g m0 k (c + 1) t
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P`, `AesGcmKdw.sub4s`, `AesGcmKdw256.CIn`, `AesGcmKdw256.LG`, `AesGcmKdw256.cOff` and `AesGcmKdw256.pw` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw256.casc1_step`, `AesGcmKdw256.casc2_step`, `AesGcmKdw256.casc3_step`, `AesGcmKdw256.casc4_step`, `AesGcmKdw256.casc5_step` and `AesGcmKdw256.casc6_step` of this split import it.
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
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem casc_to_c {k c : Nat} (hc : c ≤ 6) {s t : State} (I : CIn pl ex g m0 k c s)
    (hpc : t.pc = pl.base + BitVec.ofNat 64 (cOff (c + 1))) (hrun : t.status = .Running)
    (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = s.sp)
    (hr : g.N + (c + 1) ≤ k + 8) (hx : ∀ r, t.regs.regs r = s.regs.regs r) (hm : t.mem = s.mem)
    (h9 : t.vregs.regs 9#5 = s.vregs.regs 9#5) (h12 : t.vregs.regs 12#5 = s.vregs.regs 12#5)
    (h16 : t.vregs.regs 16#5 = s.vregs.regs 16#5) (h29 : t.vregs.regs 29#5 = s.vregs.regs 29#5)
    (h1 : t.vregs.regs 1#5 = s.vregs.regs 1#5)
    (hs1 : t.vregs.regs (BitVec.ofNat 5 (c + 1)) = s.vregs.regs 1#5)
    (hsh : ∀ j, c + 2 ≤ j → j < 8 →
      t.vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 (j - 1)))
    (hz : t.vregs.regs 17#5 = 0 ∧ t.vregs.regs 18#5 = 0 ∧ t.vregs.regs 19#5 = 0)
    (h25 : t.vregs.regs 25#5 = s.vregs.regs 25#5) (h23 : t.vregs.regs 23#5 = s.vregs.regs 23#5)
    (h22 : t.vregs.regs 22#5 = s.vregs.regs 22#5) (h20 : t.vregs.regs 20#5 = s.vregs.regs 20#5)
    (h21 : t.vregs.regs 21#5 = s.vregs.regs 21#5)
    (h24 : t.vregs.regs 24#5 = if c + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3))
    (h30 : t.vregs.regs 30#5 = sub4s (s.vregs.regs 30#5) (s.vregs.regs 31#5))
    (h31 : t.vregs.regs 31#5 = s.vregs.regs 31#5) :
    CIn pl ex g m0 k (c + 1) t := by
  sorry

end

end AesGcmKdw256
end
