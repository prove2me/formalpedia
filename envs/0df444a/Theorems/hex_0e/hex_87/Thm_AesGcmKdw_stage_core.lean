-- Prove2me | Theorems.hex_0e.hex_87.Thm_AesGcmKdw_stage_core
-- name    : AesGcmKdw.stage_core
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:53:15.475127+00:00
-- url     : https://prove2.me/theorems/0e870b88-f642-5e65-9d70-836d21ecfd37
-- title:
--   AesGcmKdw.stage_core (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem stage_core (L : Layout g m0) {k i b : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) {s s' : State}
--       (I : SIn pl ex g m0 k i b s)
--       (hrun : s'.status = .Running) (hCL : (P pl ex).CodeLoaded s'.mem)
--       (hpc : s'.pc = pl.base + BitVec.ofNat 64 (stOff (i + 1))) (hal : s'.spAligned = true)
--       (hsp : s'.sp = s.sp)
--       (hx0 : s'.regs.regs 0#5 = s.regs.regs 0#5 + 0x10#64)
--       (hx2 : s'.regs.regs 2#5 = s.regs.regs 2#5 + 16#64)
--       (hxo : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s'.regs.regs r = s.regs.regs r)
--       (hm : s'.mem = s.mem.write128 (s.regs.regs 2#5) (s.vregs.regs 12#5))
--       (h9 : leBytes 16 (s'.vregs.regs 9#5) = inB g (b + 1))
--       (h12 : s'.vregs.regs 12#5 =
--         s'.vregs.regs 9#5 ^^^ s.vregs.regs (BitVec.ofNat 5 i) ^^^ s.vregs.regs 29#5)
--       (h16 : s'.vregs.regs 16#5 = 0)
--       (h17 : s'.vregs.regs 17#5 = (if i = 1 then 0 else s.vregs.regs 17#5) ^^^
--         pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
--           (lo (pw g.H (9 - i))))
--       (h19 : s'.vregs.regs 19#5 = (if i = 1 then 0 else s.vregs.regs 19#5) ^^^
--         pm (hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
--           (hi (pw g.H (9 - i))))
--       (h18 : s'.vregs.regs 18#5 = (if i = 1 then 0 else s.vregs.regs 18#5) ^^^
--         pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)) ^^^
--             hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
--           (lo (pw g.H (9 - i)) ^^^ hi (pw g.H (9 - i))))
--       (h29 : s'.vregs.regs 29#5 = s.vregs.regs 29#5)
--       (h30 : s'.vregs.regs 30#5 = s.vregs.regs 30#5)
--       (h31 : s'.vregs.regs 31#5 = s.vregs.regs 31#5)
--       (hks : ∀ j, i + 1 ≤ j → j < 8 →
--         s'.vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 j))
--       (htab : TabR g.H (i + 1) s') :
--       SIn pl ex g m0 k (i + 1) (b + 1) s'
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P`, `AesGcmFw.hi`, `AesGcmFw.lo`, `AesGcmFw.pm`, `AesGcmFw.rev64`, `AesGcmKdw.LG`, `AesGcmKdw.Layout`, `AesGcmKdw.SIn`, `AesGcmKdw.TabR`, `AesGcmKdw.inB`, `AesGcmKdw.pw`, `AesGcmKdw.stOff` and `AesGcmKdw.swap64` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw.stage1_step`, `AesGcmKdw.stage2_step`, `AesGcmKdw.stage3_step`, `AesGcmKdw.stage4_step`, `AesGcmKdw.stage5_step`, `AesGcmKdw.stage6_step` and `AesGcmKdw.stage7_step` of this split import it.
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
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem stage_core (L : Layout g m0) {k i b : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) {s s' : State}
    (I : SIn pl ex g m0 k i b s)
    (hrun : s'.status = .Running) (hCL : (P pl ex).CodeLoaded s'.mem)
    (hpc : s'.pc = pl.base + BitVec.ofNat 64 (stOff (i + 1))) (hal : s'.spAligned = true)
    (hsp : s'.sp = s.sp)
    (hx0 : s'.regs.regs 0#5 = s.regs.regs 0#5 + 0x10#64)
    (hx2 : s'.regs.regs 2#5 = s.regs.regs 2#5 + 16#64)
    (hxo : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s'.regs.regs r = s.regs.regs r)
    (hm : s'.mem = s.mem.write128 (s.regs.regs 2#5) (s.vregs.regs 12#5))
    (h9 : leBytes 16 (s'.vregs.regs 9#5) = inB g (b + 1))
    (h12 : s'.vregs.regs 12#5 =
      s'.vregs.regs 9#5 ^^^ s.vregs.regs (BitVec.ofNat 5 i) ^^^ s.vregs.regs 29#5)
    (h16 : s'.vregs.regs 16#5 = 0)
    (h17 : s'.vregs.regs 17#5 = (if i = 1 then 0 else s.vregs.regs 17#5) ^^^
      pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (lo (pw g.H (9 - i))))
    (h19 : s'.vregs.regs 19#5 = (if i = 1 then 0 else s.vregs.regs 19#5) ^^^
      pm (hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (hi (pw g.H (9 - i))))
    (h18 : s'.vregs.regs 18#5 = (if i = 1 then 0 else s.vregs.regs 18#5) ^^^
      pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)) ^^^
          hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (lo (pw g.H (9 - i)) ^^^ hi (pw g.H (9 - i))))
    (h29 : s'.vregs.regs 29#5 = s.vregs.regs 29#5)
    (h30 : s'.vregs.regs 30#5 = s.vregs.regs 30#5)
    (h31 : s'.vregs.regs 31#5 = s.vregs.regs 31#5)
    (hks : ∀ j, i + 1 ≤ j → j < 8 →
      s'.vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 j))
    (htab : TabR g.H (i + 1) s') :
    SIn pl ex g m0 k (i + 1) (b + 1) s' := by
  sorry

end

end AesGcmKdw
end
