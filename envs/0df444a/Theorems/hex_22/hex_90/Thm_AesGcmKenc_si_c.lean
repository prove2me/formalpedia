-- Prove2me | Theorems.hex_22.hex_90.Thm_AesGcmKenc_si_c
-- name    : AesGcmKenc.si_c
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:54.666204+00:00
-- url     : https://prove2.me/theorems/2290c18a-c9d6-50e7-9328-8273d69c0c5a
-- title:
--   AesGcmKenc.si_c (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem si_c {k q i : Nat} {s : State} (I : SI pl ex g m0 k q i s) :
--       swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) = tb g k q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.rev64`, `AesGcmKenc.LG`, `AesGcmKenc.SI`, `AesGcmKenc.swap64` and `AesGcmKenc.tb` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc.from_cc3`, `AesGcmKenc.from_cc6`, `AesGcmKenc.from_cc7`, `AesGcmKenc.run_s6` and `AesGcmKenc.tail_run_fix` of this split import it.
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
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem si_c {k q i : Nat} {s : State} (I : SI pl ex g m0 k q i s) :
    swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) = tb g k q := by
  sorry

end

end AesGcmKenc
end
