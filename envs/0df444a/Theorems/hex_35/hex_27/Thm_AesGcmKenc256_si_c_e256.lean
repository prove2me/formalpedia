-- Prove2me | Theorems.hex_35.hex_27.Thm_AesGcmKenc256_si_c_e256
-- name    : AesGcmKenc256.si_c_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:50.087005+00:00
-- url     : https://prove2.me/theorems/3527d202-1ad7-5ee5-b7d1-832f034c5f39
-- title:
--   AesGcmKenc256.si_c_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem si_c_e256 {k q i : Nat} {s : State} (I : SI pl ex g m0 k q i s) :
--       swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) = tb g k q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.rev64`, `AesGcmKenc256.LG`, `AesGcmKenc256.SI`, `AesGcmKenc256.swap64` and `AesGcmKenc256.tb` (definitions bundle `Ke256B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc256.from_cc1_e256`, `AesGcmKenc256.from_cc3_e256`, `AesGcmKenc256.from_cc5_e256`, `AesGcmKenc256.from_cc7_e256`, `AesGcmKenc256.run_s7_e256` and `AesGcmKenc256.tail_run_fix_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem si_c_e256 {k q i : Nat} {s : State} (I : SI pl ex g m0 k q i s) :
    swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) = tb g k q := by
  sorry

end

end AesGcmKenc256
end
