-- Prove2me | Theorems.hex_20.hex_2e.Thm_AesGcmAllKenc256_fin_mem_e256
-- name    : AesGcmAllKenc256.fin_mem_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:06.118787+00:00
-- url     : https://prove2.me/theorems/202e179d-3b0a-547c-b07e-f56114927f3f
-- title:
--   AesGcmAllKenc256.fin_mem_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`, `open AesGcmAllKenc256.T`):
--
--   ```lean
--   theorem fin_mem_e256 (s : State) : (runI iFin s).mem =
--       Memory.write128 (fmem2 s) (s.regs.regs 3#5)
--         (finRed (s.vregs.regs 9#5 &&& fmask s) (s.vregs.regs 16#5) (s.vregs.regs 17#5)
--           (s.vregs.regs 18#5) (s.vregs.regs 19#5) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))
--           (s.vregs.regs 21#5) (Memory.readSimdSized (fmem2 s) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.iFin` and `AesGcmAllKenc256.runI` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.fmask` (definitions bundle `Kd256B001` of this split); `AesGcmAllKenc256.finRed` and `AesGcmAllKenc256.fmem2` (definitions bundle `Kd256B002` of this split).
--
--   **Used by.** The proofs of `AesGcmAllKenc256.from_cc7_e256` and `AesGcmAllKenc256.run_s7_e256` of this split import it.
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
import Definitions.hex_50.hex_0f.Def_Kd256B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197
open AesGcmAllKenc256.T

theorem fin_mem_e256 (s : State) : (runI iFin s).mem =
    Memory.write128 (fmem2 s) (s.regs.regs 3#5)
      (finRed (s.vregs.regs 9#5 &&& fmask s) (s.vregs.regs 16#5) (s.vregs.regs 17#5)
        (s.vregs.regs 18#5) (s.vregs.regs 19#5) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))
        (s.vregs.regs 21#5) (Memory.readSimdSized (fmem2 s) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) := by
  sorry

end AesGcmAllKenc256
end
