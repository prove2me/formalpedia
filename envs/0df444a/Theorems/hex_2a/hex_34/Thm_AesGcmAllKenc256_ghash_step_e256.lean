-- Prove2me | Theorems.hex_2a.hex_34.Thm_AesGcmAllKenc256_ghash_step_e256
-- name    : AesGcmAllKenc256.ghash_step_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:42.231665+00:00
-- url     : https://prove2.me/theorems/2a342c5a-5627-5966-bda5-7ba093d0b834
-- title:
--   AesGcmAllKenc256.ghash_step_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem ghash_step_e256 (s : State) (H Y : BitVec 128) (hT : TabOk H (tab s))
--       (hc : redc s = AesGcmGh.c64) (hY : s.vregs.regs 19#5 = Y) :
--       red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) =
--         G H Y ((List.range 8).map (gblk s))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.TabOk`, `AesGcmAllKenc256.accH`, `AesGcmAllKenc256.accL`, `AesGcmAllKenc256.accM`, `AesGcmGh.G` and `AesGcmGh.c64` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.gblk` and `AesGcmAllKenc256.tab` (definitions bundle `Kd256B001` of this split); `AesGcmAllKenc256.mids`, `AesGcmAllKenc256.pows`, `AesGcmAllKenc256.red8` and `AesGcmAllKenc256.redc` (definitions bundle `Kd256B002` of this split).
--
--   **Used by.** The proof of `AesGcmAllKenc256.seg_ghash_e256` of this split imports it.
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

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem ghash_step_e256 (s : State) (H Y : BitVec 128) (hT : TabOk H (tab s))
    (hc : redc s = AesGcmGh.c64) (hY : s.vregs.regs 19#5 = Y) :
    red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) =
      G H Y ((List.range 8).map (gblk s)) := by
  sorry

end AesGcmAllKenc256
end
