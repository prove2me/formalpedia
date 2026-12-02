-- Prove2me | Theorems.hex_17.hex_c2.Thm_AesGcmAllKenc256_acc_r_e256
-- name    : AesGcmAllKenc256.acc_r_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:53:31.227223+00:00
-- url     : https://prove2.me/theorems/17c2bda0-1cca-5ca7-be20-4c2502ce9ff9
-- title:
--   AesGcmAllKenc256.acc_r_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem acc_r_e256 {g : LG} {m0 : Memory} (L : Layout g m0) (j r : Nat) (hj : j + r ≤ g.N) :
--       G g.H (g.acc j) ((List.range r).map
--         (fun i => blockOfBytes ((g.y.drop (16 * (j + i))).take 16))) = g.acc (j + r)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.LG`, `AesGcmAllKenc256.Layout`, `AesGcmGh.G`, `AesGcmAllKenc256.LG.acc` and `AesGcmAllKenc256.LG.y` (definitions bundle `Kd256B000` of this split).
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
import Definitions.hex_06.hex_8b.Def_Kd256B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

theorem acc_r_e256 {g : LG} {m0 : Memory} (L : Layout g m0) (j r : Nat) (hj : j + r ≤ g.N) :
    G g.H (g.acc j) ((List.range r).map
      (fun i => blockOfBytes ((g.y.drop (16 * (j + i))).take 16))) = g.acc (j + r) := by
  sorry

end AesGcmAllKenc256
end
