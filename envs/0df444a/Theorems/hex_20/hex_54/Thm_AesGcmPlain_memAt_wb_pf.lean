-- Prove2me | Theorems.hex_20.hex_54.Thm_AesGcmPlain_memAt_wb_pf
-- name    : AesGcmPlain.memAt_wb_pf
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:12:09.979544+00:00
-- url     : https://prove2.me/theorems/20548de1-1209-5564-9dda-72b6cd8031e0
-- title:
--   AesGcmPlain.memAt_wb_pf (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D`):
--
--   ```lean
--   theorem memAt_wb_pf (L : Layout g m0) {m m' : Memory} {k n : Nat} (M : MemAt g m0 m k)
--       (hkn : k + n ≤ g.N) (f : Nat → BitVec 128)
--       (hw : m' = writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f n)
--       (hf : ∀ i, i < n → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
--       MemAt g m0 m' (k + n)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.MemAt`, `AesGcmPlain.writeBlocks` and `AesGcmPlain.LG.y` (definitions bundle `PlnF000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.E128.c1_step_pf`, `AesGcmPlain.E128.c2_step_pf`, `AesGcmPlain.E128.fb_step_pf`, `AesGcmPlain.E128.mid_run_pf`, `AesGcmPlain.E128.tail_run_pf` and `AesGcmPlain.end_mem_pf` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw), Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true)); after the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_1f.hex_f5.Def_PlnF000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D

section
variable {g : LG} {m0 : Memory}

theorem memAt_wb_pf (L : Layout g m0) {m m' : Memory} {k n : Nat} (M : MemAt g m0 m k)
    (hkn : k + n ≤ g.N) (f : Nat → BitVec 128)
    (hw : m' = writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f n)
    (hf : ∀ i, i < n → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
    MemAt g m0 m' (k + n) := by
  sorry

end

end AesGcmPlain
end
