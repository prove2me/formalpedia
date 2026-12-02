-- Prove2me | Theorems.hex_26.hex_e5.Thm_AesGcmPlain_memAt_wb_pd
-- name    : AesGcmPlain.memAt_wb_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T09:01:56.880533+00:00
-- url     : https://prove2.me/theorems/26e51bfe-2412-5256-91da-f4a62e3bcf44
-- title:
--   AesGcmPlain.memAt_wb_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D`):
--
--   ```lean
--   theorem memAt_wb_pd (L : Layout g m0) {m m' : Memory} {k n : Nat} (M : MemAt g m0 m k)
--       (hkn : k + n ≤ g.N) (f : Nat → BitVec 128)
--       (hw : m' = writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f n)
--       (hf : ∀ i, i < n → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
--       MemAt g m0 m' (k + n)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.MemAt`, `AesGcmPlain.writeBlocks` and `AesGcmPlain.LG.y` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.D128.c1_step_pd`, `AesGcmPlain.D128.c2_step_pd`, `AesGcmPlain.D128.c3_step_pd`, `AesGcmPlain.D128.fb_step_pd`, `AesGcmPlain.D128.lb_step_pd`, `AesGcmPlain.D128.mid_run_pd`, `AesGcmPlain.D192.c1_step_pd`, `AesGcmPlain.D192.c2_step_pd`, `AesGcmPlain.D192.fb_step_pd`, `AesGcmPlain.D192.mid_run_pd`, `AesGcmPlain.D192.tail_run_pd`, `AesGcmPlain.D256.c1_step_pd`, `AesGcmPlain.D256.c2_step_pd`, `AesGcmPlain.D256.fb_step_pd`, `AesGcmPlain.D256.loop_run_pd`, `AesGcmPlain.D256.mid_run_pd`, `AesGcmPlain.D256.tail_run_pd` and `AesGcmPlain.end_mem_pd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D

section
variable {g : LG} {m0 : Memory}

theorem memAt_wb_pd (L : Layout g m0) {m m' : Memory} {k n : Nat} (M : MemAt g m0 m k)
    (hkn : k + n ≤ g.N) (f : Nat → BitVec 128)
    (hw : m' = writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f n)
    (hf : ∀ i, i < n → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
    MemAt g m0 m' (k + n) := by
  sorry

end

end AesGcmPlain
end
