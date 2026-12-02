-- Prove2me | Theorems.hex_04.hex_d8.Thm_AesGcmPlain_acc_step_pd
-- name    : AesGcmPlain.acc_step_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T09:01:19.416823+00:00
-- url     : https://prove2.me/theorems/04d8b270-1b5f-5b6f-bc5a-1bf98cc6f83f
-- title:
--   AesGcmPlain.acc_step_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem acc_step_pd (L : Layout g m0) (enc : Bool) (j r : Nat) (hj : j + r ≤ g.N)
--       (f : Nat → BitVec 128)
--       (hf : ∀ i, i < r → f i = blockOfBytes (((g.hx enc).drop (16 * (j + i))).take 16)) :
--       G g.H (g.acc enc j) ((List.range r).map f) = g.acc enc (j + r)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmGh.G`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.LG.acc` and `AesGcmPlain.LG.hx` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.D128.hl_ghash_pd`, `AesGcmPlain.D128.lb_step_pd`, `AesGcmPlain.D128.mid_run_pd`, `AesGcmPlain.D192.hl_ghash_pd`, `AesGcmPlain.D192.mid_run_pd`, `AesGcmPlain.D256.hl_ghash_pd`, `AesGcmPlain.D256.loop_run_pd` and `AesGcmPlain.D256.mid_run_pd` of this split import it.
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
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

theorem acc_step_pd (L : Layout g m0) (enc : Bool) (j r : Nat) (hj : j + r ≤ g.N)
    (f : Nat → BitVec 128)
    (hf : ∀ i, i < r → f i = blockOfBytes (((g.hx enc).drop (16 * (j + i))).take 16)) :
    G g.H (g.acc enc j) ((List.range r).map f) = g.acc enc (j + r) := by
  sorry

end

end AesGcmPlain
end
