-- Prove2me | Theorems.hex_2a.hex_3a.Thm_AesGcmPlain_E128_out_block_pf
-- name    : AesGcmPlain.E128.out_block_pf
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:09:22.814161+00:00
-- url     : https://prove2.me/theorems/2a3a4ed5-1b2b-59fd-8a65-a3923394efe4
-- title:
--   AesGcmPlain.E128.out_block_pf (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E128`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem out_block_pf (L : Layout g m0) (E : REnv g m0 R) {m : Memory} {k : Nat} (M : MemAt g m0 m k)
--       (j : Nat) (hkj : k ≤ j) (hj : j < g.N) (K : Nat → BitVec 128)
--       (hK : ∀ i, i < 10 → K i = rk g m0 i) :
--       leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j)) ^^^ rk g m0 10 ^^^
--           aesPre 10 K (ctrW g.c0 j)) = (g.y.drop (16 * j)).take 16
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.MemAt`, `AesGcmPlain.aesPre`, `AesGcmPlain.ctrW`, `AesGcmPlain.E128.REnv`, `AesGcmPlain.E128.rk` and `AesGcmPlain.LG.y` (definitions bundle `PlnF000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.E128.c1_step_pf`, `AesGcmPlain.E128.c2_step_pf`, `AesGcmPlain.E128.fb_step_pf`, `AesGcmPlain.E128.mid_run_pf`, `AesGcmPlain.E128.tail_run_pf` and `AesGcmPlain.E128.tc_start_pf` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw), Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true)); after the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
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
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem out_block_pf (L : Layout g m0) (E : REnv g m0 R) {m : Memory} {k : Nat} (M : MemAt g m0 m k)
    (j : Nat) (hkj : k ≤ j) (hj : j < g.N) (K : Nat → BitVec 128)
    (hK : ∀ i, i < 10 → K i = rk g m0 i) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j)) ^^^ rk g m0 10 ^^^
        aesPre 10 K (ctrW g.c0 j)) = (g.y.drop (16 * j)).take 16 := by
  sorry

end

end AesGcmPlain.E128
end
