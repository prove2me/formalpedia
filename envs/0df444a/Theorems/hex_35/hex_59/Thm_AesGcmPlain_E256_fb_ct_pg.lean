-- Prove2me | Theorems.hex_35.hex_59.Thm_AesGcmPlain_E256_fb_ct_pg
-- name    : AesGcmPlain.E256.fb_ct_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:50:08.273464+00:00
-- url     : https://prove2.me/theorems/35594daa-c68e-5617-bdac-36f19d096a0a
-- title:
--   AesGcmPlain.E256.fb_ct_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E256`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem fb_ct_pg (s : State) :
--       let s' := runI iE256FB s
--       s'.vregs.regs 4#5 = pin s 0 ^^^ kx s ^^^ s.vregs.regs 0#5 ∧
--       s'.vregs.regs 5#5 = pin s 1 ^^^ kx s ^^^ s.vregs.regs 1#5 ∧
--       s'.vregs.regs 6#5 = pin s 2 ^^^ kx s ^^^ s.vregs.regs 2#5 ∧
--       s'.vregs.regs 7#5 = pin s 3 ^^^ kx s ^^^ s.vregs.regs 3#5
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.iE256FB`, `AesGcmPlain.kx`, `AesGcmPlain.pin` and `AesGcmPlain.runI` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.E256.fb_step_pg` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof), Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_16.hex_24.Def_PlnG000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem fb_ct_pg (s : State) :
    let s' := runI iE256FB s
    s'.vregs.regs 4#5 = pin s 0 ^^^ kx s ^^^ s.vregs.regs 0#5 ∧
    s'.vregs.regs 5#5 = pin s 1 ^^^ kx s ^^^ s.vregs.regs 1#5 ∧
    s'.vregs.regs 6#5 = pin s 2 ^^^ kx s ^^^ s.vregs.regs 2#5 ∧
    s'.vregs.regs 7#5 = pin s 3 ^^^ kx s ^^^ s.vregs.regs 3#5 := by
  sorry

end AesGcmPlain.E256
end
