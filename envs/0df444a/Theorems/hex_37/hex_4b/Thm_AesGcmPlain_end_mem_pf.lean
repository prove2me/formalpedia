-- Prove2me | Theorems.hex_37.hex_4b.Thm_AesGcmPlain_end_mem_pf
-- name    : AesGcmPlain.end_mem_pf
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:12:09.492521+00:00
-- url     : https://prove2.me/theorems/374b32dc-9819-5b6c-885b-fd3e6db8b29c
-- title:
--   AesGcmPlain.end_mem_pf (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D`):
--
--   ```lean
--   theorem end_mem_pf (L : Layout g m0) {m : Memory} (M : MemAt g m0 m (g.N - 1)) (hN : 1 ≤ g.N)
--       (enc : Bool) (v X : BitVec 128) (w : BitVec 64)
--       (hv : leBytes 16 v = (g.y.drop (16 * (g.N - 1))).take 16)
--       (hw : w.truncate 32 = AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (g.c0.extractLsb' 96 32) +
--         BitVec.ofNat 32 g.N))
--       (hX : leBytes 16 X = bytesOfBlock (g.acc enc g.N))
--       (m' : Memory) (hm' : m' = Memory.write128 (Memory.writeSized (Memory.write128 m
--         (g.out + BitVec.ofNat 64 (16 * (g.N - 1))) v) .W32 (g.ivP + 0x000000000000000c#64) w) g.xiP X) :
--       (∀ a, (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) →
--         (∀ j, j < 16 → a ≠ g.xiP + BitVec.ofNat 64 j) → (∀ j, j < 16 → a ≠ g.ivP + BitVec.ofNat 64 j) →
--         m'.cells a = m0.cells a) ∧
--       (∀ a, m'.perm a = m0.perm a) ∧ WOk m0 m' ∧ Readable m' g.out g.y ∧
--       Readable m' g.xiP (bytesOfBlock (g.acc enc g.N)) ∧
--       Readable m' g.ivP (bytesOfBlock (incN g.N (blockOfBytes g.ivb)))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.Readable`, `AesGcmKdec.bswap32`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.MemAt`, `AesGcmPlain.WOk`, `AesGcmPlain.LG.acc` and `AesGcmPlain.LG.y` (definitions bundle `PlnF000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.E128.tail_run_pf` of this split imports it.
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

theorem end_mem_pf (L : Layout g m0) {m : Memory} (M : MemAt g m0 m (g.N - 1)) (hN : 1 ≤ g.N)
    (enc : Bool) (v X : BitVec 128) (w : BitVec 64)
    (hv : leBytes 16 v = (g.y.drop (16 * (g.N - 1))).take 16)
    (hw : w.truncate 32 = AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (g.c0.extractLsb' 96 32) +
      BitVec.ofNat 32 g.N))
    (hX : leBytes 16 X = bytesOfBlock (g.acc enc g.N))
    (m' : Memory) (hm' : m' = Memory.write128 (Memory.writeSized (Memory.write128 m
      (g.out + BitVec.ofNat 64 (16 * (g.N - 1))) v) .W32 (g.ivP + 0x000000000000000c#64) w) g.xiP X) :
    (∀ a, (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) →
      (∀ j, j < 16 → a ≠ g.xiP + BitVec.ofNat 64 j) → (∀ j, j < 16 → a ≠ g.ivP + BitVec.ofNat 64 j) →
      m'.cells a = m0.cells a) ∧
    (∀ a, m'.perm a = m0.perm a) ∧ WOk m0 m' ∧ Readable m' g.out g.y ∧
    Readable m' g.xiP (bytesOfBlock (g.acc enc g.N)) ∧
    Readable m' g.ivP (bytesOfBlock (incN g.N (blockOfBytes g.ivb))) := by
  sorry

end

end AesGcmPlain
end
