-- Prove2me | Theorems.hex_24.hex_a2.Thm_AesGcmPlain_D192_tail_run_pd
-- name    : AesGcmPlain.D192.tail_run_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:53:57.482625+00:00
-- url     : https://prove2.me/theorems/24a28f1c-c116-51e1-ab66-acf09f571aff
-- title:
--   AesGcmPlain.D192.tail_run_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.D192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem tail_run_pd {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {g : LG}
--       {m0 : Memory} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) (h10 : g.nr = 12)
--       (E : REnvD g) (houtR : Rd m0 g.out (16 * g.N)) {s : State} {k : Nat}
--       (I : TailIn pl ex g m0 k s) (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) s (AtEnd pl ex g m0 26016 false g.r0)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmPlain.AtEnd`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.Rd`, `AesGcmPlain.kbits`, `AesGcmPlain.D192.REnvD`, `AesGcmPlain.D192.TailIn` and `AesGcmPlain.LG.nr` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.D192.d192_core_pd` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem tail_run_pd {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {g : LG}
    {m0 : Memory} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) (h10 : g.nr = 12)
    (E : REnvD g) (houtR : Rd m0 g.out (16 * g.N)) {s : State} {k : Nat}
    (I : TailIn pl ex g m0 k s) (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (AtEnd pl ex g m0 26016 false g.r0) := by
  sorry

end

end AesGcmPlain.D192
end
