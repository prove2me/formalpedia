-- Prove2me | Theorems.hex_20.hex_04.Thm_AesGcmPlain_E128_tc_start_pf
-- name    : AesGcmPlain.E128.tc_start_pf
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:09:22.926153+00:00
-- url     : https://prove2.me/theorems/2004c6ae-8fab-5c1e-bb38-2cda80cce0e2
-- title:
--   AesGcmPlain.E128.tc_start_pf (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E128`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem tc_start_pf (L : Layout g m0) (E : REnv g m0 R) {s u : State} {k r : Nat}
--       (I : TailIn pl ex g m0 k s) (hr : g.N - k = r)
--       (hpc : u.pc = pl.base + BitVec.ofNat 64 (tcPc r)) (hrun : u.status = .Running)
--       (hCL : (P pl ex).CodeLoaded u.mem) (hal : u.spAligned = true) (hsp : u.sp = s.sp)
--       (hx0 : u.regs.regs 0#5 = s.regs.regs 0#5 + 16#64) (hx2 : u.regs.regs 2#5 = s.regs.regs 2#5)
--       (hx12 : u.regs.regs 12#5 = cnt (hi g.c0) g.N)
--       (hxk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → u.regs.regs q = s.regs.regs q)
--       (hv5 : u.vregs.regs 5#5 = s.mem.read128 (s.regs.regs 0#5) ^^^ kx s ^^^ s.vregs.regs 0#5)
--       (haes : ∀ i, 1 ≤ i → i < r →
--         u.vregs.regs (BitVec.ofNat 5 (4 - r + i)) = s.vregs.regs (BitVec.ofNat 5 i))
--       (hv8 : u.vregs.regs 8#5 = swap64 (s.vregs.regs 11#5))
--       (hH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → u.vregs.regs q = s.vregs.regs q)
--       (hacc : r ≠ 4 → u.vregs.regs 9#5 = 0 ∧ u.vregs.regs 10#5 = 0 ∧ u.vregs.regs 11#5 = 0)
--       (hmem : u.mem = s.mem) : TC pl ex g m0 k r u
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.P`, `AesGcmAllFw.hi`, `AesGcmKdec.swap64`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.cnt`, `AesGcmPlain.kx`, `AesGcmPlain.E128.REnv`, `AesGcmPlain.E128.TC`, `AesGcmPlain.E128.TailIn` and `AesGcmPlain.E128.tcPc` (definitions bundle `PlnF000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.E128.tail_start_pf` of this split imports it.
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

theorem tc_start_pf (L : Layout g m0) (E : REnv g m0 R) {s u : State} {k r : Nat}
    (I : TailIn pl ex g m0 k s) (hr : g.N - k = r)
    (hpc : u.pc = pl.base + BitVec.ofNat 64 (tcPc r)) (hrun : u.status = .Running)
    (hCL : (P pl ex).CodeLoaded u.mem) (hal : u.spAligned = true) (hsp : u.sp = s.sp)
    (hx0 : u.regs.regs 0#5 = s.regs.regs 0#5 + 16#64) (hx2 : u.regs.regs 2#5 = s.regs.regs 2#5)
    (hx12 : u.regs.regs 12#5 = cnt (hi g.c0) g.N)
    (hxk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → u.regs.regs q = s.regs.regs q)
    (hv5 : u.vregs.regs 5#5 = s.mem.read128 (s.regs.regs 0#5) ^^^ kx s ^^^ s.vregs.regs 0#5)
    (haes : ∀ i, 1 ≤ i → i < r →
      u.vregs.regs (BitVec.ofNat 5 (4 - r + i)) = s.vregs.regs (BitVec.ofNat 5 i))
    (hv8 : u.vregs.regs 8#5 = swap64 (s.vregs.regs 11#5))
    (hH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → u.vregs.regs q = s.vregs.regs q)
    (hacc : r ≠ 4 → u.vregs.regs 9#5 = 0 ∧ u.vregs.regs 10#5 = 0 ∧ u.vregs.regs 11#5 = 0)
    (hmem : u.mem = s.mem) : TC pl ex g m0 k r u := by
  sorry

end

end AesGcmPlain.E128
end
