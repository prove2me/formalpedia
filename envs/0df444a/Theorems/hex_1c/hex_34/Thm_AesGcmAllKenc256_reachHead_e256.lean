-- Prove2me | Theorems.hex_1c.hex_34.Thm_AesGcmAllKenc256_reachHead_e256
-- name    : AesGcmAllKenc256.reachHead_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:54:33.951335+00:00
-- url     : https://prove2.me/theorems/1c349917-8a94-54d2-a43c-05da602e3f57
-- title:
--   AesGcmAllKenc256.reachHead_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll`):
--
--   ```lean
--   theorem reachHead_e256 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
--       (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 48396) (hal : s.spAligned = true)
--       (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
--       (hK : Rd s.mem (baseVal s (some 8#5)) 240)
--       (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
--       (h : (runI iHead s).status = .Running →
--         (runI iHead s).pc = pl.base + BitVec.ofNat 64 49412 →
--         (P pl ex).CodeLoaded (runI iHead s).mem → (runI iHead s).sp = s.sp →
--         Mono s.mem (runI iHead s).mem → Reach cpu (P pl ex) (runI iHead s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) s Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllKenc256.Mono`, `AesGcmAllKenc256.Rd`, `AesGcmAllKenc256.baseVal` and `AesGcmAllKenc256.runI` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.iHead` and `AesGcmAllKenc256.kbits` (definitions bundle `Kd256B001` of this split).
--
--   **Used by.** The proof of `AesGcmAllKenc256.front_run_e256` of this split imports it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_06.hex_8b.Def_Kd256B000
import Definitions.hex_9d.hex_45.Def_Kd256B001

section

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem reachHead_e256 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 48396) (hal : s.spAligned = true)
    (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iHead s).status = .Running →
      (runI iHead s).pc = pl.base + BitVec.ofNat 64 49412 →
      (P pl ex).CodeLoaded (runI iHead s).mem → (runI iHead s).sp = s.sp →
      Mono s.mem (runI iHead s).mem → Reach cpu (P pl ex) (runI iHead s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  sorry

end AesGcmAllKenc256
end
