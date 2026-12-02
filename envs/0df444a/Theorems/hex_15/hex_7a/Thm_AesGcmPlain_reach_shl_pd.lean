-- Prove2me | Theorems.hex_15.hex_7a.Thm_AesGcmPlain_reach_shl_pd
-- name    : AesGcmPlain.reach_shl_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T09:03:25.308312+00:00
-- url     : https://prove2.me/theorems/157ad791-afa2-5ae7-8fae-85a30210df1b
-- title:
--   AesGcmPlain.reach_shl_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll`):
--
--   ```lean
--   theorem reach_shl_pd {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement}
--       {ex : String → Option (State → State)} (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat}
--       (S : Slice F [0x5f785508#32]) (hF : F % 4 = 0) (hlen : F + 4 ≤ 79792)
--       (hr : opensslDebianAesGcmAllText.relocAt? F = none) {s : State} {Q : State → Prop}
--       (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
--       (h : Reach cpu (P pl ex) (shlS s (pl.base + BitVec.ofNat 64 (F + 4))) Q) :
--       Reach cpu (P pl ex) s Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllFw.Slice`, `AesGcmPlain.kbits` and `AesGcmPlain.shlS` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.D128.fin_step_pd`, `AesGcmPlain.D128.lb_step_pd`, `AesGcmPlain.D128.mid_run_pd`, `AesGcmPlain.D192.fin_step_pd`, `AesGcmPlain.D192.mid_run_pd`, `AesGcmPlain.D256.fin_step_pd`, `AesGcmPlain.D256.loop_run_pd` and `AesGcmPlain.D256.mid_run_pd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem reach_shl_pd {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement}
    {ex : String → Option (State → State)} (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat}
    (S : Slice F [0x5f785508#32]) (hF : F % 4 = 0) (hlen : F + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? F = none) {s : State} {Q : State → Prop}
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (h : Reach cpu (P pl ex) (shlS s (pl.base + BitVec.ofNat 64 (F + 4))) Q) :
    Reach cpu (P pl ex) s Q := by
  sorry

end AesGcmPlain
end
