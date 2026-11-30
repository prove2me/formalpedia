-- Prove2me | Theorems.hex_01.hex_f3.Thm_AesGcmKenc192_sim_chain_e192
-- name    : AesGcmKenc192.sim_chain_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:38:49.419454+00:00
-- url     : https://prove2.me/theorems/01f33bac-5ac6-5410-9949-5eda2d56bf77
-- title:
--   AesGcmKenc192.sim_chain_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem sim_chain_e192 {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
--       ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
--         Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
--         (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc192.Acc`, `AesGcmKenc192.Perm0`, `AesGcmKenc192.Rel`, `AesGcmKenc192.Sim` and `AesGcmKenc192.runI` (definitions bundle `Ke192B000` of this split); `AesGcmKenc192.chain` (definitions bundle `Ke192B002` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc192.chainBodyT_e192`, `AesGcmKenc192.chainTailT_e192`, `AesGcmKenc192.from_cc2_e192`, `AesGcmKenc192.from_cc4_e192`, `AesGcmKenc192.from_cc7_e192`, `AesGcmKenc192.front_run_e192`, `AesGcmKenc192.reachHead_e192`, `AesGcmKenc192.run_s7_e192` and `AesGcmKenc192.tail_run_fix_e192` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ef.hex_ff.Def_Ke192B002

section

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem sim_chain_e192 {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  := by
  sorry

end AesGcmKenc192
end
