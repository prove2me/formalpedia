-- Prove2me | Theorems.hex_03.hex_67.Thm_AesGcmDebianAll_Bs_KC_body_bs
-- name    : AesGcmDebianAll.Bs.KC.body_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:38.571455+00:00
-- url     : https://prove2.me/theorems/0367d5d1-6b25-55cb-b252-aaa7a1c0435c
-- title:
--   AesGcmDebianAll.Bs.KC.body_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs.KC`, with `open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw`, `open AesGcmPlain (writeBlocks )`):
--
--   ```lean
--   theorem body_bs (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
--       (hcpu : CpuHas E8.fbits cpu) {m0 : Memory} {x9 x17 : BitVec 64} {nr : Nat}
--       {C : Nat → BitVec 128} (hM : MI m0 x9 x17 nr C) (hC0 : (P pl ex).CodeLoaded m0)
--       {sp : BitVec 64} {r0 : BitVec 5 → BitVec 64} {V0 : BitVec 5 → BitVec 128} {Q : State → Prop}
--       (c k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128)
--       (hk : k + c + 1 = nr - 1)
--       (h9 : r 9#5 = x9 + BitVec.ofNat 64 (16 * (k + 2))) (h10 : r 10#5 = BitVec.ofNat 64 (c + 1))
--       (h17 : r 17#5 = x17 + BitVec.ofNat 64 (16 * (1 + 8 * k)))
--       (hr : ∀ j, gk j = true → r j = r0 j) (hv : VI V0 v (C (k + 1)))
--       (hnext : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128),
--         r' 9#5 = x9 + BitVec.ofNat 64 (16 * (k + 1 + 2)) → r' 10#5 = BitVec.ofNat 64 c →
--         r' 17#5 = x17 + BitVec.ofNat 64 (16 * (1 + 8 * (k + 1))) →
--         (∀ j, gk j = true → r' j = r0 j) → VI V0 v' (C (k + 1 + 1)) →
--         Reach cpu (P pl ex) (mkS s0 (A pl 34) r' sp ps
--           (writeBlocks m0 x17 (blk C) (1 + 8 * (k + 1))) v') Q) :
--       Reach cpu (P pl ex) (mkS s0 (A pl 20) r sp ps (writeBlocks m0 x17 (blk C) (1 + 8 * k)) v) Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllFw.mkS`, `AesGcmDebianAll.Bs.E8.fbits`, `AesGcmDebianAll.Bs.KC.A`, `AesGcmDebianAll.Bs.KC.MI`, `AesGcmDebianAll.Bs.KC.VI`, `AesGcmDebianAll.Bs.KC.blk` and `AesGcmDebianAll.Bs.KC.gk` (definitions bundle `BsD000` of this split); `AesGcmPlain.writeBlocks` (definitions bundle `BsD001` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.Bs.Main.big_ok_bs` of this split imports it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_78.hex_c0.Def_BsD000
import Definitions.hex_3f.hex_94.Def_BsD001

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmPlain (writeBlocks )

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem body_bs (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas E8.fbits cpu) {m0 : Memory} {x9 x17 : BitVec 64} {nr : Nat}
    {C : Nat → BitVec 128} (hM : MI m0 x9 x17 nr C) (hC0 : (P pl ex).CodeLoaded m0)
    {sp : BitVec 64} {r0 : BitVec 5 → BitVec 64} {V0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (c k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128)
    (hk : k + c + 1 = nr - 1)
    (h9 : r 9#5 = x9 + BitVec.ofNat 64 (16 * (k + 2))) (h10 : r 10#5 = BitVec.ofNat 64 (c + 1))
    (h17 : r 17#5 = x17 + BitVec.ofNat 64 (16 * (1 + 8 * k)))
    (hr : ∀ j, gk j = true → r j = r0 j) (hv : VI V0 v (C (k + 1)))
    (hnext : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128),
      r' 9#5 = x9 + BitVec.ofNat 64 (16 * (k + 1 + 2)) → r' 10#5 = BitVec.ofNat 64 c →
      r' 17#5 = x17 + BitVec.ofNat 64 (16 * (1 + 8 * (k + 1))) →
      (∀ j, gk j = true → r' j = r0 j) → VI V0 v' (C (k + 1 + 1)) →
      Reach cpu (P pl ex) (mkS s0 (A pl 34) r' sp ps
        (writeBlocks m0 x17 (blk C) (1 + 8 * (k + 1))) v') Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 20) r sp ps (writeBlocks m0 x17 (blk C) (1 + 8 * k)) v) Q := by
  sorry

end

end AesGcmDebianAll.Bs.KC
end
