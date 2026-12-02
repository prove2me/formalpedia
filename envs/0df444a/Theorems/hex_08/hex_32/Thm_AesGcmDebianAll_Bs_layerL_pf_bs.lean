-- Prove2me | Theorems.hex_08.hex_32.Thm_AesGcmDebianAll_Bs_layerL_pf_bs
-- name    : AesGcmDebianAll.Bs.layerL_pf_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:39.974244+00:00
-- url     : https://prove2.me/theorems/08325cdb-a888-509e-b3ef-5726b878fa1f
-- title:
--   AesGcmDebianAll.Bs.layerL_pf_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs`, with `open AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem layerL_pf_bs (V : VF) (T : Nat → List (BitVec 8)) (hT : ∀ r, r < 8 → (T r).length = 16)
--       (kl : BitVec 128) (h : Rep id sboxRegs V T) :
--       ∀ r, r < 8 → bytesOf (runOps (fun _ => kl) segL V (outReg r)) = xorBytes (T r) (bytesOf kl)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmDebianAll.Bs.Rep`, `AesGcmDebianAll.Bs.VF`, `AesGcmDebianAll.Bs.bytesOf`, `AesGcmDebianAll.Bs.outReg`, `AesGcmDebianAll.Bs.runOps`, `AesGcmDebianAll.Bs.sboxRegs` and `AesGcmDebianAll.Bs.segL` (definitions bundle `BsD000` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.Bs.e8run_correct_bs` of this split imports it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000

section

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem layerL_pf_bs (V : VF) (T : Nat → List (BitVec 8)) (hT : ∀ r, r < 8 → (T r).length = 16)
    (kl : BitVec 128) (h : Rep id sboxRegs V T) :
    ∀ r, r < 8 → bytesOf (runOps (fun _ => kl) segL V (outReg r)) = xorBytes (T r) (bytesOf kl) := by
  sorry

end AesGcmDebianAll.Bs
end
