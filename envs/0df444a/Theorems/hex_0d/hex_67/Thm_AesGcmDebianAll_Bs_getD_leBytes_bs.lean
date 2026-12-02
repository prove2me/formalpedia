-- Prove2me | Theorems.hex_0d.hex_67.Thm_AesGcmDebianAll_Bs_getD_leBytes_bs
-- name    : AesGcmDebianAll.Bs.getD_leBytes_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:16.465751+00:00
-- url     : https://prove2.me/theorems/0d67c0b0-768a-541c-80d2-009d34ca8414
-- title:
--   AesGcmDebianAll.Bs.getD_leBytes_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs`, with `open AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem getD_leBytes_bs (v : BitVec 128) (q : Nat) (hq : q < 16) :
--       (leBytes 16 v).getD q 0 = v.extractLsb' (8 * q) 8
--   ```
--
--   **Used by.** The proof of `AesGcmDebianAll.Bs.layerL_pf_bs` of this split imports it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

section

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem getD_leBytes_bs (v : BitVec 128) (q : Nat) (hq : q < 16) :
    (leBytes 16 v).getD q 0 = v.extractLsb' (8 * q) 8 := by
  sorry

end AesGcmDebianAll.Bs
end
