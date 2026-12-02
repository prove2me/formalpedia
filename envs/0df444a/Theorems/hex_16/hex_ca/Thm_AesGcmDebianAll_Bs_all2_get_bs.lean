-- Prove2me | Theorems.hex_16.hex_ca.Thm_AesGcmDebianAll_Bs_all2_get_bs
-- name    : AesGcmDebianAll.Bs.all2_get_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:16.515636+00:00
-- url     : https://prove2.me/theorems/16ca090a-a030-5630-8efc-9bc9a6cc9a7f
-- title:
--   AesGcmDebianAll.Bs.all2_get_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs`, with `open AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem all2_get_bs (a b : Nat) (P : Nat → Nat → Prop) [∀ j i, Decidable (P j i)]
--       (h : ((List.range a).all fun j => (List.range b).all fun i => decide (P j i)) = true) :
--       ∀ j, j < a → ∀ i, i < b → P j i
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

theorem all2_get_bs (a b : Nat) (P : Nat → Nat → Prop) [∀ j i, Decidable (P j i)]
    (h : ((List.range a).all fun j => (List.range b).all fun i => decide (P j i)) = true) :
    ∀ j, j < a → ∀ i, i < b → P j i := by
  sorry

end AesGcmDebianAll.Bs
end
