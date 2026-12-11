-- Prove2me | Theorems.hex_41.hex_f7.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_poly1305_update_bsslPolyRep
-- name    : AeadNoLeaksBoringssl.internalOkAll_CRYPTO_poly1305_update_bsslPolyRep
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T01:19:16.952964+00:00
-- url     : https://prove2.me/theorems/41f7db3c-a1c4-5654-bfba-847922a05d8d
-- title:
--   poly1305.cc, CRYPTO_poly1305_update — keeps bsslPolyRep, trace unchanged
-- statement:
--   `CRYPTO_poly1305_update(state, in, in_len)` of BoringSSL's `crypto/poly1305/poly1305.cc`, in our AArch64 build, meets `polyUpdateSpec` with the representation `bsslPolyRep` on every CPU and for every environment with `EnvOk`, with no bound on addresses: a state representing a key and the bytes absorbed so far represents, on return, the same key and those bytes followed by the input, which is only read; the call uses 4192 bytes of stack and keeps the execution trace unchanged (`keepsTrace`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc: CRYPTO_poly1305_update

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_88.hex_d4.Def_ChachaPolyBoringssl_PolyRepV2

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (polyUpdateSpec bsslPolyRep)

theorem AeadNoLeaksBoringssl.internalOkAll_CRYPTO_poly1305_update_bsslPolyRep :
    internalOkAll "CRYPTO_poly1305_update"
      (fun _ _ => (polyUpdateSpec (fr "CRYPTO_poly1305_update") bsslPolyRep).keepsTrace) := by
  sorry
