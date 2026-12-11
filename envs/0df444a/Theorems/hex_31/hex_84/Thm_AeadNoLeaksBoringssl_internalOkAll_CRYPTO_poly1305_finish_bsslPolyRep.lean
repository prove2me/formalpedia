-- Prove2me | Theorems.hex_31.hex_84.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep
-- name    : AeadNoLeaksBoringssl.internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T01:19:14.828344+00:00
-- url     : https://prove2.me/theorems/3184f186-ce7a-5794-8b27-6c3c630e2278
-- title:
--   poly1305.cc, CRYPTO_poly1305_finish — writes the tag, trace unchanged
-- statement:
--   `CRYPTO_poly1305_finish(state, mac)` of BoringSSL's `crypto/poly1305/poly1305.cc`, in our AArch64 build, meets `polyFinishSpec` with the representation `bsslPolyRep` on every CPU and for every environment with `EnvOk`, with no bound on addresses: from a state representing a key and the bytes absorbed, the call writes RFC 8439's Poly1305 tag of those bytes to the 16-byte output, consumes the state, uses 4176 bytes of stack and keeps the execution trace unchanged (`keepsTrace`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc: CRYPTO_poly1305_finish

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_88.hex_d4.Def_ChachaPolyBoringssl_PolyRepV2

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (polyFinishSpec bsslPolyRep)

theorem AeadNoLeaksBoringssl.internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep :
    internalOkAll "CRYPTO_poly1305_finish"
      (fun _ _ => (polyFinishSpec (fr "CRYPTO_poly1305_finish") bsslPolyRep).keepsTrace) := by
  sorry
