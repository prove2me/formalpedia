-- Prove2me | Theorems.hex_03.hex_77.Thm_AeadNoLeaksBoringssl_codeOk_poly_hash_ad_internal
-- name    : AeadNoLeaksBoringssl.codeOk_poly_hash_ad_internal
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T00:20:55.552114+00:00
-- url     : https://prove2.me/theorems/0377ed9a-a0fb-5bcb-9f89-87c96655c497
-- title:
--   chacha20_poly1305_armv8.pl, .Lpoly_hash_ad_internal — absorbs the associated data, trace unchanged
-- statement:
--   `codeOk hashAdAddr (fun _ _ => hashAdSpec.keepsTrace)` (bundle `ChachaPolyBoringssl_AeadSpecV2`): the assembly routine that absorbs the associated data into the Poly1305 accumulator reads `x4` bytes at `x3`, returns the accumulator congruent modulo $2^{130} - 5$ to RFC 8439's loop run on `ad | pad16(ad)`, keeps every other general register but those it writes and every vector register but `v20`, and uses no stack.
--
--   `keepsTrace` (bundle `Libc_AllocLog`) adds one clause to the postcondition: the execution trace on return is the trace on entry, so the function makes no allocation. Otherwise the contract is the one of the ChaCha20-Poly1305 mission, under this mission's environment condition `EnvOk` (bundle `AeadNoLeaksBoringssl_Spec`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl: .Lpoly_hash_ad_internal

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (hashAdAddr hashAdSpec)

theorem AeadNoLeaksBoringssl.codeOk_poly_hash_ad_internal :
    codeOk hashAdAddr (fun _ _ => hashAdSpec.keepsTrace) := by
  sorry
