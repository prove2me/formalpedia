-- Prove2me | Theorems.hex_34.hex_d8.Thm_ChachaPolyCt_hchachaOk
-- name    : ChachaPolyCt.hchachaOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:34:14.83331+00:00
-- url     : https://prove2.me/theorems/34d8f329-f5ed-5e10-a99f-94906e971b40
-- title:
--   chacha/internal.h, CRYPTO_hchacha20 — computes HChaCha20 in constant time
-- statement:
--   For every deterministic kernel `k` (`KernelOk`), `HChachaOk (kernelProgram k)` (bundle `ChachaPolyCt_Leaf`): `CRYPTO_hchacha20(out, key, nonce)`, with the three pointers and the return address public (and a return site of the call: one of `returnSites`, with `sp` 16-byte aligned), the 32-byte key and 16-byte nonce readable, the 32-byte output writable and disjoint from both, returns under AAPCS64 having written `hchacha20` of the key and the nonce (bundle `ChachaPolyBoringssl_XChacha`) to the output; two runs that agree outside secret places have constant-time equivalent traces. Key and nonce may be secret; afterwards the output, the stack used, the caller-saved registers and the flags may hold secrets.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/chacha.cc (CRYPTO_hchacha20)

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

open ChachaPolyCt

theorem ChachaPolyCt.hchachaOk :
    ∀ k, KernelOk k → HChachaOk (kernelProgram k) := by
  sorry
