-- Prove2me | Theorems.hex_16.hex_60.Thm_ChachaPolyBoringssl_internalOk_chacha20_poly1305_open_v2
-- name    : ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:12:34.521319+00:00
-- url     : https://prove2.me/theorems/16604f0a-8c9a-5f8c-bc99-0f8f03fb7913
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — decrypts and writes the RFC 8439 tag of the ciphertext
-- statement:
--   Total correctness of the assembly function `chacha20_poly1305_open(out, in, len, ad, ad_len, data)` (`x0`–`x5`), not exported, under `internalOk` with `kernelOpenSpec` and a stack frame of 80 bytes (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition with every byte it owns or reads below $2^{48}$, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched. Ghost: the buffers, where the AD lies (`adAt`), the key, the nonce and the AD (the ghost's extra ciphertext empty).
--   - **Before:** `len` $= n$ ciphertext bytes $x$ at `in` and an output region of at least $n$ bytes at `out`, in place (the input the region's first $n$ bytes) or in separate buffers (the input owned or read-only); `ad_len` bytes of AD at `ad`, owned or read-only on their own, or inside the output region (`inside`: the entry memory holds them there, `ReadInside`); the 48 bytes at `data`: the 32-byte key, the counter 0 (4 zero bytes), the 12-byte nonce; $n < 2^{38} - 64$.
--   - **After:** in the first $n$ bytes at `out`, `chacha20Encrypt key 1 nonce x` (the RFC 8439 decryption), the rest of the output region kept; in the first 16 bytes of `data`, `aeadTag key nonce ad x`, RFC 8439's tag over the AD as it was on entry and the ciphertext (the other 32 bytes unspecified); the AD, when it lies on its own, handed back.
--
--   The kernel computes the tag and does not compare it: its caller does, with `CRYPTO_memcmp`, as `crypto/cipher/internal.h` says (“which the caller must check”).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl (chacha20_poly1305_open)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2 :
    internalOk "chacha20_poly1305_open" (fun _ _ => kernelOpenSpec (fr "chacha20_poly1305_open")) := by
  sorry
