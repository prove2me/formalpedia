-- Prove2me | Theorems.hex_15.hex_9d.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_hchacha20_v2
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_hchacha20_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:22:46.150285+00:00
-- url     : https://prove2.me/theorems/159d9ea7-7815-5a77-815d-69f6fb3f41ec
-- title:
--   chacha.cc, CRYPTO_hchacha20 — the HChaCha20 function of draft-irtf-cfrg-xchacha-03
-- statement:
--   Total correctness of `bssl::CRYPTO_hchacha20(out, key, nonce)` (`x0`–`x2`; symbol `hchachaSym`) under `internalOkAll` with `hchachaSpec` and a stack frame of 48 bytes (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched.
--   - **Before:** 32 owned bytes at `out`; the 32-byte key at `key` and the 16-byte nonce at `nonce`, each owned or read-only.
--   - **After:** at `out`, `hchacha20 key nonce` (draft-irtf-cfrg-xchacha-03, §2.2); the key and nonce handed back.
--
--   The contract asks the three buffers to be separate: `out` may not overlap the key or the nonce (its only callers pass a fresh stack buffer).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/chacha.cc (CRYPTO_hchacha20)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOkAll_CRYPTO_hchacha20_v2 :
    internalOkAll hchachaSym (fun _ _ => hchachaSpec (fr "CRYPTO_hchacha20")) := by
  sorry
