-- Prove2me | Theorems.hex_3e.hex_b3.Thm_ChachaPolyCt_kernelSealOk
-- name    : ChachaPolyCt.kernelSealOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:33:11.448858+00:00
-- url     : https://prove2.me/theorems/3eb3f3a8-5e37-5311-85d6-31d62678ffa2
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_seal — the seal kernel runs in constant time
-- statement:
--   For every deterministic kernel `k` (`KernelOk`), `KernelSealOk (kernelProgram k)` (bundle `ChachaPolyCt_Leaf`): `chacha20_poly1305_seal(out, in, n, ad, ad_len, data)`, with the six arguments and the return address public (and a return site of the call: one of `returnSites`, with `sp` 16-byte aligned), in place or on disjoint buffers, the 64-byte data block (key, a zero 32-bit counter, the nonce, and at offsets 48 and 56 the public address and length of an extra ciphertext, which the kernel only absorbs into the tag) disjoint from every other buffer, less than $2^{38} - 64$ bytes of input and extra ciphertext together and less than $2^{63}$ bytes of additional data: returns under AAPCS64 with memory changed only in the output, the data block and the stack it uses, and two runs that agree outside secret places have constant-time equivalent traces. The contract is relational only: no public value depends on a ciphertext, so it states nothing about the output's value.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl (chacha20_poly1305_seal)

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

open ChachaPolyCt

theorem ChachaPolyCt.kernelSealOk :
    ∀ k, KernelOk k → KernelSealOk (kernelProgram k) := by
  sorry
