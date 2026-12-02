-- Prove2me | Theorems.hex_1b.hex_ef.Thm_AesGcmDebianAll_internalOk_generic_aes_gcm_cipher_update_of_gcmOk
-- name    : AesGcmDebianAll.internalOk_generic_aes_gcm_cipher_update_of_gcmOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:25:22.227255+00:00
-- url     : https://prove2.me/theorems/1bef2d9c-c24e-57a6-8973-4032a678d0c9
-- title:
--   cipher_aes_gcm_hw.c, generic_aes_gcm_cipher_update — encrypts or decrypts any piece of the message through gcm128 and the bulk kernels, for every representation meeting the gcm128 contracts
-- statement:
--   For every representation `Rep : GcmRep` with `GcmOk Rep` (the `gcm128` milestone), total correctness of the provider's `static` function `generic_aes_gcm_cipher_update(ctx, in, len, out)` (`x0`–`x3`) in Debian's AArch64 object code of OpenSSL's `cipher_aes_gcm_hw.c`, which both provider tables share, under the contract `provUpdateSpec 1952 (provRepOf Rep)`, `internalOk` (bundle `AesGcmDebianAll_Spec`): the function is a symbol of the code block, and on the semantics with CPU features (`Arm64.V2.isa`), for every CPU, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at its address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. `provRepOf Rep cpu` says that for some configuration `cfg` the CPU runs, the engine bytes of `PROV_AES_GCM_CTX` (offset 248, 712 bytes) hold a `GCM128_CONTEXT` represented by `Rep` for `cfg`, with the `AES_KEY` at `ctx + 704` holding the key schedule of the state's key in the format of `cfg`, and a `ctr` pointer (offset 696) to a CTR function the CPU runs for that format (`CtrFnOk`) or, for the C AES code, `NULL`. Ghost $(pm, key, iv, A, ct, io, x, o, cap)$, $C$ = $ct$ or the empty string.
--   - **Before:** the CPU reports FP and Advanced SIMD; the 88 parameter bytes $pm$ owned at `ctx`; the engine representing $\langle key, iv, A, ct \rangle$; `len` bytes $x$ at `in` with `NoSignedWrap in len`, and $o$ at `out` (in place or separate), $|C| + len \le 2^{36} - 32$; the capability word $cap$ readable, with `CapSound cpu cap`; a 1952-byte stack frame.
--   - **After:** `w0` $= 1$; `ctrBytes key iv |C| x` at `out`; $pm$ unchanged; the engine representing $\langle key, iv, A, C \mathbin{+\!\!+} c \rangle$, with $c$ the output when the `enc` bit of $pm$ is set and $x$ otherwise.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw.c lines 61–124 (generic_aes_gcm_cipher_update)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem internalOk_generic_aes_gcm_cipher_update_of_gcmOk (Rep : GcmRep) (h : GcmOk Rep) :
    internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
      (provUpdateSpec 1952 (provRepOf Rep)) := by
  sorry

end AesGcmDebianAll
