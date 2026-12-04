-- Prove2me | Theorems.hex_08.hex_ab.Thm_ChachaPolyBoringssl_internalOk_chacha20_poly1305_openv_detached_v2
-- name    : ChachaPolyBoringssl.internalOk_chacha20_poly1305_openv_detached_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:26:08.907291+00:00
-- url     : https://prove2.me/theorems/08abbf9a-d2f8-4453-8321-fcbcba23c0b2
-- title:
--   e_chacha20poly1305.cc, chacha20_poly1305_openv_detached — RFC 8439 decryption over iovecs, accepted exactly when the tag matches
-- statement:
--   Total correctness of the static C function `chacha20_poly1305_openv_detached(key, iovecs, nonce, in_tag, aadvecs, tag_len)` of `e_chacha20poly1305.cc` (symbol `glueOpenvSym`), not exported, under `internalOk` with `gOpenvSpec`, the library-state representation `repC` and a stack frame of 5,264 bytes (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition with every byte it owns or reads below $2^{48}$, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched, or, when the call fails (`gOpenvFails`: `openErrChacha` names an error or the tag does not match) on a thread that has no error state yet, the process ends for lack of memory. Each `Span` is a pointer and a length: `key` in `x0`, `iovecs` in `x1`, `x2`, `nonce` in `x3`, `x4`, `in_tag` in `x5`, `x6`, and three words on the stack at `sp`: the AAD array's address, its count, and `tag_len`. Ghost: the key, the tag length $tl$, the iovecs, the AAD chunks, the nonce, the received tag $t$, the error state $q$ (`ErrQ`: `none` while the thread has none, else `some` of its queue), which buffers are read-only, and where the nonce and each AAD chunk lie (`ArgAt`).
--   - **Before:** the 32-byte key at `key`; the iovec array at `x1` holding `{out, in, len}` for each of the `x2` iovecs, each with `len` input bytes and `len` output bytes, in place or in separate buffers (the input owned or read-only); the AAD array holding `{in, len}` for each AAD chunk; `x4` nonce bytes at `x3`; `x6` $= |t|$ bytes $t$ at `x5`; $1 \le tl \le 16$; `libState repC env q`. Every buffer other than the outputs is owned or read-only, except that, when there are one iovec and one AAD chunk (`VecG.InsideShape`), the AAD chunk and the nonce may instead lie inside the iovec's output (`inside`: the entry memory holds them there, `ReadInside`); all the owned and read-only regions are disjoint, except an iovec's input and output when in place.
--   - **After:** with $ct$ = `inputs` (the ciphertext, the inputs concatenated), $pt$ = `chacha20Encrypt key 1 nonce ct` and $tag$ = `aeadTag key nonce (aadOf as) ct`: $pt$ in the outputs cut like the inputs (`cutLike`), and `w0` $= 1$ with the error state still $q$ when the first $tl$ bytes of $tag$ equal $t$ (the nonce and the AAD those on entry).
--   - **Fails** (`openErrChacha`, in this order, before decrypting): a nonce of other than 12 bytes: `CIPHER_R_UNSUPPORTED_NONCE_SIZE`; $|t| \ne tl$: `CIPHER_R_BAD_DECRYPT`; $|ct| \ge 2^{38} - 64$: `CIPHER_R_TOO_LARGE`; then `w0` $= 0$, the outputs unchanged, the code $c$ pushed (`libPushed repC env q c`). After decrypting, a tag mismatch: `w0` $= 0$, `CIPHER_R_BAD_DECRYPT` pushed, and $pt$ left in the outputs.
--   - In every case the key, both arrays, the stack words, $t$, and the AAD chunks and nonce lying on their own are handed back.
--
--   On a wrong tag the function leaves the decryption in the outputs, as the C code does; the public `EVP_AEAD_CTX_openv_detached` then zeroes them. The contract does not depend on the path taken (the assembly kernel for at most one iovec and one AAD chunk, the C path otherwise). The input lengths and the AAD chunk lengths each add up to less than $2^{64}$ (`VecG.Sized`), which the public callers check first. The C function checks neither $tl$ nor aliasing; the contract requires $1 \le tl \le 16$ and disjoint buffers as preconditions, except that, for one iovec and one AAD chunk, the shape `EVP_AEAD_CTX_open` passes, the nonce and the AAD may lie inside the iovec's output.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc (chacha20_poly1305_openv_detached)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOk_chacha20_poly1305_openv_detached_v2 :
    internalOk glueOpenvSym (gOpenvSpec (fr "chacha20_poly1305_openv_detached") repC) := by
  sorry
