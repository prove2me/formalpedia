-- Prove2me | Theorems.hex_2d.hex_71.Thm_AesGcmDebian_exists_gcmOk
-- name    : AesGcmDebian.exists_gcmOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T19:39:20.490428+00:00
-- url     : https://prove2.me/theorems/2d7120bd-02da-5426-8afc-1bbbb4e25e9e
-- title:
--   gcm128.c, the CRYPTO_gcm128 streaming API — init, setiv, aad, encrypt, decrypt and their ctr32 forms, finish and tag compute SP 800-38D's GCM over one representation of the context
-- statement:
--   There is a representation `Rep : GcmRep` of `GCM128_CONTEXT` with `GcmOk Rep` (bundle `AesGcmDebian_Spec`): `MresOk Rep`, `ViewStep Rep`, and the total correctness, under sixteen contracts, each `publicOk` for every placement `pl` of `opensslDebianAesGcmLib` and every hook table with `EnvOk`, of nine exported functions of Debian's AArch64 object code of OpenSSL's `gcm128.c`, called with the ARMv8 routines. States are `GcmAbs` values $\langle key, iv, A, ct \rangle$: the AES key, the IV (`none` before `setiv`), the AAD absorbed, and the ciphertext absorbed (`none` until the first encryption or decryption call); $C$ is $ct$ or the empty string. "The context represents $st$" means some 448 bytes at `ctx`, with the `AES_KEY` at `kp`, satisfy `Rep pl ctx kp · st`. Each function returns with the stack pointer and the callee-saved registers restored and the frame untouched; inputs may be owned or read-only, except `_finish`'s tag, which must be writable (see the Formalization note).
--   - `CRYPTO_gcm128_init(ctx, key, block)`, `gcmInitSpec`: from 448 owned bytes, an `AES_KEY` of `key`, `block` $=$ `aes_v8_encrypt`, the capability word with `CapOk` and a 4144-byte frame, the context represents $\langle key, -, [\,], - \rangle$ (`GcmAbs.keyed key`).
--   - `_setiv(ctx, iv, len)`, `gcmSetivSpec`: from any represented state, the key schedule of its key at `kp` (`KeySchedOk`), and `len` bytes $iv$ with $8\,len < 2^{64}$ (80-byte frame), it represents $\langle key, iv, [\,], - \rangle$.
--   - `_aad(ctx, aad, len)`, `gcmAadSpec`: from $\langle key, iv, A, - \rangle$ (no ciphertext yet) and bytes $a$ with $|A| + |a| \le 2^{61}$ (64-byte frame), it returns 0 and represents $\langle key, iv, A \mathbin{+\!\!+} a, - \rangle$.
--   - `_encrypt`, `_decrypt(ctx, in, out, len)` and `_encrypt_ctr32`, `_decrypt_ctr32(ctx, in, out, len, stream)`, `gcmCryptSpec` (frames 176, 144, 304, 304; `stream` one of `aes_v8_ctr32_encrypt_blocks` and its `_unroll12_eor3` form): from $\langle key, iv, A, ct \rangle$ with the key schedule of $key$ at `kp`, `len` bytes $x$ at `in` (in place or separate) and $|C| + len \le 2^{36} - 32$, it returns 0, writes $y$ = `ctrBytes key iv |C| x` (the key stream $\mathrm{GCTR}_K(\mathrm{inc}_{32}(J_0), \cdot)$ at message offset $|C|$, XORed with $x$) to `out`, and represents $\langle key, iv, A, C \mathbin{+\!\!+} c \rangle$ with $c = y$ when encrypting and $c = x$ when decrypting; when $|C \mathbin{+\!\!+} c|$ is a multiple of 16 the bytes also satisfy `GcmView`.
--   - `_finish(ctx, tag, len)`, `gcmFinishSpec`: with $len \le 16$ owned bytes $t$ at a nonzero `tag` (4176-byte frame), it returns 0 in `w0` exactly when $t$ is the first $len$ bytes of `tagBlock key iv A C` ($\mathrm{GCTR}_K(J_0, S)$ of SP 800-38D), and represents `GcmAbs.keyed key`.
--   - `_tag(ctx, tag, len)`, `gcmTagSpec`: it writes the first $\min(len, 16)$ bytes of `tagBlock key iv A C` to `tag` (4224-byte frame) and represents `GcmAbs.keyed key`.
--   - The refusals, each returning with the frame untouched: `_aad` on a context whose ciphertext is nonempty returns $-2$ (`gcmAadLateSpec`), and on a context with an IV and no ciphertext yet and $|A| + len > 2^{61}$ returns $-1$ (`gcmAadLongSpec`), both leaving the 448 context bytes unchanged; each of the four encryption and decryption calls on a context with an IV and $|C| + len > 2^{36} - 32$ returns $-1$, context bytes unchanged, reading neither buffer (`gcmCryptLongSpec`); `_finish` with a null `tag` or $len > 16$ returns $-1$ without reading a tag, and the context represents `GcmAbs.keyed key` (`gcmFinishBadSpec`).
--   - `MresOk Rep`: in every represented state with an IV, the field `mres` (offset 376) is congruent to $|C|$ modulo 16. `ViewStep Rep`: a represented context in `GcmView` (which includes $|C|$ a multiple of 16) stays represented, for a longer message also a multiple of 16 bytes, when only `Yi`, the message length and `Xi` change to the `GcmView` of that message.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), include/openssl/modes.h lines 117–136 and crypto/modes/gcm128.c (CRYPTO_gcm128_init, _setiv, _aad, _encrypt, _decrypt, _encrypt_ctr32, _decrypt_ctr32, _finish, _tag)

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem exists_gcmOk : ∃ Rep : GcmRep, GcmOk Rep := by
  sorry

end AesGcmDebian
