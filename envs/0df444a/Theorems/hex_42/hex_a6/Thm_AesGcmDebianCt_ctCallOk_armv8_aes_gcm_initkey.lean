-- Prove2me | Theorems.hex_42.hex_a6.Thm_AesGcmDebianCt_ctCallOk_armv8_aes_gcm_initkey
-- name    : AesGcmDebianCt.ctCallOk_armv8_aes_gcm_initkey
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T09:08:10.131424+00:00
-- url     : https://prove2.me/theorems/42a68821-3342-5547-9d09-5ec05963adb6
-- title:
--   armv8_aes_gcm_initkey is constant-time at a call (Debian's OpenSSL, AArch64)
-- statement:
--   The local function `armv8_aes_gcm_initkey(ctx, key, keylen)` of Debian's AArch64 `cipher_aes_gcm_hw.o` (OpenSSL 3.5.9), in the library `opensslDebianAesGcmCtLib`, meets the relational call contract `ctCallOk` with 3 argument registers, precondition `provInitkeyPre`, public relation `provInitkeyPub` and post-condition `provInitkeyPost` (bundles `AesGcmDebianCt_Calls` and `AesGcmDebianCt_Spec`). This is exactly the second conjunct of the goal `AesGcmDebianCt.ctOk_armv8_aes_gcm_provider_table_v2`, published on its own so that the goal's proof can be split.
--
--   `ctCallOk`: the name is a symbol of the library, and under every placement and hook table with `EnvOk`, take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same first 3 argument registers; every other register, the vector registers and the flags may differ. If the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, the precondition for its own ghost value, and the two ghost values are related by the public relation, then the two runs, followed past the return into whatever code runs next, are observationally equivalent, provided they are so from any two return states (at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet the post-condition.
--
--   Precondition: the 88 parameter bytes and the 712 engine bytes at `ctx + 248` with any contents, the 16, 24 or 32 key bytes at a nonzero `key` (`keylen` their number), `ctx + 704` nonzero, the capability word readable with `CapOk`, a 4176-byte frame. Public: whether the key is read-only, the capability word and its GOT target. Post: the same `x0` in the two runs; 88 parameter bytes with the `enc` bit and `taglen` as at entry, the engine (`provEng`) with the same public engine bytes (`engPubBytes`) in the two runs, the key bytes and the capability word unchanged, the frame.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw_armv8.inc (armv8_aes_gcm_initkey), a conjunct of AesGcmDebianCt.ctOk_armv8_aes_gcm_provider_table_v2

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

open Arm64 Arm64.Obj

theorem ctCallOk_armv8_aes_gcm_initkey :
    ctCallOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" 3 provInitkeyPre
      provInitkeyPub provInitkeyPost := by
  sorry

end AesGcmDebianCt
