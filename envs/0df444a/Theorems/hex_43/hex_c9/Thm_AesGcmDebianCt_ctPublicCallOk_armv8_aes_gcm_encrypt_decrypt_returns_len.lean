-- Prove2me | Theorems.hex_43.hex_c9.Thm_AesGcmDebianCt_ctPublicCallOk_armv8_aes_gcm_encrypt_decrypt_returns_len
-- name    : AesGcmDebianCt.ctPublicCallOk_armv8_aes_gcm_encrypt_decrypt_returns_len
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T01:18:30.795683+00:00
-- url     : https://prove2.me/theorems/43c95476-35e1-4049-a7d1-bc6ff972f4ed
-- title:
--   armv8_aes_gcm_encrypt and _decrypt are constant-time at a call and return len rounded down to a multiple of 16 (Debian's OpenSSL, AArch64)
-- statement:
--   The exported C functions `armv8_aes_gcm_encrypt(in, out, len, key, ivec, Xi)` and `armv8_aes_gcm_decrypt` (`x0`–`x5`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified) are constant-time at a call, and in each run return `len` with its low four bits cleared: for each of the two functions, `ctPublicCallOk` with 6 argument registers, the precondition `armv8GcmPre` and public-data relation `armv8GcmPub` (bundle `AesGcmDebianCt_Spec`), and a post-condition that is `armv8GcmPost` (bundle `AesGcmDebianCt_Calls`) together with
--
--   $$x0(f_i) = x2(c_i) \mathbin{\&} \texttt{0xfffffffffffffff0}, \qquad i = 1, 2,$$
--
--   where $c_1, c_2$ are the two entry states and $f_1, f_2$ the two return states. This holds under every placement and hook table with `EnvOk`.
--
--   In detail: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`–`x5`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from a frame of its own and with the library's data objects in their initial state, `armv8GcmPre` for its own ghost value (the bulk input of $16 \lfloor \text{len}/16 \rfloor$ bytes and the output, `Xi` with the hash-key table, the counter block, the key schedule with round count 10, 12 or 14, the readable capability word with `CapOk`, and a 112-byte stack frame), and that the two ghost values agree on the data of `armv8GcmPub`. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent provided they are so from any two return states (`Ret`) that meet the post-condition: the same value in `x0`, in each run the memory of the call given back (`armv8GcmRet`), and in each run `x0` equal to that run's `len` rounded down to a multiple of 16.
--
--   This strengthens the post-condition `armv8GcmPost`, which says of the returned value only that the two runs agree on it. A caller that computes with it needs its value: the provider function `generic_aes_gcm_cipher_update` advances its input and output pointers by it and passes the remaining length to the next call, which must stay within the caller's buffers. In the C source (`cipher_aes_gcm_hw_armv8.inc`) the value is `align_bytes = len - len % 16`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, armv8_aes_gcm_encrypt and armv8_aes_gcm_decrypt of providers/implementations/ciphers/cipher_aes_gcm_hw_armv8.inc, lines 15-76 (OpenSSL 3.5.9), as Debian compiles them in cipher_aes_gcm_hw.o: constant time at a call, returning align_bytes = len - len % 16

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_armv8_aes_gcm_encrypt_decrypt_returns_len :
    ctPublicCallOk "armv8_aes_gcm_encrypt" 6 armv8GcmPre armv8GcmPub
      (fun pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ =>
        armv8GcmPost pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ ∧
          f₁.regs.regs 0#5 = c₁.regs.regs 2#5 &&& 0xfffffffffffffff0#64 ∧
          f₂.regs.regs 0#5 = c₂.regs.regs 2#5 &&& 0xfffffffffffffff0#64) ∧
    ctPublicCallOk "armv8_aes_gcm_decrypt" 6 armv8GcmPre armv8GcmPub
      (fun pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ =>
        armv8GcmPost pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ ∧
          f₁.regs.regs 0#5 = c₁.regs.regs 2#5 &&& 0xfffffffffffffff0#64 ∧
          f₂.regs.regs 0#5 = c₂.regs.regs 2#5 &&& 0xfffffffffffffff0#64) := by
  sorry

end AesGcmDebianCt
