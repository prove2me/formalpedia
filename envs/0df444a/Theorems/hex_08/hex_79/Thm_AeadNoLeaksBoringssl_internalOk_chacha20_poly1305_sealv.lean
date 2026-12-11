-- Prove2me | Theorems.hex_08.hex_79.Thm_AeadNoLeaksBoringssl_internalOk_chacha20_poly1305_sealv
-- name    : AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_sealv
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-10T17:34:01.087778+00:00
-- url     : https://prove2.me/theorems/0879da54-21d5-5998-bb82-f3ad76b9a311
-- title:
--   e_chacha20poly1305.cc, chacha20_poly1305_sealv — writes only the outputs, the tag and the tag length
-- statement:
--   `internalOk glueSealvSym (glueSealvSpec (fr "chacha20_poly1305_sealv") repC)`, in the mission's judgment (`internalOk`, bundle `AeadNoLeaksBoringssl_Spec`: for every CPU, environment and hooks with `EnvOk`, at any address).
--
--   Entered with the 32-byte key, the iovecs, the AAD chunks, the tag buffer, the 8-byte tag-length cell, the nonce, a tag length between 1 and 16 and the library state `repC` with blocks `o`, the function returns with every output and the tag written, the tag length written, everything else given back unchanged and the library's blocks grown at most by the error state. For one AAD chunk, the nonce and the AAD may lie inside the first iovec's output, extended over the tag buffer when it follows (`VecG.sealRegions`). Or the process ends for lack of memory, only when there is no room for creating what the error state lacks.
--
--   Like the public contracts of the mission it states only which memory the call may write, which library blocks it may create and how the allocator log replays (`libAfter … .grow`: at most the thread-local array and the error state); no ciphertext, plaintext, tag or return value is stated (those are stated by the ChaCha20-Poly1305 mission, whose contracts of the same functions these are weaker than by design).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc: chacha20_poly1305_sealv

import Definitions.hex_c4.hex_7c.Def_AeadNoLeaksBoringssl_Leaves

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (glueSealvSym)

theorem AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_sealv :
    internalOk glueSealvSym (glueSealvSpec (fr "chacha20_poly1305_sealv") repC) := by
  sorry
