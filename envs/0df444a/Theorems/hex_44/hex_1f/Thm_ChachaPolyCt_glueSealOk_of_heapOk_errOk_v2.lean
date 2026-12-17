-- Prove2me | Theorems.hex_44.hex_1f.Thm_ChachaPolyCt_glueSealOk_of_heapOk_errOk_v2
-- name    : ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:23:49.186333+00:00
-- url     : https://prove2.me/theorems/441fb8f3-931a-5890-af49-2a49b8e3719d
-- title:
--   e_chacha20poly1305.cc, the seal methods — run in constant time and report success as the length checks decide
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and all representations `HInv`, `EInv` with `HeapOk_v2 (kernelProgram k) HInv` and `ErrOk (kernelProgram k) HInv EInv`, `GlueSealOk (kernelProgram k) HInv EInv` (bundle `ChachaPolyCt_Glue`): `aead_chacha20_poly1305_sealv` and `aead_xchacha20_poly1305_sealv` meet constant-time contracts (`CtCallOut`) with the public API's precondition and postcondition (`ApiPre`, `ApiPost`, bundle `ChachaPolyCt_Ctx`) and `GluePre`: the context object in a live block, its tag-length byte the public `tagLen ≤ 16`, the argument arrays holding the iovecs and AD chunks, each list of lengths summing to at most `SIZE_MAX`.
--
--   Each returns 1 exactly when `glueSealOk` holds (the tag buffer holds `tagLen` bytes, the nonce has the AEAD's length, 12 or 24, and the input is below $2^{38} - 64$ bytes), and then stores `tagLen` in `*out_tag_len`; the context object is unchanged. The contract is relational for the ciphertext and tag: it states nothing about their values, which are secret afterwards.
--
--   Each call is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call the function.
--
--   It replaces `ChachaPolyCt.glueSealOk_of_heapOk_errOk` (2d041dc2). The allocator contract that statement assumes (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc (chacha20_poly1305_sealv and the seal methods of both AEADs) (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue

open ChachaPolyCt

theorem ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2 :
    ∀ k, KernelOk k → ∀ HInv EInv, HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
      GlueSealOk (kernelProgram k) HInv EInv := by
  sorry
