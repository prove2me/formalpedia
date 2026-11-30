-- Prove2me | Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
-- name    : UserSpace.range_of_owns
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T10:20:39.852194+00:00
-- url     : https://prove2.me/theorems/022273bf-af19-4a29-bc74-199f896d0f4b
-- title:
--   A buffer owned under UserSpace.HeapOk ends at or below 2^48, without wrapping
-- statement:
--   Let $h$ be a partial heap of the separation logic with `UserSpace.HeapOk h`: every byte it owns or whose mapping it reserves is below $2^{48}$. If $h$ owns each of the $n$ bytes at $b + i$ for $i < n$, with $n > 0$ and the sum taken modulo $2^{64}$ as `Arm64.InRegion` takes it, then `UserSpace.Range b n` holds: $b + n \le 2^{48}$ as natural numbers. So the bytes neither wrap past $2^{64}$ nor cross $2^{63}$. Here "owns" means `h.phys (b + i)` is some cell, of any kind.
--
--   The hypothesis $n > 0$ is needed: an empty buffer owns no byte, so its address is unconstrained. Contracts stated with `UserSpace.Spec.within` use this theorem to derive each buffer's bound from the precondition's heap.
-- source:
--   Google DeepMind, code-verification (arm64-semantics), Apache License 2.0, commit 8c8d371f1962ac73435c8eb148678991f5c3470d, companion of the UserSpace_Addr bundle (ours, not DeepMind's): a buffer owned by a heap satisfying UserSpace.HeapOk ends at or below 2^48

import Definitions.hex_41.hex_0f.Def_UserSpace_Addr

open Arm64

namespace UserSpace

theorem range_of_owns {h : Heap} {base : BitVec 64} {len : Nat} (hu : HeapOk h) (hlen : 0 < len)
    (hown : ∀ i < len, (h.phys (base + BitVec.ofNat 64 i)).isSome = true) : Range base len := by
  sorry

end UserSpace
