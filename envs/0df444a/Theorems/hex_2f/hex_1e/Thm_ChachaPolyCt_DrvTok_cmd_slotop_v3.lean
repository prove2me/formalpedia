-- Prove2me | Theorems.hex_2f.hex_1e.Thm_ChachaPolyCt_DrvTok_cmd_slotop_v3
-- name    : ChachaPolyCt.DrvTok.cmd_slotop_v3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:24:08.850139+00:00
-- url     : https://prove2.me/theorems/2f1e0487-6a84-5292-ae51-d9f916a6930c
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M17 v3 step — the driver's commands zero:, free:, aead:, getiv:
-- statement:
--   A step of milestone M17 in its third form (`ChachaPolyCt.drvOk_of_families_v3`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: the driver's token is constant time from the first instruction of its commands zero:, free:, aead:, getiv: (`0x1002150` in `main`).
--
--   **Statement.** For every kernel `k` satisfying `KernelOk` and every allocator, error-queue and context representation `HInv`, `EInv`, `CInv` meeting the families' contracts (`HeapOk_v2`, `ErrOk`, `OsslOk`, `CtxOk`, the hypotheses of M17), every environment `env`, driver record `p` and admissible entry pair `s` of `DrvOk_v2` (`TokEntry_v2`: `DrvOk`'s entry pairs with standard input's position at most its length): if the token begins with `zero:` or `free:` or `aead:` or `getiv:`, then take any pair of states at `0x1002150` in the dispatch's invariant (`DAt p s (slot p)`: `main`'s frame and registers as at the token's entry, memory changed only in the scratch stack and the loop-index slot, `x27` the token's address, the runs low-equivalent). From that pair each run continues, in lockstep with constant-time equivalent traces, to the token's stop `TokStop`: the loop head with the next index, `main`'s epilogue, or the end of the process. It reaches `DrvOk_v2`'s post-state (`TokGoal_v2`): the image is loaded, and for one public result the two final states are low-equivalent for `drvSecOut` and each satisfies `TokPost_v2` from its entry state (`TokPost`, and while the process runs, the next standard-input position at most its length). In Lean, `Cmd_v2 k HInv EInv CInv env p s 0x1002150#64 M`, with the definitions of `Def_ChachaPolyCt_DrvTok_v2`.
--
--   M17 v3 follows from the thirteen statements `ChachaPolyCt.DrvTok.cmd_*_v3` and the proof of `main`'s dispatch (the `strncmp`/`strcmp` chain from the loop head to each command's entry, and the malformed-token exit).
--
--   It replaces `ChachaPolyCt.DrvTok.cmd_slotop_v2` (5841afef). The allocator contract that statement assumes (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), main's code for the command(s) zero:, free:, aead:, getiv:, from 0x1002150 (a step of the proof of ChachaPolyCt.drvOk_of_families_v2) (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2

open ChachaPolyCt

namespace ChachaPolyCt.DrvTok

theorem cmd_slotop_v3 :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          Cmd_v2 k HInv EInv CInv env p s 0x1002150#64 (Pre p 5 litZero ∨ Pre p 5 litFree ∨ Pre p 5 litAead ∨ Pre p 6 litGetiv) := by
  sorry

end ChachaPolyCt.DrvTok
