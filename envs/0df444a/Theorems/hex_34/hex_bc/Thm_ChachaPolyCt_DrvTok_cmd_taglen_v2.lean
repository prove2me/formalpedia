-- Prove2me | Theorems.hex_34.hex_bc.Thm_ChachaPolyCt_DrvTok_cmd_taglen_v2
-- name    : ChachaPolyCt.DrvTok.cmd_taglen_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T21:03:20.598422+00:00
-- url     : https://prove2.me/theorems/34bc2d10-eb43-59c7-b029-9a0ac62e57ba
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M17 v2 step — the driver's command taglen:
-- statement:
--   A step of milestone M17 in its second form (`ChachaPolyCt.drvOk_of_families_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: the driver's token is constant time from the first instruction of its command taglen: (`0x1002318` in `main`).
--
--   **Statement.** For every kernel `k` satisfying `KernelOk` and every allocator, error-queue and context representation `HInv`, `EInv`, `CInv` meeting the families' contracts (`HeapOk`, `ErrOk`, `OsslOk`, `CtxOk`, the hypotheses of M17), every environment `env`, driver record `p` and admissible entry pair `s` of `DrvOk_v2` (`TokEntry_v2`: `DrvOk`'s entry pairs with standard input's position at most its length): if the token begins with `taglen:`, then take any pair of states at `0x1002318` in the dispatch's invariant (`DAt p s (slot p)`: `main`'s frame and registers as at the token's entry, memory changed only in the scratch stack and the loop-index slot, `x27` the token's address, the runs low-equivalent). Here the pair also holds the loop index `i` in `main`'s slot at `sp + 0x70` (`CmdS_v2`), which the dispatch stores before testing this command. From that pair each run continues, in lockstep with constant-time equivalent traces, to the token's stop `TokStop`: the loop head with the next index, `main`'s epilogue, or the end of the process. It reaches `DrvOk_v2`'s post-state (`TokGoal_v2`): the image is loaded, and for one public result the two final states are low-equivalent for `drvSecOut` and each satisfies `TokPost_v2` from its entry state (`TokPost`, and while the process runs, the next standard-input position at most its length). In Lean, `CmdS_v2 k HInv EInv CInv env p s 0x1002318#64 M`, with the definitions of `Def_ChachaPolyCt_DrvTok_v2`.
--
--   M17 v2 follows from the thirteen statements `ChachaPolyCt.DrvTok.cmd_*_v2` and the proof of `main`'s dispatch (the `strncmp`/`strcmp` chain from the loop head to each command's entry, and the malformed-token exit).
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), main's code for the command(s) taglen:, from 0x1002318 (a step of the proof of ChachaPolyCt.drvOk_of_families_v2)

import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2

open ChachaPolyCt

namespace ChachaPolyCt.DrvTok

theorem cmd_taglen_v2 :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          CmdS_v2 k HInv EInv CInv env p s 0x1002318#64 (Pre p 7 litTaglen) := by
  sorry

end ChachaPolyCt.DrvTok
