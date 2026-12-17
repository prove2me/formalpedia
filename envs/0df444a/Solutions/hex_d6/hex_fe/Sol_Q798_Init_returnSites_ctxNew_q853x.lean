-- Prove2me | solution 1 for Q798.Init.returnSites_ctxNew_q853x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:07:17.91723+00:00
-- url     : https://prove2.me/submissions/21112788-523c-40ea-9647-fde1de479316

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q853X.Q798.NewBase
/-!
# q798 `new` (`EVP_AEAD_CTX_new`): the plan and the shared pieces

Frame `B = sp - 64`: `[B]` x29, `[B+8]` x30, `[B+16]` x23, `[B+32]` x22, `[B+40]` x21,
`[B+48]` x20, `[B+56]` x19; then `x22 = aead`, `x21 = key`, `x20 = key_len`, `x19 = tag_len`.

1. `NewPro`: the prologue, `OPENSSL_malloc(576)` (`OsslOk.malloc`: a fresh block `(u - 8, 584)`,
   never null, so `cbz x0` falls through), `memset(u, 0, 576)` (`MemOk.memset`), `x23 = u`:
   the states `NewMid` at 0x10051b4.
2. From `NewMid`, `ldr x8, [x22, #8]` is the method (non-null), `ldrb w9, [x22]` is 32:
   - `key_len ≠ 32`: `ERR_put_error(30, 0, 120, ..., 87)` (`NewA`);
   - else `ctx->aead = aead`, `blr x8`: the method (`reach_meth`, `MethB`/`MethC`) on the
     parameter `newP p u 4` (`ApiPre` of `methShape` at the call), then `cbz w0`;
   - failure (`NewTail`): `str xzr, [u]`, `OPENSSL_free(u)` (`OsslOk.free`, the block's index
     `L.length`), `x0 = 0`;
   - the epilogue restores the frame (`NewEpi`) and `NewFin` assembles `ApiPost` with the
     credits: success keeps the block (`K = [(u - 8, 584)]`), failure refunds it.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

theorem returnSites_ctxNew_q853x_oai : returnSites ctxNewAddr = [0x1001bcc#64] := by decide +kernel

end Q798.Init
end

theorem solution : type_of% @Q798.Init.returnSites_ctxNew_q853x_oai := @Q798.Init.returnSites_ctxNew_q853x_oai
