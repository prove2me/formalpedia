-- Prove2me | Theorems.hex_07.hex_3a.Thm_Q798_Init_returnSites_ctxNew_q806x
-- name    : Q798.Init.returnSites_ctxNew_q806x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:34:31.772524+00:00
-- url     : https://prove2.me/theorems/073a990f-7ae1-5313-9819-92e35fcab906
-- title:
--   Q798.Init.returnSites_ctxNew_q806x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.Init`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem returnSites_ctxNew_q806x : returnSites ctxNewAddr = [0x1001bcc#64]
--   ```
--
--   **Used by.** The proofs of `Q798.Init.ctx_new_q806x` and `Q798.Init.new_pro_q806x` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

theorem returnSites_ctxNew_q806x : returnSites ctxNewAddr = [0x1001bcc#64] := by
  sorry

end Q798.Init
end
