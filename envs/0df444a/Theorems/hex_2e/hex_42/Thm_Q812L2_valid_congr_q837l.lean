-- Prove2me | Theorems.hex_2e.hex_42.Thm_Q812L2_valid_congr_q837l
-- name    : Q812L2.valid_congr_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:29:58.17253+00:00
-- url     : https://prove2.me/theorems/2e42c1a9-cafa-52a7-860d-16284ced6f61
-- title:
--   Q812L2.valid_congr_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812L2`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem valid_congr_q837l {m m' : Memory} {base : BitVec 64} {size : Nat} (hp : ∀ a, m'.perm a = m.perm a)
--       (h : ValidMmapAddr m base size) : ValidMmapAddr m' base size
--   ```
--
--   **Used by.** The proofs of `Q812AM3.mRun_q837l`, `Q812AM3.mTailX_q837l`, `Q812AM3.mTail_q837l`, `Q812AM3.slowMX_q837l` and `Q812AM3.slowM_q837l` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

theorem valid_congr_q837l {m m' : Memory} {base : BitVec 64} {size : Nat} (hp : ∀ a, m'.perm a = m.perm a)
    (h : ValidMmapAddr m base size) : ValidMmapAddr m' base size := by
  sorry

end Q812L2
end
