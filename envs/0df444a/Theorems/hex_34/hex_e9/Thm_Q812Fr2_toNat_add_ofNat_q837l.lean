-- Prove2me | Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l
-- name    : Q812Fr2.toNat_add_ofNat_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:29:57.6173+00:00
-- url     : https://prove2.me/theorems/34e90323-fe33-50a3-a44d-e489737edfb9
-- title:
--   Q812Fr2.toNat_add_ofNat_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812Fr2`, with `open ChachaPolyCt Arm64 Mng`):
--
--   ```lean
--   theorem toNat_add_ofNat_q837l (G : BitVec 64) (x : Nat) (h : G.toNat + x < 2 ^ 64) :
--       (G + BitVec.ofNat 64 x).toNat = G.toNat + x
--   ```
--
--   **Used by.** The proofs of `ChachaPolyCt.ml2_allocMetaOk_v4`, `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, `Q812AM3.b1OkX_q837l`, `Q812AM3.b1Ok_q837l`, `Q812AM3.b2OkX_q837l`, `Q812AM3.ctxB_q837l`, `Q812AM3.ctxW_cases_q837l`, `Q812AM3.ctx_rw_q837l`, `Q812AM3.ctx_word_q837l`, `Q812AM3.inR_cases_q837l`, `Q812AM3.inRange_add_q837l`, `Q812AM3.mRun_q837l`, `Q812AM3.mTailX_q837l`, `Q812AM3.mTail_q837l`, `Q812AM3.nimg_page_q837l`, `Q812AM3.pRun_q837l`, `Q812AM3.rM1_u64_q837l`, `Q812AM3.rM1_wrote_q837l`, `Q812AM3.slowK_of_q837l`, `Q812AM3.slowMX_q837l`, `Q812AM3.slowM_q837l`, `Q812AM3.slowTail_q837l`, `Q812NF.nf_of_obl_q837l` and `Q812NF.nz6_all_q837l` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

section

open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

theorem toNat_add_ofNat_q837l (G : BitVec 64) (x : Nat) (h : G.toNat + x < 2 ^ 64) :
    (G + BitVec.ofNat 64 x).toNat = G.toNat + x := by
  sorry

end Q812Fr2
end
