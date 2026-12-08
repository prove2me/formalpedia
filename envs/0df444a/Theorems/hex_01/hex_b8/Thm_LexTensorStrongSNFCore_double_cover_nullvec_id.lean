-- Prove2me | Theorems.hex_01.hex_b8.Thm_LexTensorStrongSNFCore_double_cover_nullvec_id
-- name    : LexTensorStrongSNFCore.double_cover_nullvec_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:58:42.023911+00:00
-- url     : https://prove2.me/theorems/01b83f69-48f9-59c6-b975-06532d03ac7f
-- title:
--   Double cover nullvec id: Bipartite double cover primitive right-nullvector check (Corollary 4.2):
-- statement:
--   Bipartite double cover primitive right-nullvector check (Corollary 4.2):
--       on the 1-vector (where A*1 = d*1, Q*1 = 2*d*1), (-A)*(2*1) + Q*1 = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.double_cover_nullvec_id` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L95-L100

theorem LexTensorStrongSNFCore.double_cover_nullvec_id (d : Int) :
    (-d) * 2 + (d + d) * 1 = 0 := by sorry
