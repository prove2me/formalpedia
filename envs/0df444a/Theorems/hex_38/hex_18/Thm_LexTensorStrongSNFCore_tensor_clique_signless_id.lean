-- Prove2me | Theorems.hex_38.hex_18.Thm_LexTensorStrongSNFCore_tensor_clique_signless_id
-- name    : LexTensorStrongSNFCore.tensor_clique_signless_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:58:36.383227+00:00
-- url     : https://prove2.me/theorems/38185fc0-d7e1-50e3-a951-63702d3d0e7f
-- title:
--   Tensor clique signless id: Tensor-clique signless-Laplacian top-left collapse (X = (m-1)*d - a, Y = a):
-- statement:
--   Tensor-clique signless-Laplacian top-left collapse (X = (m-1)*d - a, Y = a):
--       ((m - 1) * d - a) + m * a = (m - 1) * (d + a).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.tensor_clique_signless_id` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L88-L93

theorem LexTensorStrongSNFCore.tensor_clique_signless_id (d a m : Int) :
    ((m - 1) * d - a) + m * a = (m - 1) * (d + a) := by sorry
