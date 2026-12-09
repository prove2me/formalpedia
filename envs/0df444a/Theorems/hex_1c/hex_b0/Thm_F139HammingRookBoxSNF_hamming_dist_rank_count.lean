-- Prove2me | Theorems.hex_1c.hex_b0.Thm_F139HammingRookBoxSNF_hamming_dist_rank_count
-- name    : F139HammingRookBoxSNF.hamming_dist_rank_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:33:46.775244+00:00
-- url     : https://prove2.me/theorems/1cb02d3c-2936-56bb-9219-a751e1ac82e7
-- title:
--   Hamming dist rank count: 8. Hamming H(d, q) distance factor-count balance: (d(q-1)-(d-2)) + (d-2) + 1 = d(q-1) + 1
-- statement:
--   8. Hamming H(d, q) distance factor-count balance: (d(q-1)-(d-2)) + (d-2) + 1 = d(q-1) + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F139HammingRookBoxSNF.hamming_dist_rank_count` from `src/lean/HammingRookBoxSNFCore.lean` (`ARR-2026-31AW0JXA6X97CV7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Rook's Graphs, Arbitrary-Dimensional Box Distance Tensors, and Hamming Graphs", AIRR.SCIENCE record ARR-2026-31AW0JXA6X97CV7E, https://airr.science/papers/ARR-2026-31AW0JXA6X97CV7E/ — src/lean/HammingRookBoxSNFCore.lean#L67-L70

theorem F139HammingRookBoxSNF.hamming_dist_rank_count (d q : Int) :
    (d * (q - 1) - (d - 2)) + (d - 2) + 1 = d * (q - 1) + 1 := by sorry
