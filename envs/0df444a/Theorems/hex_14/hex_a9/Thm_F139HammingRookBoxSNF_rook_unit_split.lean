-- Prove2me | Theorems.hex_14.hex_a9.Thm_F139HammingRookBoxSNF_rook_unit_split
-- name    : F139HammingRookBoxSNF.rook_unit_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:33:28.215131+00:00
-- url     : https://prove2.me/theorems/14a9e7c1-85f4-5b81-84fc-f307530d491c
-- title:
--   Rook unit split: 5. Rook's graph L vs D exponent count match on unit factors: (m+n-2) = (m-1) + (n-1)
-- statement:
--   5. Rook's graph L vs D exponent count match on unit factors: (m+n-2) = (m-1) + (n-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F139HammingRookBoxSNF.rook_unit_split` from `src/lean/HammingRookBoxSNFCore.lean` (`ARR-2026-31AW0JXA6X97CV7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Rook's Graphs, Arbitrary-Dimensional Box Distance Tensors, and Hamming Graphs", AIRR.SCIENCE record ARR-2026-31AW0JXA6X97CV7E, https://airr.science/papers/ARR-2026-31AW0JXA6X97CV7E/ — src/lean/HammingRookBoxSNFCore.lean#L42-L45

theorem F139HammingRookBoxSNF.rook_unit_split (m n : Int) :
    (m - 1) + (n - 1) = m + n - 2 := by sorry
