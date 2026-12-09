-- Prove2me | Theorems.hex_1a.hex_bd.Thm_SignedSimplicialBrouwer_cone_brouwer_k2
-- name    : SignedSimplicialBrouwer.cone_brouwer_k2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:53:21.7931+00:00
-- url     : https://prove2.me/theorems/1abd5959-f856-5c9c-8c18-cdaadaca598b
-- title:
--   Cone brouwer k2: Exact k = 2 cone-Brouwer benchmark: 2*(2*r + 1) = 2*(2 + 2*r - 1)
-- statement:
--   Exact k = 2 cone-Brouwer benchmark: 2*(2*r + 1) = 2*(2 + 2*r - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.cone_brouwer_k2` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L23-L26

theorem SignedSimplicialBrouwer.cone_brouwer_k2 (r : Int) :
    2 * (2 + 2 * r - 1) = 2 * (2 * r + 1) := by sorry
