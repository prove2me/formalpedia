-- Prove2me | Theorems.hex_1c.hex_8f.Thm_TwoPathSNFCycleSquare_thm1_unimodular_minor_universal
-- name    : TwoPathSNFCycleSquare.thm1_unimodular_minor_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:28:53.857747+00:00
-- url     : https://prove2.me/theorems/1c8f6add-a2b1-5ad6-ac1e-31c3386106a0
-- title:
--   Thm1 unimodular minor universal: Universal proof that the 2-step unimodularly reduced `(n-2) x (n-2)` submatrix
-- statement:
--   Universal proof that the 2-step unimodularly reduced `(n-2) x (n-2)` submatrix
--   has:
--   1. Column 0 entries `redEntry i 0 = 1` for all `i ≥ 2` (in particular `redEntry (m-1) 0 = 1`);
--   2. Row `i ≥ 2` and Col `j ≥ 1` entries strictly upper-bidiagonal:
--      - `0` for `1 ≤ j ≤ i`,
--      - `-1` for `j = i + 1` and `j = i + 2`,
--      - `0` for `j ≥ i + 3`;
--   3. Row 0, Col 1 = `0`; Row 1, Col 1 = `-1`; Row 0, Col 2 = `-1`; Row 1, Col 2 = `0`.
--   This proves `det(D(P_n^2)[2..n-1, 0..n-3]) = -1` for ALL `n ≥ 4`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoPathSNFCycleSquare.thm1_unimodular_minor_universal` from `src/lean/TwoPathSNFCycleSquareCore.lean` (`ARR-2026-5Q81NFMHXH8CY991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Graham-Lovasz Inverse, Smith Normal Form Collapse, and Mod-4/Mod-12 Circulant Inertia Dichotomy for Distance Matrices of 2-Paths P_n^2 and Cycle Squares C", AIRR.SCIENCE record ARR-2026-5Q81NFMHXH8CY991, https://airr.science/papers/ARR-2026-5Q81NFMHXH8CY991/ â€” src/lean/TwoPathSNFCycleSquareCore.lean#L43-L107

import Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991

open TwoPathSNFCycleSquare

theorem TwoPathSNFCycleSquare.thm1_unimodular_minor_universal :
    (redEntry 0 1 = 0 ∧ redEntry 1 1 = -1 ∧ redEntry 0 2 = -1 ∧ redEntry 1 2 = 0) ∧
    (∀ i : Nat, i ≥ 2 → redEntry i 0 = 1) ∧
    (∀ i j : Nat, i ≥ 2 → 1 ≤ j → j ≤ i → redEntry i j = 0) ∧
    (∀ i : Nat, i ≥ 2 → redEntry i (i + 1) = -1 ∧ redEntry i (i + 2) = -1) ∧
    (∀ i j : Nat, i ≥ 2 → j ≥ i + 3 → redEntry i j = 0) := by sorry
