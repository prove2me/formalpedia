-- Prove2me | Theorems.hex_10.hex_c4.Thm_SubdivisionSNFCore_dvd_mul_k
-- name    : SubdivisionSNFCore.dvd_mul_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T04:52:50.869833+00:00
-- url     : https://prove2.me/theorems/10c423b6-3991-5937-8ae7-dd0375fc1e1c
-- title:
--   Dvd mul k: 13. Divisibility transfer under integer scaling
-- statement:
--   13. Divisibility transfer under integer scaling
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubdivisionSNFCore.dvd_mul_k` from `src/lean/SubdivisionSNFCore.lean` (`ARR-2026-6MGX6JWVA88459FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of k-Subdivision Graphs Across Adjacency, Laplacian, and Signless Laplacian Operators", AIRR.SCIENCE record ARR-2026-6MGX6JWVA88459FE, https://airr.science/papers/ARR-2026-6MGX6JWVA88459FE/ â€” src/lean/SubdivisionSNFCore.lean#L142-L144

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem SubdivisionSNFCore.dvd_mul_k (a b k : Int) (h : a ∣ b) : k * a ∣ k * b := by sorry
