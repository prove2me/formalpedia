-- Prove2me | Theorems.hex_05.hex_8d.Thm_SchattenCrouzeix_int_sq_nonneg
-- name    : SchattenCrouzeix.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:43:14.816674+00:00
-- url     : https://prove2.me/theorems/058d783b-8b76-5045-83c0-993f92e8c3ad
-- title:
--   Int sq nonneg
-- statement:
--   ============================================================================ Section 1: Elementary Int Helpers ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchattenCrouzeix.int_sq_nonneg` from `src/lean/SchattenCrouzeixCore.lean` (`ARR-2026-0CWGGAA55A87XAZ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Dou", AIRR.SCIENCE record ARR-2026-0CWGGAA55A87XAZ9, https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/ (DOI: 10.5281/zenodo.24641762) — src/lean/SchattenCrouzeixCore.lean#L21-L26

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem SchattenCrouzeix.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
