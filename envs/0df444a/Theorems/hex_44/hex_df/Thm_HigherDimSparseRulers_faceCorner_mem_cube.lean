-- Prove2me | Theorems.hex_44.hex_df.Thm_HigherDimSparseRulers_faceCorner_mem_cube
-- name    : HigherDimSparseRulers.faceCorner_mem_cube
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:36:29.852093+00:00
-- url     : https://prove2.me/theorems/44df2ac1-b11c-5906-ab4a-c78b9c9c64bd
-- title:
--   Face Corner mem cube (ARR-2026-4XQ0BJWKA39NQRY9)
-- statement:
--   Formalized theorem `HigherDimSparseRulers.faceCorner_mem_cube` from **Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases** (`ARR-2026-4XQ0BJWKA39NQRY9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L59-L73

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.faceCorner_mem_cube (q : Int) (_hq : 0 < q) (t : Nat → Int)
    (ht0 : 0 < t 0 ∧ t 0 < q)
    (ht : ∀ j, 0 < j → -q < t j ∧ t j < q ∧ t j ≠ 0) :
    ∀ j, 0 < faceCorner q t j + t j ∧ faceCorner q t j + t j < q := by sorry
