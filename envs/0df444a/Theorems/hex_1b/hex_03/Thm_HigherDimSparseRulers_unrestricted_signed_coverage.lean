-- Prove2me | Theorems.hex_1b.hex_03.Thm_HigherDimSparseRulers_unrestricted_signed_coverage
-- name    : HigherDimSparseRulers.unrestricted_signed_coverage
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:37:29.930741+00:00
-- url     : https://prove2.me/theorems/1b0375e4-1117-5d8e-be30-4c92ccfbd49f
-- title:
--   Unrestricted signed coverage: ! ## 6. Unrestricted Difference-Basis Converse
-- statement:
--   ! ## 6. Unrestricted Difference-Basis Converse
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.unrestricted_signed_coverage` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L185-L205

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.unrestricted_signed_coverage (N : Nat) (A : List Int)
    (hne : A ≠ [])
    (hcov : ∀ d : Nat, 1 ≤ d → d ≤ N → ∃ x ∈ A, ∃ y ∈ A, x - y = (d : Int)) :
    ∀ d : Int, -(N : Int) ≤ d → d ≤ (N : Int) → ∃ x ∈ A, ∃ y ∈ A, x - y = d := by sorry
