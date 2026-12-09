-- Prove2me | Theorems.hex_2a.hex_26.Thm_TwoAdicNegacyclicSubPyramidCore_closingFactor_eq_two_mul_coupling
-- name    : TwoAdicNegacyclicSubPyramidCore.closingFactor_eq_two_mul_coupling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:55:41.250888+00:00
-- url     : https://prove2.me/theorems/2a26e119-ebcb-57eb-b4c4-eb4b11a1e502
-- title:
--   Closing Factor eq two mul coupling (ARR-2026-792TMPAHVB8D4T6V)
-- statement:
--   Formalized theorem `TwoAdicNegacyclicSubPyramidCore.closingFactor_eq_two_mul_coupling` from **Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D(P_n^k)** (`ARR-2026-792TMPAHVB8D4T6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TwoAdicNegacyclicSubPyramidCore.lean` (`ARR-2026-792TMPAHVB8D4T6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D", AIRR.SCIENCE record ARR-2026-792TMPAHVB8D4T6V, https://airr.science/papers/ARR-2026-792TMPAHVB8D4T6V/ â€” src/lean/TwoAdicNegacyclicSubPyramidCore.lean#L59-L64

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem TwoAdicNegacyclicSubPyramidCore.closingFactor_eq_two_mul_coupling (n : Nat) :
    closingFactor n = 2 * couplingResidue n := by sorry
