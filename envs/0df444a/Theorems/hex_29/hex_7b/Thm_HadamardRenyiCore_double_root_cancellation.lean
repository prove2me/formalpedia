-- Prove2me | Theorems.hex_29.hex_7b.Thm_HadamardRenyiCore_double_root_cancellation
-- name    : HadamardRenyiCore.double_root_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:34:36.05131+00:00
-- url     : https://prove2.me/theorems/297b58c2-8d35-53c8-add7-135a5649315b
-- title:
--   Double root cancellation: Theorem 14: Exact double-root cancellation (D^2 + X^2) - 2 D X = (D - X)^2 >= 0,
-- statement:
--   Theorem 14: Exact double-root cancellation (D^2 + X^2) - 2 D X = (D - X)^2 >= 0,
--       driving the anomalous 1/(log N)^2 critical scaling at alpha -> 1^+.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HadamardRenyiCore.double_root_cancellation` from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L489-L497

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.double_root_cancellation (X D : Int) :
    (D * D + X * X) - 2 * (D * X) = (D - X) * (D - X) ∧ 0 ≤ (D * D + X * X) - 2 * (D * X) := by sorry
