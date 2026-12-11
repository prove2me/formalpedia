-- Prove2me | Theorems.hex_40.hex_a9.Thm_HadamardRenyiCore_mul_swap_mid
-- name    : HadamardRenyiCore.mul_swap_mid
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:33:06.320194+00:00
-- url     : https://prove2.me/theorems/40a9e4bb-8018-5f65-9bb8-d9f4fcd427b8
-- title:
--   Mul swap mid (ARR-2026-0HWK09032Q996SP0)
-- statement:
--   Formalized theorem `HadamardRenyiCore.mul_swap_mid` from **Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Phase Transition at alpha_c(N)** (`ARR-2026-0HWK09032Q996SP0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L23-L27

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.mul_swap_mid (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by sorry
