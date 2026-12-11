-- Prove2me | Theorems.hex_1a.hex_75.Thm_HadamardRenyiCore_expand_sq_sub
-- name    : HadamardRenyiCore.expand_sq_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:33:18.244389+00:00
-- url     : https://prove2.me/theorems/1a754a07-690f-54e5-838f-32fb808c214d
-- title:
--   Expand sq sub (ARR-2026-0HWK09032Q996SP0)
-- statement:
--   Formalized theorem `HadamardRenyiCore.expand_sq_sub` from **Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Phase Transition at alpha_c(N)** (`ARR-2026-0HWK09032Q996SP0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L32-L35

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.expand_sq_sub (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by sorry
