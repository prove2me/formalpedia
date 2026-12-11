-- Prove2me | Theorems.hex_1e.hex_b1.Thm_HadamardRenyiCore_hermite_quartic_exact_nodes
-- name    : HadamardRenyiCore.hermite_quartic_exact_nodes
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:35:22.850967+00:00
-- url     : https://prove2.me/theorems/1eb11e08-2360-5ad9-bb78-2a674d6c67c4
-- title:
--   Hermite quartic exact nodes: Theorem 3: Exact equality at both u = b and u = M
-- statement:
--   Theorem 3: Exact equality at both u = b and u = M.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HadamardRenyiCore.hermite_quartic_exact_nodes` from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L115-L124

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.hermite_quartic_exact_nodes (M b : Int) :
    hermiteQuad M b b = (b * b) * (b * b) ∧ hermiteQuad M b M = (M * M) * (M * M) := by sorry
