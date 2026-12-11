-- Prove2me | Theorems.hex_43.hex_eb.Thm_HadamardRenyiCore_leading_term_deficit_sq
-- name    : HadamardRenyiCore.leading_term_deficit_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:34:53.527841+00:00
-- url     : https://prove2.me/theorems/43eb3dc5-687f-5fe0-8296-2b9ed3e46a70
-- title:
--   Leading term deficit sq: Theorem 4: Universal leading-term bound N x^2 - 2 s x y + 1 - N(1 - y^2) x^2 = (sxy - 1)^2 >= 0
-- statement:
--   Theorem 4: Universal leading-term bound N x^2 - 2 s x y + 1 - N(1 - y^2) x^2 = (sxy - 1)^2 >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HadamardRenyiCore.leading_term_deficit_sq` from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L128-L143

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.leading_term_deficit_sq (s x y : Int) :
    ((s * s) * (x * x) - 2 * (s * x * y) + 1) - (s * s) * (1 - y * y) * (x * x) =
      (s * x * y - 1) * (s * x * y - 1) := by sorry
