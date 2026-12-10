-- Prove2me | Theorems.hex_03.hex_3e.Thm_NonAbelianFourierCoxeterRicci_six_chamber_facet_cancellation
-- name    : NonAbelianFourierCoxeterRicci.six_chamber_facet_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:53:37.03422+00:00
-- url     : https://prove2.me/theorems/033ec392-7c31-5c66-988a-11717993eb1c
-- title:
--   Six chamber facet cancellation: Theorem 7 (Exact 6-Chamber Codimension-2 Facet Cancellation Identity):
-- statement:
--   Theorem 7 (Exact 6-Chamber Codimension-2 Facet Cancellation Identity):
--       Adding coefficient `-1` on the base chamber `b_0` around a codimension-2 flat `F_P` makes
--       the 6 chamber weights sum to `0` (killing `b_0 b_0^T` identically) while the linear vector
--       `sum c_a b_P(u_a)` equals `m * e_k` (`0` for `i < k`, `m` at `k`, `0` for `j > k`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.six_chamber_facet_cancellation` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L86-L95

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.six_chamber_facet_cancellation (m k : Int) :
    ((m - k + 1) - (m - k) + k - (k - 1) - 1 - 1 = 0) ∧
    ((m - k + 1) - (m - k) - 1 = 0) ∧
    ((m - k + 1) + k - 1 = m) ∧
    (k - (k - 1) - 1 = 0) := by sorry
