-- Prove2me | Theorems.hex_22.hex_34.Thm_D4TrialityDuality_d4_optical_mass_matrix_scalar_projection
-- name    : D4TrialityDuality.d4_optical_mass_matrix_scalar_projection
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:11:19.179158+00:00
-- url     : https://prove2.me/theorems/22341582-ad6f-526f-834d-698691f93b04
-- title:
--   D4 optical mass matrix scalar projection: Theorem 6 (Exact 12x12 Scalar Optical Mass Matrix Identity):
-- statement:
--   Theorem 6 (Exact 12x12 Scalar Optical Mass Matrix Identity):
--       For ALL pairs `(r_i, r_j)` of the 12 positive D4 roots:
--         `M0_raw(i, j) = 36 * delta_{ij} - 6 * (r_i . r_j)`.
--       Multiplying by the per-unit-4-volume weight `2/3` yields
--         `M0_tri = 24 * (I_12 - (1/6) S S^T) = 24 * P_opt`
--       identically: all 4 acoustic modes are exact zero modes and all 8 optical
--       link modes are 8-fold degenerate with exact mass-squared `24`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `D4TrialityDuality.d4_optical_mass_matrix_scalar_projection` from `src/lean/D4TrialityDualityAndSymanzikDichotomy.lean` (`ARR-2026-4QXBFER5338X7V5N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills", AIRR.SCIENCE record ARR-2026-4QXBFER5338X7V5N, https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/ — src/lean/D4TrialityDualityAndSymanzikDichotomy.lean#L285-L297

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem D4TrialityDuality.d4_optical_mass_matrix_scalar_projection :
    d4PosRoots.length = 12 ∧
    (d4PosRoots.all (fun ri =>
      d4PosRoots.all (fun rj =>
        m0RawEntry ri rj == (if v4Eq ri rj then 36 else 0) - 6 * v4Dot ri rj))) = true := by sorry
