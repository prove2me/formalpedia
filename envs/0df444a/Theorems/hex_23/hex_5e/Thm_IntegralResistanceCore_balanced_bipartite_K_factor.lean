-- Prove2me | Theorems.hex_23.hex_5e.Thm_IntegralResistanceCore_balanced_bipartite_K_factor
-- name    : IntegralResistanceCore.balanced_bipartite_K_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:11:34.080137+00:00
-- url     : https://prove2.me/theorems/235e2406-c0a5-5ae6-b104-40148dcaa9cd
-- title:
--   Balanced bipartite K factor: 10. Balanced complete bipartite K_{a,a} determinant factor identity:
-- statement:
--   10. Balanced complete bipartite K_{a,a} determinant factor identity:
--       (a + b - 1)^2 - 4*(a - 1)*(b - 1) = (a - b)^2 + 2*a + 2*b - 3
--       specialized at b = a gives (2*a - 1)^2 - 4*(a - 1)^2 = 4*a - 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntegralResistanceCore.balanced_bipartite_K_factor` from `src/lean/IntegralResistanceMatrixCore.lean` (`ARR-2026-345T4SPZAQ8ECBJF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy", AIRR.SCIENCE record ARR-2026-345T4SPZAQ8ECBJF, https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/ â€” src/lean/IntegralResistanceMatrixCore.lean#L167-L184

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem IntegralResistanceCore.balanced_bipartite_K_factor (a : Nat) (ha : 1 ≤ a) :
    (2 * a - 1) * (2 * a - 1) = 4 * ((a - 1) * (a - 1)) + (4 * a - 3) := by sorry
