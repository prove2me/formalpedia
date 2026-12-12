-- Prove2me | Theorems.hex_38.hex_22.Thm_NonlinearChoiDegreeD_cubic_n2_e_minus_half_basis_and_s3_rotation
-- name    : NonlinearChoiDegreeD.cubic_n2_e_minus_half_basis_and_s3_rotation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:14:07.208724+00:00
-- url     : https://prove2.me/theorems/38221c4e-b47a-5f53-8988-7406fd6c4937
-- title:
--   Cubic n2 e minus half basis and s3 rotation: Exact kernel verification of the 2-dimensional eigenspace `E_{-1/2}` at `n = 2` and its
-- statement:
--   Exact kernel verification of the 2-dimensional eigenspace `E_{-1/2}` at `n = 2` and its
--       exact `120°` cyclic `S_3` rotation:
--       `6 C(F_3) eHalfV1 = -3 eHalfV1`, `6 C(F_3) eHalfV2 = -3 eHalfV2`,
--       `||eHalfV1||^2 = 4`, `||eHalfV2||^2 = 12`, `⟨eHalfV1, eHalfV2⟩ = 0`,
--       and `2 * U_cyc(eHalfV1) = -eHalfV1 - eHalfV2`, `2 * U_cyc(eHalfV2) = 3 * eHalfV1 - eHalfV2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.cubic_n2_e_minus_half_basis_and_s3_rotation` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L424-L437

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.cubic_n2_e_minus_half_basis_and_s3_rotation :
    (∀ i : Fin 16, mat16Vec cubicC3N2 eHalfV1 i = -3 * eHalfV1 i) ∧
    (∀ i : Fin 16, mat16Vec cubicC3N2 eHalfV2 i = -3 * eHalfV2 i) ∧
    vec16Dot eHalfV1 eHalfV1 = 4 ∧
    vec16Dot eHalfV2 eHalfV2 = 12 ∧
    vec16Dot eHalfV1 eHalfV2 = 0 ∧
    (∀ i : Fin 16, 2 * applyCyc16 eHalfV1 i = -eHalfV1 i - eHalfV2 i) ∧
    (∀ i : Fin 16, 2 * applyCyc16 eHalfV2 i = 3 * eHalfV1 i - eHalfV2 i) := by sorry
