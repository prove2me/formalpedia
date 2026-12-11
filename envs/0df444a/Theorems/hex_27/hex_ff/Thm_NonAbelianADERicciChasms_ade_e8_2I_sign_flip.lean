-- Prove2me | Theorems.hex_27.hex_ff.Thm_NonAbelianADERicciChasms_ade_e8_2I_sign_flip
-- name    : NonAbelianADERicciChasms.ade_e8_2I_sign_flip
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:45:11.447889+00:00
-- url     : https://prove2.me/theorems/27ff76a7-1388-5b2d-b167-30af6f2ce11e
-- title:
--   Ade e8 2 I sign flip (ARR-2026-4VYMTGKXKQ9H3T5C)
-- statement:
--   Formalized theorem `NonAbelianADERicciChasms.ade_e8_2I_sign_flip` from **Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}, and Minimal Regular K_3/Qutrit Separation** (`ARR-2026-4VYMTGKXKQ9H3T5C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianADERicciChasms.lean` (`ARR-2026-4VYMTGKXKQ9H3T5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}", AIRR.SCIENCE record ARR-2026-4VYMTGKXKQ9H3T5C, https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/ — lean/NonAbelianADERicciChasms.lean#L129-L134

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem NonAbelianADERicciChasms.ade_e8_2I_sign_flip :
    ((9 : Int) * 9 > 16 * 5)
    ∧ ((0 - (-1)) * ((0 - (-1)) * (0 - (-1)) - 1 * 1)
       - 1 * (1 * (0 - (-1)) - 1 * 1)
       + 1 * (1 * 1 - (0 - (-1)) * 1) = 0) := by sorry
