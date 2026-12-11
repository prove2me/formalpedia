-- Prove2me | Theorems.hex_08.hex_01.Thm_YM246_su3_cubic_strictly_monotone_and_bracketed
-- name    : YM246.su3_cubic_strictly_monotone_and_bracketed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:39:22.04422+00:00
-- url     : https://prove2.me/theorems/0801e5dd-c19b-55c2-9f69-def540e2ca12
-- title:
--   Su3 cubic strictly monotone and bracketed: Scaled SU(3) cubic minimal polynomial P(s) = 20 s^3 - 68 s^2 + 109 s - 128
-- statement:
--   Scaled SU(3) cubic minimal polynomial P(s) = 20 s^3 - 68 s^2 + 109 s - 128
--       (where s = 27 r*):
--       1) P'(s) = 60 s^2 - 136 s + 109 satisfies 60 P'(s) = (60s - 68)^2 + 1916 > 0 for all rational s = p/q,
--          proving P is strictly increasing and has a UNIQUE real root s*;
--       2) Exact sign-change bracket P(224/100) < 0 < P(225/100), so s* in (2.24, 2.25) and r* in (0.08296, 0.08334).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM246.su3_cubic_strictly_monotone_and_bracketed` from `src/lean/Core.lean` (`ARR-2026-3CCKMJ43D99DATBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Latti", AIRR.SCIENCE record ARR-2026-3CCKMJ43D99DATBP, https://airr.science/papers/ARR-2026-3CCKMJ43D99DATBP/ — src/lean/Core.lean#L251-L314

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem YM246.su3_cubic_strictly_monotone_and_bracketed (p q : Int) (hq : q ≠ 0) :
    60 * (60 * p * p - 136 * p * q + 109 * q * q) =
      (60 * p - 68 * q) * (60 * p - 68 * q) + 1916 * (q * q) ∧
    (60 * p - 68 * q) * (60 * p - 68 * q) + 1916 * (q * q) > 0 ∧
    ((20 : Int) * 224 * 224 * 224 - 68 * 224 * 224 * 100 + 109 * 224 * 100 * 100 - 128 * 100 * 100 * 100 < 0) ∧
    ((20 : Int) * 225 * 225 * 225 - 68 * 225 * 225 * 100 + 109 * 225 * 100 * 100 - 128 * 100 * 100 * 100 > 0) := by sorry
