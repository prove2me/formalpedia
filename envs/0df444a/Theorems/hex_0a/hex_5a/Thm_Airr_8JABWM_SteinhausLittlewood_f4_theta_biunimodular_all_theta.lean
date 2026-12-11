-- Prove2me | Theorems.hex_0a.hex_5a.Thm_Airr_8JABWM_SteinhausLittlewood_f4_theta_biunimodular_all_theta
-- name    : Airr_8JABWM.SteinhausLittlewood.f4_theta_biunimodular_all_theta
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:10:53.551133+00:00
-- url     : https://prove2.me/theorems/0a5a6964-a4b1-5919-b2f1-cab86a350ec3
-- title:
--   F4 theta biunimodular all theta: Check all 16 entries |(F_4(theta) v_k)_r|^2 = 4*R^2 simultaneously for ALL ct^2 + st^2 = R^2!
-- statement:
--   Check all 16 entries |(F_4(theta) v_k)_r|^2 = 4*R^2 simultaneously for ALL ct^2 + st^2 = R^2!
--       Rows 1 and 3 are purely real (+-2, so sq = 4);
--       Rows 2 and 4 give (v_{k,1} - v_{k,3}) + (v_{k,2} - v_{k,4}) * e^{i*theta}.
--       For all 4 basis vectors, one of {v_{k,1}-v_{k,3}, v_{k,2}-v_{k,4}} is 0 and the other is +-2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8JABWM.SteinhausLittlewood.f4_theta_biunimodular_all_theta` from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L345-L372

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.f4_theta_biunimodular_all_theta (ct st R : Int) (h : ct * ct + st * st = R * R) :
    -- Row 1: (v1+v2+v3+v4)^2 = 4 for all 4 vectors
    ((1 + 1 + 1 + (-1))^2 = 4 ∧ (1 + (-1) + 1 + 1)^2 = 4 ∧
     (1 + 1 + (-1) + 1)^2 = 4 ∧ (1 + (-1) + (-1) + (-1))^2 = 4) ∧
    -- Row 3: (v1-v2+v3-v4)^2 = 4 for all 4 vectors
    ((1 - 1 + 1 - (-1))^2 = 4 ∧ (1 - (-1) + 1 - 1)^2 = 4 ∧
     (1 - 1 + (-1) - 1)^2 = 4 ∧ (1 - (-1) + (-1) - (-1))^2 = 4) ∧
    -- Rows 2 & 4: |2*e^{i*theta}|^2 = 4*R^2 and |2|^2 = 4
    ((2 * ct) * (2 * ct) + (2 * st) * (2 * st) = 4 * (R * R) ∧
     ((-2) * ct) * ((-2) * ct) + ((-2) * st) * ((-2) * st) = 4 * (R * R)) := by sorry
