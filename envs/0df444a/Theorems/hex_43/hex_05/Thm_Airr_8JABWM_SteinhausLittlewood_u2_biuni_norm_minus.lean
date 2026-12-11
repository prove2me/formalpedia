-- Prove2me | Theorems.hex_43.hex_05.Thm_Airr_8JABWM_SteinhausLittlewood_u2_biuni_norm_minus
-- name    : Airr_8JABWM.SteinhausLittlewood.u2_biuni_norm_minus
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:10:17.500438+00:00
-- url     : https://prove2.me/theorems/4305723a-c9b3-5e3e-a149-feffd5f73459
-- title:
--   U2 biuni norm minus (ARR-2026-2QJ14441Y18JABWM)
-- statement:
--   Formalized theorem `Airr_8JABWM.SteinhausLittlewood.u2_biuni_norm_minus` from **Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geometry of U(n)** (`ARR-2026-2QJ14441Y18JABWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L220-L226

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.u2_biuni_norm_minus (c s d : Int) (h : c * c + s * s = d * d) :
    (⟨c, -s⟩ : GInt).normSq = d * d ∧ (⟨-s, -c⟩ : GInt).normSq = d * d := by sorry
