-- Prove2me | Theorems.hex_1c.hex_01.Thm_SU2Migdal_pEval_scale
-- name    : SU2Migdal.pEval_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:07:14.778163+00:00
-- url     : https://prove2.me/theorems/1c0142dd-1ff5-5ce3-9273-9b28e41ce345
-- title:
--   P Eval scale (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pEval_scale` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L71-L75

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pEval_scale (c : Int) (p : Poly) (w : Int) :
    pEval (pScale c p) w = c * pEval p w := by sorry
