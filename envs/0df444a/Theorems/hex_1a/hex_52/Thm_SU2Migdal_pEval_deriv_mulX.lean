-- Prove2me | Theorems.hex_1a.hex_52.Thm_SU2Migdal_pEval_deriv_mulX
-- name    : SU2Migdal.pEval_deriv_mulX
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:09:33.677359+00:00
-- url     : https://prove2.me/theorems/1a5261c3-ad5f-52ff-8bf6-e7a56302bbbe
-- title:
--   P Eval deriv mul X (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pEval_deriv_mulX` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L140-L147

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pEval_deriv_mulX (p : Poly) (w : Int) :
    pEval (pDeriv (pMulX p)) w = pEval p w + w * pEval (pDeriv p) w := by sorry
