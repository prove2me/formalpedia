-- Prove2me | Theorems.hex_48.hex_2c.Thm_SU2Migdal_pDeriv_sub
-- name    : SU2Migdal.pDeriv_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:09:40.235108+00:00
-- url     : https://prove2.me/theorems/482cf0f9-b7f2-5439-9a82-423a99253293
-- title:
--   P Deriv sub (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pDeriv_sub` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L114-L116

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pDeriv_sub (p q : Poly) :
    pDeriv (pSub p q) = pSub (pDeriv p) (pDeriv q) := by sorry
