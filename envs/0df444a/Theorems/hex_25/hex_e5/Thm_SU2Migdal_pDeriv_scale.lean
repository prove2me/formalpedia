-- Prove2me | Theorems.hex_25.hex_e5.Thm_SU2Migdal_pDeriv_scale
-- name    : SU2Migdal.pDeriv_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:09:27.643006+00:00
-- url     : https://prove2.me/theorems/25e5a72c-85d9-5197-8324-db824e9daf73
-- title:
--   P Deriv scale (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pDeriv_scale` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L126-L130

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pDeriv_scale (c : Int) (p : Poly) :
    pDeriv (pScale c p) = pScale c (pDeriv p) := by sorry
