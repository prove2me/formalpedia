-- Prove2me | Theorems.hex_36.hex_ab.Thm_SU2Migdal_pDerivAux_add
-- name    : SU2Migdal.pDerivAux_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:07:34.738622+00:00
-- url     : https://prove2.me/theorems/36ab6f4e-3c23-55cf-8814-d8f0c780cccb
-- title:
--   P Deriv Aux add (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pDerivAux_add` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L81-L88

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pDerivAux_add (k : Int) (p q : Poly) :
    pDerivAux k (pAdd p q) = pAdd (pDerivAux k p) (pDerivAux k q) := by sorry
