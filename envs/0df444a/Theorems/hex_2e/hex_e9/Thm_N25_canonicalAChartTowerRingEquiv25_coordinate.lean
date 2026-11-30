-- Prove2me | Theorems.hex_2e.hex_e9.Thm_N25_canonicalAChartTowerRingEquiv25_coordinate
-- name    : N25.canonicalAChartTowerRingEquiv25_coordinate
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:30:46.356195+00:00
-- url     : https://prove2.me/theorems/2ee96027-cdea-4bca-8628-b9e6dc223f82
-- title:
--   The tower equivalence sends every tower coordinate back to the canonical chart coordinate
-- statement:
--   For each $i∈\{0,1,2,3\}$, let $e$ be the ring equivalence from the canonical tower presentation to the $A$-chart ring. Then $$e(x_i^{tower})=x_i.$$ This is the inverse coordinate formula for the tower presentation.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_0f.hex_3d.Def_N25_CanonicalAChartTower
import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_e5.hex_6a.Def_N25_CanonicalPrincipalOpenChart
import Definitions.hex_61.hex_f0.Def_N25_CanonicalAChartTowerEquiv

open N25
open Polynomial
variable (K : Type*) [Field K]

theorem N25.canonicalAChartTowerRingEquiv25_coordinate (i : Fin 4) :
    canonicalAChartTowerRingEquiv25 K (canonicalAChartTowerCoordinate25 K i) =
      canonicalAChartCoordinate25 K i := by sorry
