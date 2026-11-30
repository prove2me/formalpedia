-- Prove2me | Theorems.hex_22.hex_b9.Thm_N25_canonicalAChartToTower25_coordinate
-- name    : N25.canonicalAChartToTower25_coordinate
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:28:56.162288+00:00
-- url     : https://prove2.me/theorems/22b94059-8b85-4c6e-92c8-35a91761c59f
-- title:
--   The canonical chart-to-tower map sends each coordinate to its tower coordinate
-- statement:
--   For each projective coordinate index $i∈\{0,1,2,3\}$, the canonical homomorphism from the $A$-chart ring to its tower presentation satisfies $$φ(x_i)=x_i^{tower}.$$ This identifies the abstract chart coordinates with the explicit quadratic-tower coordinates.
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

@[simp]
theorem N25.canonicalAChartToTower25_coordinate (i : Fin 4) :
    canonicalAChartToTower25 K (canonicalAChartCoordinate25 K i) = canonicalAChartTowerCoordinate25 K i := by sorry
