-- Prove2me | Theorems.hex_17.hex_35.Thm_GeneralRelativity_ReissnerNordstrom_ReissnerNordstromSpacetime_einsteinTensor_eq_maxwell
-- name    : GeneralRelativity.ReissnerNordstrom.ReissnerNordstromSpacetime.einsteinTensor_eq_maxwell
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T03:09:12.658675+00:00
-- url     : https://prove2.me/theorems/173576ae-f54f-4c24-97f1-bd28b669a661
-- title:
--   Reissner–Nordström Einstein tensor equals the Maxwell source
-- statement:
--   For mass $M$, charge $Q$, and radial function $f(r)=1-2M/r+Q^2/r^2$, consider a coordinate point with $r\ne0$, $f(r)\ne0$, and $\sin\theta\ne0$. With the static Reissner–Nordström metric and Coulomb field, every component satisfies $G_{ij}=8\pi T^{\rm EM}_{ij}$. The stress-energy tensor uses the Gaussian normalization. The source formalization is by Alex Vergara Gil.
-- source:
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/ReissnerNordstrom/Basic.lean#L395-L405

import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_f2.hex_98.Def_PhyslibCoordinateMaxwellStressEnergy
import Definitions.hex_7a.hex_12.Def_PhyslibReissnerNordstromCoordinates
import Definitions.hex_70.hex_16.Def_PhyslibStaticSphericalCoordinates

open GeneralRelativity
open GeneralRelativity.ReissnerNordstrom
open GeneralRelativity.ReissnerNordstrom.ReissnerNordstromSpacetime

theorem GeneralRelativity.ReissnerNordstrom.ReissnerNordstromSpacetime.einsteinTensor_eq_maxwell (S : ReissnerNordstromSpacetime)
    (p : S.toStaticSpherical.RegularPoint) (i j : Fin 4) :
    S.toCoordinateMetric.einsteinTensor p.x i j
      = 8 * Real.pi
          * maxwellStressEnergyGaussian (S.toStaticSpherical.metricTensor p.x p.hr p.hf p.hsin)
              (S.coulombFieldStrength (p.x 1)) i j := by sorry
