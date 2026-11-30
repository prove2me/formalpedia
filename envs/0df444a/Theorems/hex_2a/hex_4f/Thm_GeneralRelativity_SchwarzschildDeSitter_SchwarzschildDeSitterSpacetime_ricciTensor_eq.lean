-- Prove2me | Theorems.hex_2a.hex_4f.Thm_GeneralRelativity_SchwarzschildDeSitter_SchwarzschildDeSitterSpacetime_ricciTensor_eq
-- name    : GeneralRelativity.SchwarzschildDeSitter.SchwarzschildDeSitterSpacetime.ricciTensor_eq
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T02:42:48.745406+00:00
-- url     : https://prove2.me/theorems/2a4f479e-d5da-552d-bd7e-69e3f2a50ad2
-- title:
--   Schwarzschild–de Sitter has Ricci tensor Λg on the regular chart
-- statement:
--   For a Schwarzschild–de Sitter spacetime with mass parameter $M$ and cosmological constant
--   $\Lambda$, let $f(r)=1-2M/r-\Lambda r^2/3$. A regular coordinate point has $r\ne 0$,
--   $f(r)\ne 0$, and $\sin\theta\ne 0$. For all coordinate indices $\sigma,\nu$ at such a point,
--
--   $$\operatorname{Ric}_{\sigma\nu}=\Lambda g_{\sigma\nu}.$$
--
--   The result identifies the coordinate Ricci tensor of this static metric with its cosmological-constant term. The source proof is by Alex Vergara Gil.
-- source:
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/SchwarzschildDeSitter/CoordinateCurvature.lean#L420-L427

import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_d8.hex_60.Def_PhyslibSchwarzschildDeSitterCoordinates
import Definitions.hex_70.hex_16.Def_PhyslibStaticSphericalCoordinates

open GeneralRelativity GeneralRelativity.SchwarzschildDeSitter
open GeneralRelativity.CoordinateCurvature GeneralRelativity.StaticSpherical
open GeneralRelativity.SchwarzschildDeSitter.SchwarzschildDeSitterSpacetime

theorem GeneralRelativity.SchwarzschildDeSitter.SchwarzschildDeSitterSpacetime.ricciTensor_eq (S : SchwarzschildDeSitterSpacetime)
    (p : S.toStaticSpherical.RegularPoint) (σ ν : Fin 4) :
    S.toCoordinateMetric.ricciTensor p.x σ ν = S.Λ * S.metric p.x σ ν := by sorry
