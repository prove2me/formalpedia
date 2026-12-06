-- Prove2me | Theorems.hex_15.hex_88.Thm_GeneralRelativity_Linearized_ttWave_linearizedEinstein_zero
-- name    : GeneralRelativity.Linearized.ttWave_linearizedEinstein_zero
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T22:19:30.434206+00:00
-- url     : https://prove2.me/theorems/1588ad50-3a81-5d42-b751-db7892f63270
-- title:
--   Transverse-traceless plane wave solves the linearized vacuum equations
-- statement:
--   Let $f$ be a $C^2$ profile and let $h^{+}, h^{\times}$ be the two polarization amplitudes of a plane wave travelling in the $z$ direction, $$h_{11} = h^{+}f(t-z),\quad h_{22} = -h^{+}f(t-z),\quad h_{12} = h_{21} = h^{\times}f(t-z),$$ with all other components zero. This perturbation is trace free, $\eta^{\mu\nu}h_{\mu\nu} = 0$, it is fixed by trace reversal, it satisfies the Lorenz gauge condition $\partial^\mu h_{\mu\nu} = 0$ for every profile, and it solves the linearized vacuum Einstein equations, $$G^{(1)}_{\mu\nu}[h] = 0,$$ at every point. This is the transverse-traceless gravitational wave: the two physical polarisations of a ripple in space-time propagating at the speed of light.
-- source:
--   Wald, General Relativity (1984), §4.4; source tree gravitation/vendor/Gravitation/Relativity/General/Linearized

import Mathlib
import Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation
open GeneralRelativity.Linearized

theorem GeneralRelativity.Linearized.ttWave_linearizedEinstein_zero (hPlus hCross : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Fin 4 → ℝ) (i j : Fin 4) :
    linearizedEinstein (ttWave hPlus hCross f) x i j = 0 := by sorry
