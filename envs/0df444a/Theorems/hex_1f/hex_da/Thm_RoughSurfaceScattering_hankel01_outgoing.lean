-- Prove2me | Theorems.hex_1f.hex_da.Thm_RoughSurfaceScattering_hankel01_outgoing
-- name    : RoughSurfaceScattering.hankel01_outgoing
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T06:57:16.842688+00:00
-- url     : https://prove2.me/theorems/1fda0e51-beaa-4e69-94b4-f3ce179e1b63
-- title:
--   $H_0^{(1)}$ is outgoing: $\sqrt{x}\,\big((H_0^{(1)})'(x)-iH_0^{(1)}(x)\big)\to0$
-- statement:
--   With $H_0^{(1)}=J_0+iY_0$ given by the series definitions,
--   $$\lim_{x\to\infty}\sqrt x\,\big((H_0^{(1)})'(x)-iH_0^{(1)}(x)\big)=0 .$$
--   *Proof idea.* The Hankel asymptotics are $H_0^{(1)}(x)=\sqrt{2/(\pi x)}\,e^{i(x-\pi/4)}(1+O(x^{-1}))$ and $(H_0^{(1)})'(x)=-H_1^{(1)}(x)=i\sqrt{2/(\pi x)}\,e^{i(x-\pi/4)}(1+O(x^{-1}))$, so the leading terms cancel. These follow from the integral representation $H_0^{(1)}(x)=\frac{2}{i\pi}\int_1^\infty\frac{e^{ixt}}{\sqrt{t^2-1}}\,dt$ (or from the Poisson-type representation of $J_0,Y_0$), with stationary phase / integration by parts.
--
--   **Formalization Note** This is exactly the special-function input of the Sommerfeld condition: the Bessel ODE alone gives $e^{ix}\sqrt x\,(H'-iH)\to L$ for some constant $L$, and this child asserts $L=0$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 2: Φ_k(x,y) = (i/4) H_0^{(1)}(k|x-y|) satisfies the Sommerfeld radiation condition (standard Hankel asymptotics, e.g. Colton–Kress) (H_0^{(1)}(x) = √(2/(πx)) e^{i(x-π/4)} (1 + O(1/x)), and likewise for (H_0^{(1)})' = -H_1^{(1)}).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem hankel01_outgoing :
    Filter.Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) * (deriv hankel01 x - Complex.I * hankel01 x))
      Filter.atTop (nhds 0) := by sorry

end RoughSurfaceScattering
