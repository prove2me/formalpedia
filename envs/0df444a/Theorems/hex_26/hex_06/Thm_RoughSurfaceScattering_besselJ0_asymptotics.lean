-- Prove2me | Theorems.hex_26.hex_06.Thm_RoughSurfaceScattering_besselJ0_asymptotics
-- name    : RoughSurfaceScattering.besselJ0_asymptotics
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T07:16:39.377855+00:00
-- url     : https://prove2.me/theorems/26060f23-d7ac-4287-a3b5-f12e740f2f6a
-- title:
--   Large-argument asymptotics of $J_0$ and $J_0'$
-- statement:
--   With $J_0(x)=\sum_m(-1)^m(x/2)^{2m}/(m!)^2$:
--   $$\sqrt x\,J_0(x)-\sqrt{2/\pi}\cos(x-\pi/4)\to0,\qquad \sqrt x\,J_0'(x)+\sqrt{2/\pi}\sin(x-\pi/4)\to0\quad(x\to\infty).$$
--   *Proof idea.* Use $J_0(x)=\frac1\pi\int_0^\pi\cos(x\sin\theta)\,d\theta$, obtained by termwise integration of the series with Wallis' integrals, and $J_0'=-J_1$ with $J_1(x)=\frac1\pi\int_0^\pi\sin(x\sin\theta)\sin\theta\,d\theta$. Apply stationary phase at $\theta=\pi/2$, or, equivalently, the method of steepest descent.
-- source:
--   Classical large-argument asymptotics of Bessel functions (DLMF 10.17.3; Watson, Treatise, §7.21); used for Φ_k = (i/4)H_0^{(1)}(k|x-y|) in C. Wu and J. Yang, arXiv:2406.06129v2, Section 2, eq. (2.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem besselJ0_asymptotics :
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * besselJ0 x -
        Real.sqrt (2 / Real.pi) * Real.cos (x - Real.pi / 4)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * deriv besselJ0 x +
        Real.sqrt (2 / Real.pi) * Real.sin (x - Real.pi / 4)) Filter.atTop (nhds 0) := by sorry

end RoughSurfaceScattering
