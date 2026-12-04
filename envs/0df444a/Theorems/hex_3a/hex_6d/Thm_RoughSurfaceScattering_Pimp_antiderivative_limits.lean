-- Prove2me | Theorems.hex_3a.hex_6d.Thm_RoughSurfaceScattering_Pimp_antiderivative_limits
-- name    : RoughSurfaceScattering.Pimp_antiderivative_limits
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:55:39.536789+00:00
-- url     : https://prove2.me/theorems/3a6d9c00-0f64-589d-84a3-d2700bad3f42
-- title:
--   Endpoint behaviour of the t-antiderivative for P_k^+
-- statement:
--   Let $k>0$ and $z=x-r$ with $z_2>0$. Write $\rho=|z|$, $\tau=1+it$, and $S(t)=\sqrt t\,(t-2i)^{1/2}$ (principal branch). Let $F(z,t)$ be the integrand of $P_k^+$ including its prefactor:
--   $$F(z,t)=\frac{\rho e^{ik\rho}}{\pi}\cdot\frac{t^{-1/2}e^{-k\rho t}\,(\rho+z_2\tau)}{(t-2i)^{1/2}(\rho t-i(\rho+z_2))^2},$$
--   so that $P_k^+(z)=\int_0^\infty F(z,t)\,dt$. Let
--   $$Q(z,t)=\frac{i}{\pi}e^{ik\rho\tau}\,(-S(t))\Big[\frac{ik(\rho+z_2\tau)}{(\rho\tau+z_2)^2}+\frac{\tau z_2\rho+2\rho^2-z_2^2}{\rho(\rho\tau+z_2)^3}\Big].$$
--   For $z_2>0$:
--   - $Q(z,0)=0$;
--   - $t\mapsto Q(z,t)$ is continuous at $0$ within $[0,\infty)$;
--   - $Q(z,t)\to0$ as $t\to\infty$.
--
--   *Proof sketch.*
--   - At $t=0$, $S(0)=\sqrt0\cdot(-2i)^{1/2}=0$. The bracket is continuous at $t=0$ because $\rho\tau+z_2\to\rho+z_2>0$.
--   - So $Q$ is continuous at $0$ with value $0$.
--   - As $t\to\infty$, $|e^{ik\rho\tau}|=e^{-k\rho t}$ with $\rho\ge z_2>0$. This beats the polynomial growth $|S|\le C(1+t)$, and the bracket is bounded because $|\rho\tau+z_2|\ge\rho$.
-- source:
--   S. N. Chandler-Wilde and D. C. Hothersall, Efficient calculation of the Green function for acoustic propagation above a homogeneous impedance plane, J. Sound Vib. 180 (1995) 705-724 (the integral representation of P_k); S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840; C. Wu and J. Yang, arXiv:2406.06129v2, eq. (2.7)-(2.8). The pointwise identity below was checked symbolically (SymPy) and numerically.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Boundary behaviour of the `t`-antiderivative: it vanishes at `t = 0`, is continuous there, and
tends to `0` as `t → ∞`. -/
theorem Pimp_antiderivative_limits (k : ℝ) (hk : 0 < k) (z : R2) (hz : 0 < z 1) :
    ContinuousWithinAt (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ‖z‖ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((‖z‖ : ℂ) + ((z) 1 : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * ((z) 1 : ℂ) * ‖z‖ + 2 * (‖z‖ : ℂ) ^ 2 - ((z) 1 : ℂ) ^ 2) /
            ((‖z‖ : ℂ) * ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 3)))) (Set.Ici 0) 0 ∧
    (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ‖z‖ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((‖z‖ : ℂ) + ((z) 1 : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * ((z) 1 : ℂ) * ‖z‖ + 2 * (‖z‖ : ℂ) ^ 2 - ((z) 1 : ℂ) ^ 2) /
            ((‖z‖ : ℂ) * ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 3)))) 0 = 0 ∧
    Tendsto (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ‖z‖ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((‖z‖ : ℂ) + ((z) 1 : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * ((z) 1 : ℂ) * ‖z‖ + 2 * (‖z‖ : ℂ) ^ 2 - ((z) 1 : ℂ) ^ 2) /
            ((‖z‖ : ℂ) * ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 3)))) atTop (𝓝 0) := by
  sorry

end RoughSurfaceScattering
