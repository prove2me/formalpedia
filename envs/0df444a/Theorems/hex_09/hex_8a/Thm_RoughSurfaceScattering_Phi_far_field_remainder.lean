-- Prove2me | Theorems.hex_09.hex_8a.Thm_RoughSurfaceScattering_Phi_far_field_remainder
-- name    : RoughSurfaceScattering.Phi_far_field_remainder
-- status  : Proved
-- author  : @もち
-- created : 2026-12-05T04:37:52.462572+00:00
-- url     : https://prove2.me/theorems/098a475d-b0bb-5e3a-8fe4-f41013c93d56
-- title:
--   Far-field remainder of 2Φ_k
-- statement:
--   Let $k>0$, $r=|z|$, $c=\dfrac{1+i}{2\sqrt{\pi k}}$ and $E(z)=c\,e^{ikr}r^{-1/2}$ (the common far-field leading term). Write $\rho=(1+|z_1|)^{-3/2}$ and let $|u|\le1$. There are $R$ and $C$ such that for $|z_1|\ge R$ the function $A=2\Phi_k(\cdot,0)-E$ is $C^4$ near $z$, and $|A|$, $\|DA\|$, $\|D^2A\|$, $\|D(DA\cdot u)\|$, $\|D^2(DA\cdot u)\|$ are all $\le C\rho$ at $z$.
--
--   Together with `Pimp_far_field_remainder`, this gives `Pimp_impedance_combination_decay` by linearity, since $2\Phi_k+P_k^+=A+(P_k^++E)$.
--
--   *Proof sketch.* We have $2\Phi_k(z,0)=\tfrac i2H_0^{(1)}(kr)$. By DLMF 10.17, $H_0^{(1)}(x)=\sqrt{2/(\pi x)}\,e^{i(x-\pi/4)}\,(1+O(x^{-1}))$, and the expansion may be differentiated termwise. Since $\tfrac i2\sqrt{2/\pi}\,e^{-i\pi/4}=\tfrac{1+i}{2\sqrt\pi}$, this gives $\tfrac i2H_0^{(1)}(kr)-c\,e^{ikr}r^{-1/2}=g(r)$ with $g^{(m)}(r)=O(r^{-3/2})$ for $m\le3$. The chain rule for $r=|z|$ (whose derivatives are bounded for $r\ge1$) and $r\ge|z_1|$ finish the proof.
-- source:
--   NIST DLMF 10.17 (Hankel asymptotics with error term) and 10.6; S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem Phi_far_field_remainder (k : ℝ) (hk : 0 < k) :
    ∃ R C : ℝ, ∀ z : R2, R ≤ |z 0| → ∀ u : R2, ‖u‖ ≤ 1 →
      ContDiffAt ℝ 4 (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z ∧
      ‖2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z' u) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z' u) z'') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
