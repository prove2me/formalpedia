-- Prove2me | Theorems.hex_40.hex_eb.Thm_RoughSurfaceScattering_Pimp_far_field_remainder
-- name    : RoughSurfaceScattering.Pimp_far_field_remainder
-- status  : Proved
-- author  : @もち
-- created : 2026-12-05T04:37:52.784661+00:00
-- url     : https://prove2.me/theorems/40ebd20c-5f4c-5555-a9a7-a773acf79727
-- title:
--   Far-field asymptotics of the impedance term P_k^+
-- statement:
--   Let $k>0$, $r=|z|$, $c=\dfrac{1+i}{2\sqrt{\pi k}}$ and $E(z)=c\,e^{ikr}r^{-1/2}$ (the common far-field leading term). Write $\rho=(1+|z_1|)^{-3/2}$ and let $|u|\le1$. Let $M$ be given. There are $R$ and $C$ such that for $|z_1|\ge R$ and $0<z_2\le M$ the function $B=P_k^++E$ (with $\sigma=1$) is $C^4$ near $z$, and $|B|$, $\|DB\|$, $\|D^2B\|$, $\|D(DB\cdot u)\|$, $\|D^2(DB\cdot u)\|$ are all $\le C\rho$ at $z$.
--
--   *Proof sketch (Watson's lemma).*
--   1. In the integral defining $P_k^+$, the factor $t^{-1/2}e^{-krt}$ concentrates at $t=0$. The rest of the integrand equals $-\dfrac{1}{(-2i)^{1/2}(r+z_2)}\,(1+O(t)+O(1/r))$ uniformly for $0<z_2\le M$.
--   2. Since $\int_0^\infty t^{-1/2}e^{-krt}\,dt=\sqrt{\pi/(kr)}$ and $(-2i)^{1/2}=\sqrt2\,e^{-i\pi/4}$, this gives $P_k^+(z)=-c\,e^{ikr}r^{-1/2}+O(r^{-3/2})$.
--   3. Differentiating under the integral sign (dominated convergence for $r\ge R$) gives the same for $z$-derivatives up to order 3, and smoothness.
-- source:
--   NIST DLMF 10.17 (Hankel asymptotics with error term) and 10.6; S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem Pimp_far_field_remainder (k : ℝ) (hk : 0 < k) (M : ℝ) :
    ∃ R C : ℝ, ∀ z : R2, R ≤ |z 0| → 0 < z 1 → z 1 ≤ M → ∀ u : R2, ‖u‖ ≤ 1 →
      ContDiffAt ℝ 4 (fun z => Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z ∧
      ‖Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z => Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z' u) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z' u) z'') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
