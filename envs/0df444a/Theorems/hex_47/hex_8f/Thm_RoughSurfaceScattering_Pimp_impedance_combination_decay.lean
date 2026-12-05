-- Prove2me | Theorems.hex_47.hex_8f.Thm_RoughSurfaceScattering_Pimp_impedance_combination_decay
-- name    : RoughSurfaceScattering.Pimp_impedance_combination_decay
-- status  : Proved
-- author  : @もち
-- created : 2026-12-05T01:56:16.843358+00:00
-- url     : https://prove2.me/theorems/478f7258-da83-5d30-aa16-f53b8f3b0861
-- title:
--   Decay of the impedance combination 2Φ_k + P_k^+
-- statement:
--   Let $k>0$, $M$, and $H(z)=2\Phi_k(z,0)+P_k^+(z)$. Write $\rho=(1+|z_1|)^{-3/2}$ and let $|u|\le1$. There are $R$ and $C$ such that for $|z_1|\ge R$ and $0<z_2\le M$:
--   $$|H(z)|,\ \|DH(z)\|,\ \|D^2H(z)\|,\ \|D(DH\cdot u)(z)\|,\ \|D^2(DH\cdot u)(z)\|\ \le\ C\rho.$$
--
--   This is the kernel input for `Gimp_far_impedance_part_decay`, whose assembly is chain-rule bookkeeping for $z=x-y'_a$.
--
--   *Proof sketch (Chandler-Wilde 1997).*
--   1. In the integral representation of $P_k^+$, substitute and expand at the endpoint $t=0$ (Watson's lemma). The leading term $t^{-1/2}$ gives exactly $-2\Phi_k(z)$ up to $O(|z|^{-3/2})$, uniformly for bounded $z_2\ge0$.
--   2. Differentiating under the integral sign gives the same for derivatives up to order 3, since each $z$-derivative of the integrand keeps the same endpoint structure.
-- source:
--   S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840; NIST DLMF 10.17 (Hankel asymptotics) and 10.6 (derivatives); C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Decay of the impedance combination `2Φ_k(z,0) + P_k^+(z)` and its derivatives at large
horizontal distance, for bounded heights `0 < z₂ ≤ M`. -/
theorem Pimp_impedance_combination_decay (k : ℝ) (hk : 0 < k) (M : ℝ) :
    ∃ R C : ℝ, ∀ z : R2, R ≤ |z 0| → 0 < z 1 → z 1 ≤ M → ∀ u : R2, ‖u‖ ≤ 1 →
      ‖2 * Phi k z 0 + Pimp k 1 z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z => 2 * Phi k z 0 + Pimp k 1 z) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 + Pimp k 1 z) z') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 + Pimp k 1 z) z' u) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 + Pimp k 1 z) z' u)
          z'') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
