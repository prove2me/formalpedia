-- Prove2me | Theorems.hex_03.hex_3a.Thm_RoughSurfaceScattering_Phi_dy_derivative_decay
-- name    : RoughSurfaceScattering.Phi_dy_derivative_decay
-- status  : Proved
-- author  : @もち
-- created : 2026-12-05T04:09:42.75625+00:00
-- url     : https://prove2.me/theorems/033a2bca-582a-5a3c-8a64-05075b5a51af
-- title:
--   Decay of the vertical derivative of the 2-D Helmholtz fundamental solution and its derivatives
-- statement:
--   Let $k>0$, $M$, $F(z)=\Phi_k(z,0)$, and $G=\partial_2F=DF(\cdot)e_2$. Write $\rho=(1+|z_1|)^{-3/2}$ and let $|u|\le1$. There are $R$ and $C$ such that for $|z_1|\ge R$ and $|z_2|\le M$:
--   $$|G(z)|,\ \|DG(z)\|,\ \|D^2G(z)\|,\ \|D(D^2G(\cdot)u)(z)\|\ \le\ C\rho.$$
--
--   This is the kernel input for `Phi_vertical_derivative_decay`, whose assembly moves $e_2$ between slots by symmetry of second derivatives of scalar slices.
--
--   *Proof sketch.*
--   1. $F=h(|z|)$ with $h(r)=\Phi_k(re_1,0)$, so $G(z)=z_2\,Q(|z|)$ with $Q(r)=h'(r)/r$.
--   2. `phi_decay` gives $|h|,|h'|=O(r^{-1/2})$. The Helmholtz equation (`phi_helmholtz`) in radial form, $h''=-k^2h-h'/r$, then gives $h^{(m)}=O(r^{-1/2})$ for $m\le4$. Hence $Q^{(m)}=O(r^{-3/2})$ for $m\le3$.
--   3. By homogeneity, $\|D^l|z|\|\le K_l$ for $|z|\ge1$ and $l\ge1$. Faà di Bruno then gives $\|D^j(Q\circ|\cdot|)\|=O(r^{-3/2})$.
--   4. Leibniz with the linear factor $z_2$ (where $|z_2|\le M$) completes the bound, using $r\ge|z_1|$.
-- source:
--   NIST DLMF 10.17 and 10.6; phi_decay and phi_helmholtz (proved nodes of this mission); C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Decay of the vertical derivative `G = ∂₂Φ_k(·,0)` and of its first three derivatives (the third in a direction `u`), at large
horizontal distance and bounded heights. -/
theorem Phi_dy_derivative_decay (k : ℝ) (hk : 0 < k) (M : ℝ) :
    ∃ R C : ℝ, ∀ z : R2, R ≤ |z 0| → |z 1| ≤ M → ∀ u : R2, ‖u‖ ≤ 1 →
      ‖(fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1)) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1)) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y' => fderiv ℝ (fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1)) y') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y'' => fderiv ℝ (fun y' => fderiv ℝ (fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1)) y' u) y'') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
