-- Prove2me | Theorems.hex_01.hex_62.Thm_FiniteEnergyPlane_isInXi_piXi_and_omega0_piXi
-- name    : FiniteEnergyPlane.isInXi_piXi_and_omega0_piXi
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:39:02.36914+00:00
-- url     : https://prove2.me/theorems/01622e12-8e20-5f59-83c4-6f2eea550a8a
-- title:
--   The Reeb projection maps TS into ξ and preserves dλ₀
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, with Liouville form $\lambda_0$, Reeb field $R$ and contact planes $\xi_x=\ker\lambda_0(x)\cap\ker dH(x)$. Let $\pi_x v=v-\lambda_0(x)(v)\,R(x)$ be the projection along the Reeb field. For $x\in S$ and $u,v\in\ker dH(x)=T_xS$:
--
--   1. $\pi_x u\in\xi_x$;
--   2. $\omega_0(\pi_x u,\pi_x v)=\omega_0(u,v)$.
--
--   So $\pi$ maps $TS$ onto $\xi$ without changing $d\lambda_0$.
--
--   **Formalization Note** $\pi_x$ is `piXi H x`, membership in $\xi_x$ is `IsInXi H x`, and $\omega_0$ is `omega0`.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 2.1 and § 3

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The projection `π v = v - λ₀(v) R` along the Reeb field on tangent vectors of `S`. Let
`S = H⁻¹(1)` be a strictly star-shaped level in `V 1 = ℝ⁴`, `x ∈ S`, and `u, v ∈ ker dH(x)`. Then
`π u` lies in `ξ_x = ker λ₀(x) ∩ ker dH(x)`, and `ω₀(π u, π v) = ω₀(u, v)`. -/
theorem isInXi_piXi_and_omega0_piXi (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (x : V 1) (hx : x ∈ energySurface H) (u v : V 1) (hu : fderiv ℝ H x u = 0)
    (hv : fderiv ℝ H x v = 0) :
    IsInXi H x (piXi H x u) ∧ omega0 (piXi H x u) (piXi H x v) = omega0 u v := by
  sorry

end FiniteEnergyPlane
