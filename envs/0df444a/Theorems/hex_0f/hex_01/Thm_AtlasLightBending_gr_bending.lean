-- Prove2me | Theorems.hex_0f.hex_01.Thm_AtlasLightBending_gr_bending
-- name    : AtlasLightBending.gr_bending
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-29T17:14:40.961863+00:00
-- url     : https://prove2.me/theorems/0f01480f-3d16-502f-8d56-599ecb1ec553
-- title:
--   First-Order Gravitational Light Bending in Linearized Vacuum
-- statement:
--   Let $m>0$ be the gravitational mass length and $b>0$ the impact parameter. In the static isotropic perturbation of Minkowski space with $U=m/r$ and spatial-curvature parameter $\gamma$, assume that the linearized Ricci tensor vanishes on $r>0$. Every first-order null ray with perturbation $\xi$ satisfies
--   $$
--   \gamma=1,\qquad
--   \lim_{L\to\infty}\bigl(\xi^{1\prime}(-L)-\xi^{1\prime}(L)\bigr)=\frac{4m}{b}.
--   $$
--   With $m=GM/c^2$, this yields the gravitational light-deflection coefficient $4GM/(bc^2)$. The angle derivative is taken at zero field strength for each finite path before the long-path limit. The project also constructs a ray, derives the half-value comparison, and bounds the finite-path error within this first-order model.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/Solution.lean, line 136. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem AtlasLightBending.gr_bending :
  ∀ m γ b : ℝ, 0 < m → 0 < b → ∀ ξ : ℝ → Pt 4, FirstOrderRay m γ b ξ → LinearVacuum m γ →
    γ = 1 ∧ Tendsto (deflD ξ) atTop (𝓝 (4 * m / b)) := by sorry
