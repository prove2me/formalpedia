-- Prove2me | Theorems.hex_20.hex_77.Thm_AtlasLightBending_parametric_bending
-- name    : AtlasLightBending.parametric_bending
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-29T17:14:42.656259+00:00
-- url     : https://prove2.me/theorems/207729d1-9a13-5e13-8cb9-61aefd5f1eea
-- title:
--   Parametric light bending in a static isotropic weak field
-- statement:
--   Let $b>0$ be the impact parameter, $m$ the mass length, and $\gamma$ the spatial-curvature parameter. Every first-order null ray has transverse acceleration $-(1+\gamma)mb/(b^2+s^2)^{3/2}$. Its signed change of transverse velocity $D_\xi(L)$ satisfies
--   $$
--   D_\xi(L)=\frac{2(1+\gamma)mL}{b\sqrt{b^2+L^2}},\qquad
--   \lim_{L\to\infty}D_\xi(L)=\frac{2(1+\gamma)m}{b}.
--   $$
--   This gives the bending coefficient with the spatial parameter still free.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/Solution.lean, line 123. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem AtlasLightBending.parametric_bending :
  ∀ m γ b : ℝ, 0 < b →
    (∀ s : ℝ, HasDerivAt (fun t => t / (b * Real.sqrt (b ^ 2 + t ^ 2))) (b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) s) ∧
    (∀ L : ℝ, ∫ s in (-L)..L, b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 = 2 * L / (b * Real.sqrt (b ^ 2 + L ^ 2))) ∧
    ∀ ξ : ℝ → Pt 4, FirstOrderRay m γ b ξ →
      (∀ s : ℝ, acc ξ s 1 = -((1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3)) ∧
      (∀ L : ℝ, deflD ξ L = (1 + γ) * m * ∫ s in (-L)..L, b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) ∧
      (∀ L : ℝ, deflD ξ L = 2 * ((1 + γ) * m) * L / (b * Real.sqrt (b ^ 2 + L ^ 2))) ∧
      Tendsto (deflD ξ) atTop (𝓝 (2 * (1 + γ) * m / b)) := by sorry
