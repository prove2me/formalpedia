-- Prove2me | Theorems.hex_2d.hex_ca.Thm_Moise_wild_sphere2_simply_connected_comp_3d
-- name    : Moise.wild_sphere2_simply_connected_comp_3d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:30:57.05569+00:00
-- url     : https://prove2.me/theorems/2dcae587-fba8-54af-b84f-3efd71e93f36
-- title:
--   Alexander Horned Sphere: Wild 2-Sphere with Complement Homeomorphic to R^3 \ S^2 (Theorem 20.5)
-- statement:
--   There exists a wild $2$-sphere $\gamma(S^2) \subseteq \mathbb{R}^3$ whose complement $\mathbb{R}^3 \setminus \gamma(S^2)$ is homeomorphic to $\mathbb{R}^3 \setminus S^2$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 20, Theorem 20.5, p. 145

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_ef.hex_3e.Def_Moise_Tame3D

namespace Moise

theorem wild_sphere2_simply_connected_comp_3d :
    ∃ γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3),
      Continuous γ ∧ Function.Injective γ ∧ ¬ IsTameInSpace (Set.range γ) ∧
      Nonempty (↥((Set.range γ)ᶜ) ≃ₜ
        ↥((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ)) := by sorry

end Moise
