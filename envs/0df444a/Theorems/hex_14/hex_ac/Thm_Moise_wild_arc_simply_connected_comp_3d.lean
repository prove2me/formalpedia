-- Prove2me | Theorems.hex_14.hex_ac.Thm_Moise_wild_arc_simply_connected_comp_3d
-- name    : Moise.wild_arc_simply_connected_comp_3d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:29:48.0644+00:00
-- url     : https://prove2.me/theorems/14ac172c-37a7-546d-978c-6369f4c893b3
-- title:
--   Wild Arc with Complement Homeomorphic to R^3 \ {0} (Theorems 19.4 & 19.5)
-- statement:
--   There exists a wild arc $\alpha([0, 1]) \subseteq \mathbb{R}^3$ whose complement $\mathbb{R}^3 \setminus \alpha([0, 1])$ is homeomorphic to $\mathbb{R}^3 \setminus \{0\}$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 19, Theorems 19.4 & 19.5, pp. 137-138

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_ef.hex_3e.Def_Moise_Tame3D

namespace Moise

theorem wild_arc_simply_connected_comp_3d :
    ∃ α : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3),
      Continuous α ∧ Function.Injective α ∧ ¬ IsTameInSpace (Set.range α) ∧
      Nonempty (↥((Set.range α)ᶜ) ≃ₜ ↥(({(0 : EuclideanSpace ℝ (Fin 3))} : Set _)ᶜ)) := by sorry

end Moise
