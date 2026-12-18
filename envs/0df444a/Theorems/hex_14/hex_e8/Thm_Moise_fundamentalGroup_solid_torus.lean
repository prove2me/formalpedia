-- Prove2me | Theorems.hex_14.hex_e8.Thm_Moise_fundamentalGroup_solid_torus
-- name    : Moise.fundamentalGroup_solid_torus
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:33:16.340711+00:00
-- url     : https://prove2.me/theorems/14e8c227-d548-5428-9962-519a6335ccca
-- title:
--   Fundamental Group of a Solid Torus (Theorem 16.2)
-- statement:
--   If $X$ is a solid torus (homeomorphic to $D^2 \times S^1$), then $\pi_1(X, x_0) \cong \mathbb{Z}$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 16, Theorem 16.2, p. 112

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

namespace Moise

theorem fundamentalGroup_solid_torus {X : Type*} [TopologicalSpace X]
    (hT : Nonempty (X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (x₀ : X) :
    Nonempty (FundamentalGroup X x₀ ≃* Multiplicative ℤ) := by sorry

end Moise
