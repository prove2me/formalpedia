-- Prove2me | Theorems.hex_07.hex_4a.Thm_Moise_fundamentalGroup_annulus
-- name    : Moise.fundamentalGroup_annulus
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:31:39.530237+00:00
-- url     : https://prove2.me/theorems/074a7974-1f8b-5a3f-92d9-4a37508bc5e4
-- title:
--   Fundamental Group of an Annulus (Theorem 16.1)
-- statement:
--   If $X$ is an annulus (homeomorphic to $S^1 \times [0, 1]$), then $\pi_1(X, x_0) \cong \mathbb{Z}$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 16, Theorem 16.1, p. 112

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

namespace Moise

theorem fundamentalGroup_annulus {X : Type*} [TopologicalSpace X]
    (hA : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1))
    (x₀ : X) :
    Nonempty (FundamentalGroup X x₀ ≃* Multiplicative ℤ) := by sorry

end Moise
