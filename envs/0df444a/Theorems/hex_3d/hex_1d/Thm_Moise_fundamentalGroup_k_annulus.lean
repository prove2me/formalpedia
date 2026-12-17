-- Prove2me | Theorems.hex_3d.hex_1d.Thm_Moise_fundamentalGroup_k_annulus
-- name    : Moise.fundamentalGroup_k_annulus
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:26:20.4595+00:00
-- url     : https://prove2.me/theorems/3d1d5d82-8fb6-5378-b564-5952a663a3b3
-- title:
--   Fundamental Group of a k-Annulus (Theorem 16.3)
-- statement:
--   The fundamental group of a $k$-annulus (a closed disk with $k$ disjoint open subdisks removed) is isomorphic to the free group on $k$ generators.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 16, Theorem 16.3, p. 113

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.FreeGroup.Basic

namespace Moise

theorem fundamentalGroup_k_annulus (k : ℕ)
    (c : Fin k → EuclideanSpace ℝ (Fin 2)) (r : Fin k → ℝ)
    (hr : ∀ i, 0 < r i)
    (hsub : ∀ i, Metric.closedBall (c i) (r i) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j))))
    (x₀ : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ (⋃ i : Fin k, Metric.ball (c i) (r i)))) :
    Nonempty (FundamentalGroup
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ (⋃ i : Fin k, Metric.ball (c i) (r i))) x₀ ≃* FreeGroup (Fin k)) := by sorry

end Moise
