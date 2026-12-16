-- Prove2me | Theorems.hex_0f.hex_f4.Thm_Moise_schoenflies_2d
-- name    : Moise.schoenflies_2d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T18:48:45.652833+00:00
-- url     : https://prove2.me/theorems/0ff40c71-4bac-5663-b926-4716c5cf0576
-- title:
--   2D Schoenflies theorem (global homeomorphism extension)
-- statement:
--   Let $\gamma : S^1 \to \mathbb{R}^2$ be a continuous injective map. Then there exists a homeomorphism $h : \mathbb{R}^2 \to \mathbb{R}^2$ such that $h(\gamma(x)) = x$ for all $x \in S^1$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 10, Theorem 4 (The Schönflies theorem, second form), p. 72.

import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Moise

theorem schoenflies_2d
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h (γ x) = x.1 := by sorry

end Moise
