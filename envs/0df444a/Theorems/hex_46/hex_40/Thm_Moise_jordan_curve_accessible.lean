-- Prove2me | Theorems.hex_46.hex_40.Thm_Moise_jordan_curve_accessible
-- name    : Moise.jordan_curve_accessible
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:58:04.950571+00:00
-- url     : https://prove2.me/theorems/46401a74-3354-5641-89fc-317881fc452a
-- title:
--   Accessibility of points on a simple closed curve
-- statement:
--   Every point on a simple closed curve $\gamma(S^1) \subset \mathbb{R}^2$ is accessible from both the interior and exterior complementary domains.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 9, Problem Set 9, Problem 1, p. 70.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic
import Definitions.hex_7a.hex_b5.Def_Moise_Tame2D

namespace Moise

theorem jordan_curve_accessible
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Continuous γ) (hinj : Function.Injective γ)
    (inside outside : Set (EuclideanSpace ℝ (Fin 2)))
    (hinside_open : IsOpen inside) (houtside_open : IsOpen outside)
    (hinside_conn : IsConnected inside) (houtside_conn : IsConnected outside)
    (hdisj : Disjoint inside outside)
    (hunion : inside ∪ outside = (Set.range γ)ᶜ)
    (hfr_in : frontier inside = Set.range γ)
    (hfr_out : frontier outside = Set.range γ) :
    ∀ p ∈ Set.range γ, IsAccessible p inside ∧ IsAccessible p outside := by sorry

end Moise
