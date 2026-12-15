-- Prove2me | Theorems.hex_31.hex_07.Thm_Tao2026ADMM_six_cycle
-- name    : Tao2026ADMM.six_cycle
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:25:58.824417+00:00
-- url     : https://prove2.me/theorems/31079bb9-b5ed-559e-958d-da3b5b6d0c1a
-- title:
--   Theorem 2.1: a six-cycle of multiplier-relaxed ADMM at gamma = 39/20
-- statement:
--   There are continuous polyhedral convex theta1, theta2 on R^12 such that (0,0) is a global solution and (0,0,0) a KKT point, neither function is affine or quadratic, and with beta = 1, gamma = 39/20 there is an ADMM orbit (x, y, z) of exact period 6 that does not converge, along which both subproblems have unique minimizers.
-- source:
--   Min Tao, Short periodic counterexamples for multiplier-relaxed ADMM, arXiv:2612.20876 (2026), Theorem 2.1 (thm:main)

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib

namespace Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem six_cycle : ∃ θ₁ θ₂ : EuclideanSpace ℝ (Fin 12) → ℝ,
    Continuous θ₁ ∧ Continuous θ₂ ∧ IsPolyhedral θ₁ ∧ IsPolyhedral θ₂ ∧
    ConvexOn ℝ Set.univ θ₁ ∧ ConvexOn ℝ Set.univ θ₂ ∧
    IsGlobalSolution θ₁ θ₂ 0 0 ∧ IsKKTPoint θ₁ θ₂ 0 0 0 ∧
    ¬ IsAffineOrQuadratic θ₁ ∧ ¬ IsAffineOrQuadratic θ₂ ∧
    ∃ x y z : ℕ → EuclideanSpace ℝ (Fin 12),
      IsADMMOrbit θ₁ θ₂ 1 (39/20) x y z ∧ IsExactPeriod 6 (fun k => (x k, y k, z k)) ∧
      (¬ ∃ L, Tendsto (fun k => (x k, y k, z k)) atTop (𝓝 L)) ∧
      HasUniqueUpdates θ₁ θ₂ 1 x y z := by
  sorry

end Tao2026ADMM
