-- Prove2me | Theorems.hex_47.hex_0f.Thm_AvramDividend_Classical_avram_a07_local_C2_taylor_remainder_modulus
-- name    : AvramDividend.Classical.avram_a07_local_C2_taylor_remainder_modulus
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:56:43.152259+00:00
-- url     : https://prove2.me/theorems/470f265d-56af-5aae-9f59-4fa6cdd1e7f5
-- title:
--   Uniform second-order Taylor remainder on a compact local smooth band
-- statement:
--   A locally twice continuously differentiable real function has uniformly vanishing quadratic Taylor remainder on a compact interior band, including coincident endpoints.
-- source:
--   Lagrange Taylor remainder and compact uniform continuity of the Hessian.

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Filter Topology
noncomputable section

theorem AvramDividend.Classical.avram_a07_local_C2_taylor_remainder_modulus
    (v : ℝ → ℝ) (a b l u : ℝ) (hal : a < l) (hub : u < b)
    (hv : ContDiffOn ℝ 2 v (Ioo a b)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ Icc l u, ∀ y ∈ Icc l u, dist y z < δ →
        |v y - v z - deriv v z * (y-z) -
          iteratedDeriv 2 v z * (y-z)^2 / 2| ≤ ε * (y-z)^2 := by sorry
