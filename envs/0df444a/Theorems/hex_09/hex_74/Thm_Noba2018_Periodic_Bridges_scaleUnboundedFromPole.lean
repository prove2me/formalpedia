-- Prove2me | Theorems.hex_09.hex_74.Thm_Noba2018_Periodic_Bridges_scaleUnboundedFromPole
-- name    : Noba2018.Periodic.Bridges.scaleUnboundedFromPole
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:06.924225+00:00
-- url     : https://prove2.me/theorems/0974306b-cba4-5135-bada-27c1687a01e4
-- title:
--   A positive Laplace pole forces an unbounded scale
-- statement:
--   A reciprocal Laplace transform with a pole at a strictly positive exponent rules out any global upper bound on the positive half-line.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scaleUnboundedFromPole (ψ W : ℝ → ℝ) (q φ c : ℝ) (hφ : 0 < φ) (hc : 0 ≤ c)
    (hψ : Tendsto ψ (𝓝[>] φ) (𝓝 q))
    (hdom : ∀ θ > φ, q < ψ θ)
    (hLap : ∀ θ > φ, IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y) = (ψ θ-q)⁻¹) :
    ∃ x > 0, c < W x := by sorry
