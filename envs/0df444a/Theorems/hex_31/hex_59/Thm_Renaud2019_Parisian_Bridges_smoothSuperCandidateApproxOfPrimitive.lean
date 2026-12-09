-- Prove2me | Theorems.hex_31.hex_59.Thm_Renaud2019_Parisian_Bridges_smoothSuperCandidateApproxOfPrimitive
-- name    : Renaud2019.Parisian.Bridges.smoothSuperCandidateApproxOfPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:08:24.490245+00:00
-- url     : https://prove2.me/theorems/3159b607-fecc-577f-ba36-a7e4472e5078
-- title:
--   Smooth super candidate approx of primitive
-- statement:
--   The smooth super candidate approx of primitive step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.smoothSuperCandidateApproxOfPrimitive {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (g F : ℝ → ℝ) (p q R x A M : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : |x| < R) (hA : R ≤ A) (hM : 0 ≤ M) (hB : ∀ y, ‖g y‖ ≤ M)
    (hg : Continuous g) (hgn : ∀ y, 0 ≤ g y)
    (hL : ∀ y ≤ -A, g y = 0) (hR : ∀ y ≥ A, g y = 0)
    (hDiff : ∀ y ∈ Ioo (0:ℝ) (R+2), DifferentiableAt ℝ g y)
    (hGrad : ∀ y ∈ Ioo (0:ℝ) (R+2), 1 ≤ deriv g y)
    (hfg : ContinuousOn (L.generator F) (Icc (-(R+2)) (R+2)))
    (hD : ∀ y ∈ Ioo (-(R+2)) (R+2), y ≠ 0 → HasDerivAt (L.generator F) (L.generator g y) y)
    (hHJB : ∀ y ∈ Ioo (-(R+2)) (R+2), y ≠ 0 →
      L.generator g y ≤ (q+(if y < 0 then p else 0))*g y)
    (hSmoothΓ : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (ρ : ℝ → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ρ → (∀ t ∉ Ioo 0 ε, ρ t = 0) →
      IntegrableOn ρ (Ioo 0 ε) →
      ∀ y ∈ Ioo (-(R+2)) (R+2-ε),
      HasDerivAt (fun z => ∫ t in Ioo 0 ε, ρ t*(L.generator F (z+t)))
        (L.generator (fun z => ∫ t in Ioo 0 ε, ρ t*g (z+t)) y) y)
    (hρΓ : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (ρ : ℝ → ℝ), Measurable ρ →
      IntegrableOn ρ (Ioo 0 ε) → ∀ y ∈ Icc (-(R+2)) (R+2-ε),
      IntegrableOn (fun t => ρ t*(L.generator F (y+t))) (Ioo 0 ε)) :
    ∃ (G : ℕ → ℝ → ℝ) (C : ℕ → ℝ),
      Tendsto (fun n => G n x) atTop (𝓝 (g x)) ∧ ∀ n,
      R ≤ C n ∧ ContDiff ℝ 2 (G n) ∧ (∀ y, 0 ≤ G n y) ∧
      (∀ y ≤ -(C n), G n y = 0) ∧ (∀ y ≥ C n, G n y = 0) ∧
      (∀ y ∈ Icc (-R) R, L.generator (G n) y ≤ (q+(if y < 0 then p else 0))*G n y) ∧
      (∀ y ∈ Icc 0 R, 1 ≤ deriv (G n) y) := by sorry
