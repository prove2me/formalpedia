-- Prove2me | solution 1 for EthierKurtz.gaussian_potential_estimates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:34:10.720191+00:00
-- url     : https://prove2.me/submissions/a3fb5796-db3d-4efb-a448-3ae5ae601aa6

import Definitions.hex_61.hex_6a.Def_EthierKurtz_gp_support_D
import Theorems.hex_95.hex_44.Thm_EthierKurtz_parabolic_calderon_zygmund

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

theorem solution (d : ℕ) [NeZero d] (c M : ℝ) (hc : 0 < c) :
    ∃ p : ℝ, ((d : ℝ) + 2) / 2 < p ∧ ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ lam : ℝ, 1 ≤ lam → ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      Measurable a₀ →
      (∀ t u v, inner ℝ (a₀ t u) v = inner ℝ u (a₀ t v)) →
      (∀ t (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a₀ t θ)) →
      (∀ t, ‖a₀ t‖ ≤ M) →
      ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous u ∧
        (∀ t, ContDiff ℝ ∞ (fun x => u (t, x))) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fun x => u (z.1, x)) z.2) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2) ∧
        (∃ B : ℝ, ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2‖ ≤ B) ∧
        (∀ z, ENNReal.ofReal |u z| ≤
          ENNReal.ofReal C₀ * eLpNorm h (ENNReal.ofReal p) volume) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (s t : ℝ), s ≤ t →
          u (t, x) - u (s, x) = ∫ r in s..t,
            (lam * u (r, x) - EthierKurtz.diffusionOperator (fun _ => a₀ r) (fun _ => 0)
              (fun y => u (r, y)) x - h (r, x))) ∧
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ (fun x => u (z.1, x)) z.2)
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal p) volume ∧
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
            fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2)
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal p) volume :=
  EthierKurtz.AN.main (fun d p hp B₁ B₂ => EthierKurtz.parabolic_calderon_zygmund d p hp B₁ B₂)
    d c M hc
