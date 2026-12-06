-- Prove2me | Theorems.hex_37.hex_ad.Thm_Kyprianou_Ch09_AppellLane_appellOptimalFromSigns
-- name    : Kyprianou.Ch09.AppellLane.appellOptimalFromSigns
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:25:03.93668+00:00
-- url     : https://prove2.me/theorems/37ade095-d192-50fa-9fdc-ef0b641d5e83
-- title:
--   Optimal weak passage from Appell sign conditions
-- statement:
--   Combine the all-stops bound with equality at weak passage supplied by the Appell restart identity.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- Source Novikov--Shiryaev verification for any Appell family with the
established cutoff sign and monotonicity, including a zero cutoff. -/

theorem Kyprianou.Ch09.AppellLane.appellOptimalFromSigns {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (hq : 0 < q) (hExp : ExponentialHorizon ν q e)
    (hY : AEMeasurable (expMaximum X e) (P.prod ν))
    (hY0 : ∀ᵐ p ∂(P.prod ν), 0 ≤ expMaximum X e p)
    (Q : ℕ → Polynomial ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hQ : AppellPolynomialFamily (P.prod ν) (expMaximum X e) n Q) (z : ℝ) (hz : 0 ≤ z)
    (hbelow : ∀ u, 0 ≤ u → u < z → (Q n).eval u ≤ 0)
    (habove : ∀ u, z ≤ u → 0 ≤ (Q n).eval u)
    (hinc : MonotoneOn (Q n).eval (Ici z)) :
    ∀ x : ℝ,
      let τ := firstWeakAbove (fun t w => x + X t w) z
      (∀ σ, AdmissibleStop F σ →
        Integrable (stoppedGain X (powerGain n) q x (fun _ => 0) σ) P ∧
        (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) σ w ∂P) ≤
          appellCandidateValue P ν X e (Q n) z x) ∧
      AdmissibleStop F τ ∧
      optionValue P F X (powerGain n) q x (fun _ => 0) =
        appellCandidateValue P ν X e (Q n) z x ∧
      optionValue P F X (powerGain n) q x (fun _ => 0) =
        (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) τ w ∂P) := by sorry
