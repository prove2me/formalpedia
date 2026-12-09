-- Prove2me | Theorems.hex_17.hex_ff.Thm_Noba2021_Bridges_smoothStoppedHarmonicGenerator
-- name    : Noba2021.Bridges.smoothStoppedHarmonicGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:28:37.36972+00:00
-- url     : https://prove2.me/theorems/17ff4c88-5856-5f88-b00c-248a69dad260
-- title:
--   Smooth harmonic payoff has zero discounted generator at an interior start
-- statement:
--   The uniform free expansion is compared to the stopped harmonic value; the early residual and discount errors vanish to first order.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a3.hex_c5.Thm_Noba2021_Bridges_actualLevySmoothUniformStep
import Theorems.hex_9b.hex_90.Thm_Noba2021_Bridges_cadlagStoppedObservable
import Theorems.hex_90.hex_e6.Thm_Noba2021_Bridges_stoppedCoordinateDominatedBySup
import Theorems.hex_bd.hex_28.Thm_Noba2021_Bridges_stoppedResidualMomentSmall
import Theorems.hex_55.hex_db.Thm_Noba2021_Bridges_stoppedExpectationEarlyError
import Theorems.hex_7c.hex_3e.Thm_Noba2021_Bridges_earlyExitDominatorVanishes
import Theorems.hex_04.hex_de.Thm_Noba2021_Bridges_vanishingSmallTimeMomentRate
import Theorems.hex_19.hex_1b.Thm_Noba2021_Bridges_generatorIdentityFromDiscountedStep
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.smoothStoppedHarmonicGenerator {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hD : ContDiff ℝ 3 w)
    (B₂ B₃ : ℝ) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hb₂ : ∀ x, |iteratedDeriv 2 w x|≤B₂) (hb₃ : ∀ x, |iteratedDeriv 3 w x|≤B₃)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (r q x : ℝ) (hr : 0 < r) (hq : 0 ≤ q)
    (hContact : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → r≤|M.X s ω|)
    (hH : ∀ t : ℝ≥0, t≤1 →
      let S (ω : Ω) : ℝ≥0 := (min (τ ω) (t:WithTop ℝ≥0)).untopD 0
      w x=∫ ω, Real.exp (-q*(S ω:ℝ))*w (x+M.X (S ω) ω) ∂P) :
    generator M w (deriv w) (iteratedDeriv 2 w) x-q*w x=0 := by sorry
