-- Prove2me | solution 1 for GlobalTheory.AbsLogNormMeas.measurable_absLogNorm_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:10.812832+00:00
-- url     : https://prove2.me/submissions/977f2496-f735-4b55-b7a5-380c58904242

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Theorems.hex_31.hex_c3.Thm_GlobalTheory_AbsLogNormMeas_continuous_normSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.AbsLogNormMeas
namespace GlobalTheory.AbsLogNormMeas
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ),
    IsPotential A L → IsSection A L s → ∀ (Y : Type) [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Y → X), Continuous μ → Measurable fun y => absLogNorm L s (μ y) := by
  intro d X _ A L s hL hs Y _ _ _ μ hμ
  classical
  let F : ℝ → ℝ≥0∞ := fun t => if t = 0 then ∞ else ENNReal.ofReal |Real.log t|
  have hF : Measurable F :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.measurable_log.abs))
  have hN : Measurable fun y => normSec L s (μ y) :=
    ((continuous_normSec A L s hL hs).comp hμ).measurable
  have heq : (fun y => absLogNorm L s (μ y)) = F ∘ fun y => normSec L s (μ y) := by
    funext y
    simp only [Function.comp, F, absLogNorm, normSec, logNormSec]
    have he : Real.exp (-L.φ (μ y) (μ y)) ≠ 0 := (Real.exp_pos _).ne'
    by_cases h0 : s (μ y) (μ y) = 0
    · simp [h0]
    · simp [h0, he]
  rw [heq]
  exact hF.comp hN
end GlobalTheory.AbsLogNormMeas
