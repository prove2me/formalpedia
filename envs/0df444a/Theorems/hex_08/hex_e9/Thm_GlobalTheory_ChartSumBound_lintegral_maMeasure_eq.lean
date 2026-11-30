-- Prove2me | Theorems.hex_08.hex_e9.Thm_GlobalTheory_ChartSumBound_lintegral_maMeasure_eq
-- name    : GlobalTheory.ChartSumBound.lintegral_maMeasure_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:43:29.894237+00:00
-- url     : https://prove2.me/theorems/08e96dde-ce89-5305-b1e8-e49ed4c21dfe
-- title:
--   Chart Sum Bound: lintegral ma Measure eq
-- statement:
--   The Chart Sum Bound construction uses the lintegral ma Measure eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSumIntegralLeMongeAmpere.lean#L70-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSumIntegralLeMongeAmpere.lean#L70-L94

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpere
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
open GlobalTheory GlobalTheory.ChartSumBound

theorem GlobalTheory.ChartSumBound.lintegral_maMeasure_eq {n : ℕ} {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (B : FinHolAtlas n Y) (Ψ : LocPot Y) (hΨ : IsPotential B Ψ) (hpsh : IsPsh B Ψ)
    (hne : Nonempty (ChartPartition B)) (g : Y → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y ∂maMeasure B (fun _ => Ψ) = ∑ k, ∫⁻ z in (B.chart k).target,
      ENNReal.ofReal (hne.some.χ k ((B.chart k).symm z)) *
        (g ((B.chart k).symm z) * ‖locDens B (fun _ => Ψ) k z‖ₑ) := by sorry
