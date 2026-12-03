-- Prove2me | Theorems.hex_13.hex_f1.Thm_GlobalTheory_LogNormPullbackBound_isAnalyticSubset_zero
-- name    : GlobalTheory.LogNormPullbackBound.isAnalyticSubset_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:26:53.344922+00:00
-- url     : https://prove2.me/theorems/13f1b713-cec5-5a8a-89f6-9fad5a2b6b1c
-- title:
--   Log Norm Pullback Bound: is Analytic Subset zero
-- statement:
--   The Log Norm Pullback Bound construction uses the is Analytic Subset zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncPullbackSectionBound.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncPullbackSectionBound.lean#L29-L42

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_a8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound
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
open GlobalTheory GlobalTheory.LogNormPullbackBound
noncomputable section
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem GlobalTheory.LogNormPullbackBound.isAnalyticSubset_zero (A : FinHolAtlas d X) (B : FinHolAtlas n Y) (μ : Y → X)
    (hμ : HoloMap B A μ) (L : LocPot X) (s : X → X → ℂ) (hs : IsSection A L s) :
    B.IsAnalyticSubset {y | s (μ y) (μ y) = 0} := by sorry
