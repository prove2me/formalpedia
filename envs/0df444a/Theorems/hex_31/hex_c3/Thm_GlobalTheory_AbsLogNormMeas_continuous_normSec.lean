-- Prove2me | Theorems.hex_31.hex_c3.Thm_GlobalTheory_AbsLogNormMeas_continuous_normSec
-- name    : GlobalTheory.AbsLogNormMeas.continuous_normSec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:25:07.766377+00:00
-- url     : https://prove2.me/theorems/31c3110f-3363-47f7-af71-7e65a5380655
-- title:
--   Abs Log Norm Meas: continuous norm Sec
-- statement:
--   The Abs Log Norm Meas construction uses the continuous norm Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableAbsLogNormSection.lean#L9-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableAbsLogNormSection.lean#L9-L38

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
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

theorem GlobalTheory.AbsLogNormMeas.continuous_normSec {d : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas d X)
    (L : LocPot X) (s : X → X → ℂ) (hL : IsPotential A L) (hs : IsSection A L s) :
    Continuous (normSec L s) := by sorry
