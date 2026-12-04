-- Prove2me | Theorems.hex_20.hex_25.Thm_GlobalTheory_Survey_NumericBoundConstants_not_depthAtM_zero
-- name    : GlobalTheory.Survey.NumericBoundConstants.not_depthAtM_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:19:52.541686+00:00
-- url     : https://prove2.me/theorems/2025ab94-bce7-5a04-b8b7-c73f03e4f765
-- title:
--   Numeric Bound Constants: not depth At M zero
-- statement:
--   The Numeric Bound Constants construction uses the not depth At M zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/PageSupportRows.lean#L237-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/PageSupportRows.lean#L237-L247

import Mathlib
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_0c.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_PageSupportRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem GlobalTheory.Survey.NumericBoundConstants.not_depthAtM_zero {S : Scal B} (hS : S.sW = 0) {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ}
    {la : HeightOneSpectrum (𝓞 B.KO)} (y : X.Pt la) : ¬ DepthAtM X S wL nus := by sorry
