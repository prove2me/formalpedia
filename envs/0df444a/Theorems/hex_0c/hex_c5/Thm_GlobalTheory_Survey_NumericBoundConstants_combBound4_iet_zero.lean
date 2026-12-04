-- Prove2me | Theorems.hex_0c.hex_c5.Thm_GlobalTheory_Survey_NumericBoundConstants_combBound4_iet_zero
-- name    : GlobalTheory.Survey.NumericBoundConstants.combBound4_iet_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:19:43.140295+00:00
-- url     : https://prove2.me/theorems/0cc57c70-85ad-50ac-a356-d3ea9d12c0b1
-- title:
--   Numeric Bound Constants: comb Bound4 iet zero
-- statement:
--   The Numeric Bound Constants construction uses the comb Bound4 iet zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/PageSupportRows.lean#L249-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/PageSupportRows.lean#L249-L255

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

theorem GlobalTheory.Survey.NumericBoundConstants.combBound4_iet_zero {G : GlobalFamilyData X ka wL wF} (hi : G.iet = 0) {Qf : ∀ la, LocalPointData G la} {S : Scal B} {c c' : ℝ}
    {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ} (h : CombBound4 G Qf S c nus) : CombBound4 G Qf S c' nus := by sorry
