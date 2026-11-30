-- Prove2me | Theorems.hex_06.hex_53.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_isAnalyticSubset_compl_Yo_fb7801aec820
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_isAnalyticSubset_compl_Yo_fb7801aec820
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:50:57.54783+00:00
-- url     : https://prove2.me/theorems/06539715-e3b3-42bb-a750-9c493d7f08df
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null is Analytic Subset compl Yo fb7801aec820: P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null is Analytic Subset compl Yo fb
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null is Analytic Subset compl Yo fb7801aec820 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null is Analytic Subset compl Yo fb7801aec820 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PDivisorNull.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PDivisorNull.lean#L27-L45

import Mathlib
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Metric
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_isAnalyticSubset_compl_Yo_fb7801aec820 {A : FinHolAtlas D X} (R : RegChartData A) :
    A.IsAnalyticSubset R.Yoᶜ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«DivisorNull».«isAnalyticSubset_compl_Yo» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_isAnalyticSubset_compl_Yo_fb7801aec820
