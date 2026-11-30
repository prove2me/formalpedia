-- Prove2me | Theorems.hex_40.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_shell_exists_06daf3d048c9
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_shell_exists_06daf3d048c9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:31:58.962198+00:00
-- url     : https://prove2.me/theorems/407fc260-940c-511a-a511-8aa176f20387
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass shell exists 06daf3d048c9: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass shell exists 06daf3d048c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass shell exists 06daf3d048c9 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass shell exists 06daf3d048c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMass.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMass.lean#L25-L40

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass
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
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_shell_exists_06daf3d048c9 {R s : ℝ} (hR : Real.exp 1 ≤ R) (hs : R ≤ s) :
    ∃ k : ℕ, 2 ^ k * R ≤ s ∧ Real.log s ≤ ((k : ℝ) + 2) * Real.log R := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«shell_exists» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_shell_exists_06daf3d048c9
