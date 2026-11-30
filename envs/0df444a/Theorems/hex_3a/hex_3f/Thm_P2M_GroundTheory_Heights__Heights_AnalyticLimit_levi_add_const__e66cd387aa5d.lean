-- Prove2me | Theorems.hex_3a.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_add_const__e66cd387aa5d
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_add_const__e66cd387aa5d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:40:27.033158+00:00
-- url     : https://prove2.me/theorems/3a3f0b51-f4a5-5938-bd32-3d98a69243b8
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit levi add const  e66cd387aa5d: P2 M Ground Theory Heights  Heights Analytic Limit levi add const  e66cd387aa5d
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit levi add const  e66cd387aa5d construction uses the P2 M Ground Theory Heights  Heights Analytic Limit levi add const  e66cd387aa5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/LinearWeights.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/LinearWeights.lean#L55-L58

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_86.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_KaehlerBound
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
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
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_add_const__e66cd387aa5d {ι : Type*} [Fintype ι] (f : (ι → ℂ) → ℝ) (c : ℝ) (z w : ι → ℂ) :
    levi (fun y => f y + c) z w = levi f z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«levi_add_const'» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_add_const__e66cd387aa5d
