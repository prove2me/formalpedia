-- Prove2me | Theorems.hex_1f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_of_holoOn_63b739bfa1e3
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_of_holoOn_63b739bfa1e3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:00.571467+00:00
-- url     : https://prove2.me/theorems/1fea0cfe-1bde-58b1-b20b-301efc4c2bd8
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit continuous On of holo On 63b739bfa1e3: P2 M Ground Theory Heights  Heights Analytic Limit continuous On of holo On 63b739bfa1e3
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit continuous On of holo On 63b739bfa1e3 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit continuous On of holo On 63b739bfa1e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLogNormHolo.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLogNormHolo.lean#L9-L23

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_11.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormHolo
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
open ReciprocityTheory.AnForm.M (FinHolAtlas)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_of_holoOn_63b739bfa1e3 {X : Type} [TopologicalSpace X] {D : ℕ} (A : FinHolAtlas D X)
    {W : Set X} {g : X → ℂ} (hg : A.HoloOn W g) : ContinuousOn g W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«continuousOn_of_holoOn» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_of_holoOn_63b739bfa1e3
