-- Prove2me | Theorems.hex_2b.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mem_of_local_7e11d53df33a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mem_of_local_7e11d53df33a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:01.34472+00:00
-- url     : https://prove2.me/theorems/2be97269-4252-5d73-86f7-d555b16bc4f6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mem of local 7e11d53df33a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mem of loca
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mem of local 7e11d53df33a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mem of local 7e11d53df33a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SpanSecsMemLocInSelf.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SpanSecsMemLocInSelf.lean#L52-L62

import Mathlib
import Definitions.hex_7d.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTail
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_0c.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SpanSecsMemLocInSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mem_of_local_7e11d53df33a (B : Subalgebra F Ω) (T : Set Ω) (u : Ω)
    (h : ∀ q : Ideal B, q.IsMaximal → ∃ b : B, b ∉ q ∧ (b : Ω) * u ∈ Submodule.span B T) :
    u ∈ Submodule.span B T := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«spanSecs_mem_of_local» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mem_of_local_7e11d53df33a
