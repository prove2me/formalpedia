-- Prove2me | Theorems.hex_46.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_continuousAt_9b24ac37b5c3
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_continuousAt_9b24ac37b5c3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:28.46917+00:00
-- url     : https://prove2.me/theorems/46d9084b-4df5-56d2-8e6d-4118f31fc31b
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot loc Q continuous At 9b24ac37b5c3: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot loc Q continuous At 9b24
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot loc Q continuous At 9b24ac37b5c3 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot loc Q continuous At 9b24ac37b5c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L221-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L221-L227

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
variable {X : EmbDatum 1} (Z : ZeroDatum X)

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_continuousAt_9b24ac37b5c3 (Q : ℂ → ℂ) (j c : Fin X.A.n) {x : X.U}
    (hxj : x ∈ (X.A.chart j).source) (hxc : x ∈ (X.A.chart c).source)
    (hQ : AnalyticAt ℂ Q (coordFin1 (X.A.chart c x))) : ContinuousAt (locQ X Q j c) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«locQ_continuousAt» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_continuousAt_9b24ac37b5c3
