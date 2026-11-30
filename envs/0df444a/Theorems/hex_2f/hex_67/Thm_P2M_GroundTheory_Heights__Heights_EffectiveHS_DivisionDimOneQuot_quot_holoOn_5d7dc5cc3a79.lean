-- Prove2me | Theorems.hex_2f.hex_67.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_holoOn_5d7dc5cc3a79
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_holoOn_5d7dc5cc3a79
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:54:08.384658+00:00
-- url     : https://prove2.me/theorems/2f6702a0-f92d-5bd0-b34b-c7d5fea7d777
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot holo On 5d7dc5cc3a79: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot holo On 5d7dc5cc3a79
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot holo On 5d7dc5cc3a79 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot holo On 5d7dc5cc3a79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L264-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L264-L287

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_holoOn_5d7dc5cc3a79 {m : ℕ} {F : Fin X.A.n → X.U → ℂ}
    (hF : F ∈ topSections X.A X.L₂ X.L (1 + (m + 1))) (hfil : IsFil X.A Z.s F m)
    (j : Fin X.A.n) : X.A.HoloOn (X.A.chart j).source (quot X (Z.s 0) F m j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«quot_holoOn» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_holoOn_5d7dc5cc3a79
