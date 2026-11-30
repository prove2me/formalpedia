-- Prove2me | Theorems.hex_2e.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_span_singleton_toAddSubgroup_4816b774e696
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_span_singleton_toAddSubgroup_4816b774e696
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:37:27.567436+00:00
-- url     : https://prove2.me/theorems/2e80bf72-a669-59bf-bcd2-facc369ed8a1
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements span singleton to Add Subgroup 4816b774e696: P2 M Ground Theory Heights  Heights Nine Statements span singleton to Add Subgroup 4816b774e696
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements span singleton to Add Subgroup 4816b774e696 construction uses the P2 M Ground Theory Heights  Heights Nine Statements span singleton to Add Subgroup 4816b774e696 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L26-L30

import Mathlib
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
import Definitions.hex_fa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
variable {Em K : Type} [Field Em] [NumberField Em] [Field K] [NumberField K] {N : ℕ}
omit [NumberField Em]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_span_singleton_toAddSubgroup_4816b774e696 (x : Fin N → Em) :
    (Submodule.span (𝓞 Em) {x}).toAddSubgroup =
      (⊤ : AddSubgroup (𝓞 Em)).map (LinearMap.toSpanSingleton (𝓞 Em) _ x).toAddMonoidHom := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«span_singleton_toAddSubgroup» := P2M_GroundTheory_Heights__Heights_NineStatements_span_singleton_toAddSubgroup_4816b774e696
