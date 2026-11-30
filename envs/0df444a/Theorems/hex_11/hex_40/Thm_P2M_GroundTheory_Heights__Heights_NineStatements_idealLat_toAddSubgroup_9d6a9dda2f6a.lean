-- Prove2me | Theorems.hex_11.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_toAddSubgroup_9d6a9dda2f6a
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_toAddSubgroup_9d6a9dda2f6a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:13.017433+00:00
-- url     : https://prove2.me/theorems/11405ef5-cce6-57cc-af37-1697a1295528
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements ideal Lat to Add Subgroup 9d6a9dda2f6a: P2 M Ground Theory Heights  Heights Nine Statements ideal Lat to Add Subgroup 9d6a9dda2f6a
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements ideal Lat to Add Subgroup 9d6a9dda2f6a construction uses the P2 M Ground Theory Heights  Heights Nine Statements ideal Lat to Add Subgroup 9d6a9dda2f6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L28-L32

import Mathlib
import Definitions.hex_21.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DifferentLatIndex
import Definitions.hex_20.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentExtNorm
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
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
variable {F : Type} [Field F] [NumberField F] {N ρ : ℕ}
omit [NumberField F]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_toAddSubgroup_9d6a9dda2f6a (w : Fin ρ → Fin N → F) (a : Ideal (𝓞 F)) :
    (idealLat w a).toAddSubgroup = AddSubgroup.map (Fintype.linearCombination (𝓞 F) w).toAddMonoidHom
      (AddSubgroup.pi Set.univ fun _ => a.toAddSubgroup) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«idealLat_toAddSubgroup» := P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_toAddSubgroup_9d6a9dda2f6a
