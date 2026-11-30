-- Prove2me | Theorems.hex_1c.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_relIndex_39125d0b4bb4
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_relIndex_39125d0b4bb4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:13.281156+00:00
-- url     : https://prove2.me/theorems/1c5a7fb8-c703-5e8c-9499-8907febcf5bb
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements ideal Lat rel Index 39125d0b4bb4: P2 M Ground Theory Heights  Heights Nine Statements ideal Lat rel Index 39125d0b4bb4
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements ideal Lat rel Index 39125d0b4bb4 construction uses the P2 M Ground Theory Heights  Heights Nine Statements ideal Lat rel Index 39125d0b4bb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L34-L43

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_relIndex_39125d0b4bb4 {w : Fin ρ → Fin N → F} (hw : LinearIndependent F w) {a b : Ideal (𝓞 F)}
    (hab : a ≤ b) :
    (idealLat w a).toAddSubgroup.relIndex (idealLat w b).toAddSubgroup * Ideal.absNorm b ^ ρ =
      Ideal.absNorm a ^ ρ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«idealLat_relIndex» := P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_relIndex_39125d0b4bb4
