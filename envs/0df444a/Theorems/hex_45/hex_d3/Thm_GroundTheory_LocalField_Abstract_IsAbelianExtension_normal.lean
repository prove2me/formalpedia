-- Prove2me | Theorems.hex_45.hex_d3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_normal
-- name    : GroundTheory.LocalField.Abstract.IsAbelianExtension.normal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:21:54.708522+00:00
-- url     : https://prove2.me/theorems/45d3623f-817a-5a3f-9b3d-c5782a7e5d10
-- title:
--   Is Abelian Extension: normal
-- statement:
--   The Is Abelian Extension construction uses the normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L22-L24

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {K L : OpenSubgroup G}

theorem GroundTheory.LocalField.Abstract.IsAbelianExtension.normal (h : IsAbelianExtension K L) :
    ((L : Subgroup G).subgroupOf K).Normal := by sorry
