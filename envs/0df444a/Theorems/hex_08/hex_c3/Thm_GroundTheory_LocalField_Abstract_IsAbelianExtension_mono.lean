-- Prove2me | Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
-- name    : GroundTheory.LocalField.Abstract.IsAbelianExtension.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:35:57.965447+00:00
-- url     : https://prove2.me/theorems/08c3eea8-3d62-4dba-9d00-4b200522cb5d
-- title:
--   Is Abelian Extension: mono
-- statement:
--   The Is Abelian Extension construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L35-L37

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

theorem GroundTheory.LocalField.Abstract.IsAbelianExtension.mono {H : OpenSubgroup G} (h : IsAbelianExtension K L) (hLH : L ≤ H)
    (hHK : H ≤ K) : IsAbelianExtension K H := by sorry
