-- Prove2me | Theorems.hex_16.hex_82.Thm_GroundTheory_LocalField_Abstract_exists_openSubgroup_normal_le
-- name    : GroundTheory.LocalField.Abstract.exists_openSubgroup_normal_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:47:36.3969+00:00
-- url     : https://prove2.me/theorems/16828dfc-73a9-5738-87df-5519af5adcdf
-- title:
--   Abstract: exists open Subgroup normal le
-- statement:
--   The Abstract construction uses the exists open Subgroup normal le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L86-L90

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

theorem GroundTheory.LocalField.Abstract.exists_openSubgroup_normal_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (L : OpenSubgroup G) :
    ∃ N : OpenSubgroup G, N ≤ L ∧ (N : Subgroup G).Normal := by sorry
