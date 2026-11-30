-- Prove2me | Theorems.hex_41.hex_93.Thm_GroundTheory_LocalField_Abstract_maxAbelian_le
-- name    : GroundTheory.LocalField.Abstract.maxAbelian_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:52:43.516075+00:00
-- url     : https://prove2.me/theorems/4193fe5e-abf6-53bc-83de-00b80d892b0c
-- title:
--   Abstract: max Abelian le
-- statement:
--   The Abstract construction uses the max Abelian le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L59-L60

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
variable [IsTopologicalGroup G]

theorem GroundTheory.LocalField.Abstract.maxAbelian_le (hLK : L ≤ K) : maxAbelian hLK ≤ K := by sorry
