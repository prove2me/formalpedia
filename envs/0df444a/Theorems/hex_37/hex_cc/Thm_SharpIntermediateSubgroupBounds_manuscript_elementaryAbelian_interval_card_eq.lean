-- Prove2me | Theorems.hex_37.hex_cc.Thm_SharpIntermediateSubgroupBounds_manuscript_elementaryAbelian_interval_card_eq
-- name    : SharpIntermediateSubgroupBounds.manuscript_elementaryAbelian_interval_card_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T05:46:21.62923+00:00
-- url     : https://prove2.me/theorems/37ccd0bd-93c3-4653-8b9f-746a914cd290
-- title:
--   Sharp Intermediate Subgroup Bounds: manuscript elementary Abelian interval card eq
-- statement:
--   Exact subgroup-interval count for the elementary-abelian witness family.
--
--   Source: https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Manuscript.lean#L36-L39
-- source:
--   https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Manuscript.lean#L36-L39

import Definitions.hex_ae.hex_9a.Def_SharpIntermediateSubgroupBounds_Gaussian
import Definitions.hex_d5.hex_71.Def_SharpIntermediateSubgroupBounds_PrimePower
import Definitions.hex_6d.hex_2f.Def_SharpIntermediateSubgroupBounds_GroupMain
import Definitions.hex_1c.hex_38.Def_SharpIntermediateSubgroupBounds_Escape
import Definitions.hex_05.hex_99.Def_SharpIntermediateSubgroupBounds_Manuscript
set_option autoImplicit true
open SharpIntermediateSubgroupBounds
open Filter
noncomputable section
attribute [local instance] SharpIntermediateSubgroupBounds.manuscriptSubgroupIntervalFintype

theorem SharpIntermediateSubgroupBounds.manuscript_elementaryAbelian_interval_card_eq (p n : ℕ)
    [Fact p.Prime] :
    Fintype.card (elementaryAbelianInterval p n) = totalQBinom p n := by sorry
