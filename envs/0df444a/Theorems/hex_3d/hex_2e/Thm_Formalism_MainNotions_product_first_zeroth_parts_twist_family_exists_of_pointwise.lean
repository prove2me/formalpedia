-- Prove2me | Theorems.hex_3d.hex_2e.Thm_Formalism_MainNotions_product_first_zeroth_parts_twist_family_exists_of_pointwise
-- name    : Formalism.MainNotions.product_first_zeroth_parts.twist_family_exists_of_pointwise
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:17:19.708274+00:00
-- url     : https://prove2.me/theorems/3d2ec9c2-9936-597f-9af9-1a6f05b10765
-- title:
--   product first zeroth parts: twist family exists of pointwise
-- statement:
--   The product first zeroth parts construction uses the twist family exists of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L348-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L348-L350

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.product_first_zeroth_parts.twist_family_exists_of_pointwise (h : TwistPointwiseFamilyExists Fm) : TwistFamilyStatementExists Fm := by sorry
