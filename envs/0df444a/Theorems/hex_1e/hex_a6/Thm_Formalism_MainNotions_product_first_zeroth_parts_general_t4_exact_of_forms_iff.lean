-- Prove2me | Theorems.hex_1e.hex_a6.Thm_Formalism_MainNotions_product_first_zeroth_parts_general_t4_exact_of_forms_iff
-- name    : Formalism.MainNotions.product_first_zeroth_parts.general_t4_exact_of_forms_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:18:12.863037+00:00
-- url     : https://prove2.me/theorems/1ea6b98b-0e8b-56cd-b14e-f18ea6ce66ca
-- title:
--   product first zeroth parts: general t4 exact of forms iff
-- statement:
--   The product first zeroth parts construction uses the general t4 exact of forms iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L150-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L150-L150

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
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.MainNotions.product_first_zeroth_parts.general_t4_exact_of_forms_iff : klinIntertwinesUop (D.fm u) ↔ LevelChainUOperatorCommutation D u := by sorry
