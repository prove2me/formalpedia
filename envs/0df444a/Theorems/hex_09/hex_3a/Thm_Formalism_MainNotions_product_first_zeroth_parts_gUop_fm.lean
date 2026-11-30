-- Prove2me | Theorems.hex_09.hex_3a.Thm_Formalism_MainNotions_product_first_zeroth_parts_gUop_fm
-- name    : Formalism.MainNotions.product_first_zeroth_parts.gUop_fm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:33.453038+00:00
-- url     : https://prove2.me/theorems/093ae541-442f-5ba3-a5ac-7a8014ffbb95
-- title:
--   product first zeroth parts: g Uop fm
-- statement:
--   The product first zeroth parts construction uses the g Uop fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L143-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L143-L143

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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

theorem Formalism.MainNotions.product_first_zeroth_parts.gUop_fm (i : ℕ) (v : (D.mem u).A.vT) : gUop (D.fm u) i v = Uop D u i v := by sorry
