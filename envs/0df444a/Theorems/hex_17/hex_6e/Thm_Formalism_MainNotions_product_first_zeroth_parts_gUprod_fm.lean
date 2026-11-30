-- Prove2me | Theorems.hex_17.hex_6e.Thm_Formalism_MainNotions_product_first_zeroth_parts_gUprod_fm
-- name    : Formalism.MainNotions.product_first_zeroth_parts.gUprod_fm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:32.776097+00:00
-- url     : https://prove2.me/theorems/176ebe4c-0b30-5d3e-b5c7-966fdb0a8cac
-- title:
--   product first zeroth parts: g Uprod fm
-- statement:
--   The product first zeroth parts construction uses the g Uprod fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L147-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L147-L147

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

theorem Formalism.MainNotions.product_first_zeroth_parts.gUprod_fm (i : ℕ) (w) : gUprod (D.fm u) (tops D) i w = Uprod D u i w := by sorry
