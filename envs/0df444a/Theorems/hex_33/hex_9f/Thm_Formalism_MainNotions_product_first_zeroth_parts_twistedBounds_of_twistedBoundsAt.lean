-- Prove2me | Theorems.hex_33.hex_9f.Thm_Formalism_MainNotions_product_first_zeroth_parts_twistedBounds_of_twistedBoundsAt
-- name    : Formalism.MainNotions.product_first_zeroth_parts.twistedBounds_of_twistedBoundsAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:08:09.231534+00:00
-- url     : https://prove2.me/theorems/339faa04-5c41-599a-9765-20912145c498
-- title:
--   product first zeroth parts: twisted Bounds of twisted Bounds At
-- statement:
--   The product first zeroth parts construction uses the twisted Bounds of twisted Bounds At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L293-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L293-L296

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
variable (D : D7)
variable {D}
variable (D)
variable {D}

theorem Formalism.MainNotions.product_first_zeroth_parts.twistedBounds_of_twistedBoundsAt (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (C : ℝ)
    (h : ∀ μ, UnrT D Dx u μ → TwistedBoundsAt T u μ C) : TwistedBounds Dx T u C := by sorry
