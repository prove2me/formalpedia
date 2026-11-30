-- Prove2me | Theorems.hex_0a.hex_49.Thm_GlobalTheory_PrimInv_pos_orderTop
-- name    : GlobalTheory.PrimInv.pos_orderTop
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:03:06.162868+00:00
-- url     : https://prove2.me/theorems/0a49665e-ed35-5ee9-aa1b-8634a3f3c859
-- title:
--   Prim Inv: pos order Top
-- statement:
--   The Prim Inv construction uses the pos order Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L157-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L157-L163

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.PrimInv.pos_orderTop (X : HahnSeries ℚ Ω) (h : ∀ r ≤ 0, X.coeff r = 0) : 0 < X.orderTop := by sorry
