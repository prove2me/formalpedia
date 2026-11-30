-- Prove2me | Theorems.hex_41.hex_9a.Thm_GlobalTheory_EtC_FreeActSum_orderOf_rootUnit
-- name    : GlobalTheory.EtC.FreeActSum.orderOf_rootUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:01.663963+00:00
-- url     : https://prove2.me/theorems/419a4646-b6a1-5f78-bfc6-cc521fe58328
-- title:
--   Free Act Sum: order Of root Unit
-- statement:
--   The Free Act Sum construction uses the order Of root Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootFreeActionFinsuppSum.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootFreeActionFinsuppSum.lean#L16-L31

import Mathlib
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_a5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootFreeActionFinsuppSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KummerSplit
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FreeActSum

theorem GlobalTheory.EtC.FreeActSum.orderOf_rootUnit {q : ℕ} [NeZero q] {A : Type} [CommRing A] [Nontrivial A] (ζ : Prim q A) :
    orderOf (rootUnit ζ) = q := by sorry
