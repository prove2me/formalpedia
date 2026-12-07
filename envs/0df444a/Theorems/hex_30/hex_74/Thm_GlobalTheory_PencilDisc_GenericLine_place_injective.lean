-- Prove2me | Theorems.hex_30.hex_74.Thm_GlobalTheory_PencilDisc_GenericLine_place_injective
-- name    : GlobalTheory.PencilDisc.GenericLine.place_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:55:48.614724+00:00
-- url     : https://prove2.me/theorems/3074f5dd-0e35-565f-8caa-3e5e09c3adbd
-- title:
--   Generic Line: place injective
-- statement:
--   The Generic Line construction uses the place injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreduciblePencilLinePolynomialGenericLine.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreduciblePencilLinePolynomialGenericLine.lean#L43-L45

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_cc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreduciblePencilLinePolynomialGenericLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.HSChoice GlobalTheory.PencilDisc
open GlobalTheory GlobalTheory.PencilDisc GlobalTheory.PencilDisc.GenericLine
variable (F : Type) [Field F] (D N : ℕ)

theorem GlobalTheory.PencilDisc.GenericLine.place_injective : Function.Injective (place D N) := by sorry
