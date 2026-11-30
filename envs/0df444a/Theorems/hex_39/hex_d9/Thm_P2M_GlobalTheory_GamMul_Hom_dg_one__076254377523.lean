-- Prove2me | Theorems.hex_39.hex_d9.Thm_P2M_GlobalTheory_GamMul_Hom_dg_one__076254377523
-- name    : P2M_GlobalTheory_GamMul_Hom_dg_one__076254377523
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:09.98126+00:00
-- url     : https://prove2.me/theorems/39d9021d-cc05-585e-923b-36e8b6896a3b
-- title:
--   P2 M Global Theory Gam Mul Hom dg one  076254377523: P2 M Global Theory Gam Mul Hom dg one  076254377523
-- statement:
--   The P2 M Global Theory Gam Mul Hom dg one  076254377523 construction uses the P2 M Global Theory Gam Mul Hom dg one  076254377523 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L70-L76

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Hom
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_GamMul_Hom_dg_one__076254377523 (n o p : ℕ) : dg n o (1 : GL (Fin p) R) = 1 := by sorry

alias «GlobalTheory».«GamMul».«Hom».«dg_one'» := P2M_GlobalTheory_GamMul_Hom_dg_one__076254377523
