-- Prove2me | Theorems.hex_07.hex_0e.Thm_GlobalTheory_GamMul_PutNest_part3
-- name    : GlobalTheory.GamMul.PutNest.part3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:28.837179+00:00
-- url     : https://prove2.me/theorems/070e1c72-5094-5800-9606-c8908432f82c
-- title:
--   Put Nest: part3
-- statement:
--   The Put Nest construction uses the part3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L47-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L47-L61

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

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
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.PutNest

theorem GlobalTheory.GamMul.PutNest.part3 {R : Type} [CommRing R] (n o₁ o₂ p q p₁ p₂ : ℕ) (h : p₁ + p₂ = p) (X : Matrix (Fin q) (Fin p₁) R)
    (Y : Matrix (Fin q) (Fin p₂) R) :
    put n o₁ o₂ ((fromCols X Y).submatrix id (stdSum h).symm) = put n o₁ o₂ X + put n o₁ (o₂ + p₁) Y := by sorry
