-- Prove2me | Theorems.hex_3d.hex_5b.Thm_GlobalTheory_GamMul_PutNest_main
-- name    : GlobalTheory.GamMul.PutNest.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:48:10.946123+00:00
-- url     : https://prove2.me/theorems/3d5bc0f7-cdbb-5a7d-be5a-0e9692bd6c8e
-- title:
--   Put Nest: main
-- statement:
--   The Put Nest construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L63-L66

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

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

theorem GlobalTheory.GamMul.PutNest.main : ∀ (R : Type) [CommRing R] (n m o o' o₁ o₂ p q p₁ p₂ : ℕ), (∀ X : Matrix (Fin p) (Fin q) R, o₁ + p ≤ m → o₂ + q ≤ m → put n o o' (put m o₁ o₂ X) = put n (o + o₁) (o' + o₂) X) ∧ (∀ (h : p₁ + p₂ = p) (X : Matrix (Fin p₁) (Fin q) R) (Y : Matrix (Fin p₂) (Fin q) R), put n o₁ o₂ ((fromRows X Y).submatrix (stdSum h).symm id) = put n o₁ o₂ X + put n (o₁ + p₁) o₂ Y) ∧ (∀ (h : p₁ + p₂ = p) (X : Matrix (Fin q) (Fin p₁) R) (Y : Matrix (Fin q) (Fin p₂) R), put n o₁ o₂ ((fromCols X Y).submatrix id (stdSum h).symm) = put n o₁ o₂ X + put n o₁ (o₂ + p₁) Y) := by sorry
