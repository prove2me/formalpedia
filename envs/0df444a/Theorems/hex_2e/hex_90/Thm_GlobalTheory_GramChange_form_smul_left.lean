-- Prove2me | Theorems.hex_2e.hex_90.Thm_GlobalTheory_GramChange_form_smul_left
-- name    : GlobalTheory.GramChange.form_smul_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:55:17.286773+00:00
-- url     : https://prove2.me/theorems/2e901ed2-868a-53e0-8650-3f62f99adace
-- title:
--   Gram Change: form smul left
-- statement:
--   The Gram Change construction uses the form smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamGramDetEqNormSqBasisDetMul.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamGramDetEqNormSqBasisDetMul.lean#L28-L30

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_75.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamGramDetEqNormSqBasisDetMul
import Theorems.hex_52.hex_e1.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
open GlobalTheory GlobalTheory.GramChange
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

theorem GlobalTheory.GramChange.form_smul_left (nm : HermFam F V) (σ : F →+* ℂ) (a : F) (x y : V) :
    nm.form σ (a • x) y = starRingEnd ℂ (σ a) * nm.form σ x y := by sorry
