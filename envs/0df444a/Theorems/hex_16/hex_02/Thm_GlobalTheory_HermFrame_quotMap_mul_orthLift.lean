-- Prove2me | Theorems.hex_16.hex_02.Thm_GlobalTheory_HermFrame_quotMap_mul_orthLift
-- name    : GlobalTheory.HermFrame.quotMap_mul_orthLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T14:19:21.036811+00:00
-- url     : https://prove2.me/theorems/160229af-fb39-4d1b-b065-552fd3ec5eba
-- title:
--   Herm Frame: quot Map mul orth Lift
-- statement:
--   The Herm Frame construction uses the quot Map mul orth Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LeTwoMulOfForallScale.lean#L368-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LeTwoMulOfForallScale.lean#L368-L369

import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate
open scoped ComplexOrder MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.HermFrame
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
variable [DecidableEq m] [DecidableEq l]
variable {H : Matrix (m ⊕ l) (m ⊕ l) ℂ}

theorem GlobalTheory.HermFrame.quotMap_mul_orthLift (H : Matrix (m ⊕ l) (m ⊕ l) ℂ) : quotMap m l * orthLift H = 1 := by sorry
