-- Prove2me | Theorems.hex_29.hex_a9.Thm_GlobalTheory_GLq_isClass_of_isIrr
-- name    : GlobalTheory.GLq.isClass_of_isIrr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:01:56.41655+00:00
-- url     : https://prove2.me/theorems/29a9424e-bc59-5926-8cc4-8d5931b94e73
-- title:
--   GLq: is Class of is Irr
-- statement:
--   The GLq construction uses the is Class of is Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerDimensionCuspidalGreenDegreeEqOne.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerDimensionCuspidalGreenDegreeEqOne.lean#L14-L18

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_00.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZero
import Definitions.hex_e8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassFunctionDegreeEqSumDerivativesStatement
import Definitions.hex_0f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionCuspidalGreenDegreeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq
open Polynomial Formalism.MainNotions.ArithmeticCylinders
open scoped Classical

theorem GlobalTheory.GLq.isClass_of_isIrr {G : Type} [Group G] {χ : G → ℂ} (h : IsIrr χ) : IsClass χ := by sorry
