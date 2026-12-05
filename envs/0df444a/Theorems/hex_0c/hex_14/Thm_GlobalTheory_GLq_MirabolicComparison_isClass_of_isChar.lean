-- Prove2me | Theorems.hex_0c.hex_14.Thm_GlobalTheory_GLq_MirabolicComparison_isClass_of_isChar
-- name    : GlobalTheory.GLq.MirabolicComparison.isClass_of_isChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:18:46.736154+00:00
-- url     : https://prove2.me/theorems/0c14212e-5e99-58b1-9f87-4dd0c10863f6
-- title:
--   Mirabolic Comparison: is Class of is Char
-- statement:
--   The Mirabolic Comparison construction uses the is Class of is Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MirabolicTraceGeWhittakerDimensionGLn.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MirabolicTraceGeWhittakerDimensionGLn.lean#L54-L58

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTracePatternIdempotentExchangeStatement
import Definitions.hex_ae.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceUnitriangularColumnVanishingIdempotentEqSumStatement
import Definitions.hex_f9.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeFieldStatement
import Definitions.hex_98.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecompStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_0d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MirabolicTraceGeWhittakerDimensionGLn
import Theorems.hex_f4.hex_59.Thm_GlobalTheory_CharDec_isClass_of_isChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.MirabolicComparison

theorem GlobalTheory.GLq.MirabolicComparison.isClass_of_isChar {G : Type} [Group G] {χ : G → ℂ} (h : IsChar χ) : IsClass χ := by sorry
