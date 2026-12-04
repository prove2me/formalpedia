-- Prove2me | Theorems.hex_04.hex_c5.Thm_GlobalTheory_GLq_DegDer_one_eq_sum_der
-- name    : GlobalTheory.GLq.DegDer.one_eq_sum_der
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:38:59.128691+00:00
-- url     : https://prove2.me/theorems/04c5a36f-788a-5912-86e7-95c3f599be46
-- title:
--   Deg Der: one eq sum der
-- statement:
--   The Deg Der construction uses the one eq sum der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassFunctionDegreeEqSumDerivatives.lean#L75-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassFunctionDegreeEqSumDerivatives.lean#L75-L93

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_87.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicClassFunBlockDiagonalEqSumDerivatives
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GgOneAndIsClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_26.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassFunctionDegreeEqSumDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.DegDer
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.DegDer.one_eq_sum_der : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (n : ℕ) (χ : Gn g n → ℂ),
    0 < n → IsClass χ → χ 1 = ∑ m ∈ Finset.range n, der ψ m χ 1 * ∏ i ∈ Finset.Ico (m + 1) n, ((g : ℂ) ^ i - 1) := by sorry
