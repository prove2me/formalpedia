-- Prove2me | Theorems.hex_00.hex_59.Thm_GlobalTheory_T_prismLocalization_span_nonZeroDivisor_bounded_torsion
-- name    : GlobalTheory.T.prismLocalization_span_nonZeroDivisor_bounded_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:08:36.574517+00:00
-- url     : https://prove2.me/theorems/005981e4-f1f4-5ca3-928b-51eef36449e4
-- title:
--   T: prism Localization span non Zero Divisor bounded torsion
-- statement:
--   The T construction uses the prism Localization span non Zero Divisor bounded torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismLocalizationSpanNonZeroDivisorBoundedTorsioStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismLocalizationSpanNonZeroDivisorBoundedTorsioStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismLocalizationSpanNonZeroDivisorBoundedTorsio
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_b5.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismLocalizationSpanNonZeroDivisorBoundedTorsioStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prismLocalization_span_nonZeroDivisor_bounded_torsion : ∀ (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R] (B : Obj l R) (f d : B.A), GenAway B f d → ∀ M : Submonoid B.A, f ∈ M → B.I.map (algebraMap B.A (Localization M)) = Ideal.span {algebraMap B.A (Localization M) d} ∧ algebraMap B.A (Localization M) d ∈ nonZeroDivisors (Localization M) ∧ ∃ N : ℕ, ∀ (x : Localization M) (m : ℕ), (l : Localization M) ^ m * x ∈ Ideal.span {algebraMap B.A (Localization M) d} → (l : Localization M) ^ N * x ∈ Ideal.span {algebraMap B.A (Localization M) d} := by sorry
