-- Prove2me | Theorems.hex_28.hex_8f.Thm_GlobalTheory_T_mem_span_singleton_of_bounded_torsion_of_adic_limit
-- name    : GlobalTheory.T.mem_span_singleton_of_bounded_torsion_of_adic_limit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:07:47.66748+00:00
-- url     : https://prove2.me/theorems/288fca31-1d1a-5710-930d-d9c551ecc8b3
-- title:
--   T: mem span singleton of bounded torsion of adic limit
-- statement:
--   The T construction uses the mem span singleton of bounded torsion of adic limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanSingletonClosedOfBoundedTorsionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanSingletonClosedOfBoundedTorsionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanSingletonClosedOfBoundedTorsion
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_e6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanSingletonClosedOfBoundedTorsionStatement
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

theorem GlobalTheory.T.mem_span_singleton_of_bounded_torsion_of_adic_limit : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (d : A) (N : ℕ), d ∈ nonZeroDivisors A → (∀ (x : A) (m : ℕ), (l : A) ^ m * x ∈ Ideal.span {d} → (l : A) ^ N * x ∈ Ideal.span {d}) → IsAdicComplete (Ideal.span {(l : A)} ⊔ Ideal.span {d}) A → ∀ x : A, (∀ n : ℕ, ∃ z, x - d * z ∈ (Ideal.span {(l : A)} ⊔ Ideal.span {d}) ^ n) → x ∈ Ideal.span {d} := by sorry
