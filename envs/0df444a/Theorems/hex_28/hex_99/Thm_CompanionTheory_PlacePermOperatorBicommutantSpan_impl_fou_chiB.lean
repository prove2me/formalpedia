-- Prove2me | Theorems.hex_28.hex_99.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_impl_fou_chiB
-- name    : CompanionTheory.PlacePermOperatorBicommutantSpan.impl_fou_chiB
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:26:41.422499+00:00
-- url     : https://prove2.me/theorems/28992732-024e-4215-a70b-2f47d77939de
-- title:
--   Place Perm Operator Bicommutant Span: impl fou chi B
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the impl fou chi B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/SqPosOfNe.lean#L118-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/SqPosOfNe.lean#L118-L135

import Definitions.hex_1d.hex_1f.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_IsOpenCoset
import Definitions.hex_44.hex_c9.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_SqPosOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set Matrix
open scoped ENNReal ComplexConjugate MatrixGroups
noncomputable section
open CompanionTheory CompanionTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.CompanionTheory.SW.Core
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]
variable [TopologicalSpace R] [MeasurableSpace R] {ψ : AddChar R ℂ} {h : R} {B : Matrix ι ι R} {μ : Measure (ι → R)}
variable (H : NAQuad ψ h B μ)
include H

theorem CompanionTheory.PlacePermOperatorBicommutantSpan.impl_fou_chiB : Impl ψ h B μ wMat (fou (chiB ψ B) μ) := by sorry
