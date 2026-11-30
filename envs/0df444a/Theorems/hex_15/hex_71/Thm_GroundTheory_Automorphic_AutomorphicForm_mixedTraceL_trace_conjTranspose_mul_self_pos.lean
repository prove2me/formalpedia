-- Prove2me | Theorems.hex_15.hex_71.Thm_GroundTheory_Automorphic_AutomorphicForm_mixedTraceL_trace_conjTranspose_mul_self_pos
-- name    : GroundTheory.Automorphic.AutomorphicForm.mixedTraceL_trace_conjTranspose_mul_self_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:57:14.108741+00:00
-- url     : https://prove2.me/theorems/15710cd2-073e-56bf-b179-92d703f1eaa9
-- title:
--   Automorphic Form: mixed Trace L trace conj Transpose mul self pos
-- statement:
--   The Automorphic Form construction uses the mixed Trace L trace conj Transpose mul self pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L72-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L72-L90

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open scoped Classical

theorem GroundTheory.Automorphic.AutomorphicForm.mixedTraceL_trace_conjTranspose_mul_self_pos {A : Matrix (Fin n) (Fin n) (mixedSpace K)}
    (hA : A ≠ 0) : 0 < mixedTraceL K (trace (Aᴴ * A)) := by sorry
