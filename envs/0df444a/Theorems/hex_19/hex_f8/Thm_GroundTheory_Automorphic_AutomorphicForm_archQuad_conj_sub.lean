-- Prove2me | Theorems.hex_19.hex_f8.Thm_GroundTheory_Automorphic_AutomorphicForm_archQuad_conj_sub
-- name    : GroundTheory.Automorphic.AutomorphicForm.archQuad_conj_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:51.303371+00:00
-- url     : https://prove2.me/theorems/19f874e5-6771-59c9-85b8-f15b77b396b7
-- title:
--   Automorphic Form: arch Quad conj sub
-- statement:
--   The Automorphic Form construction uses the arch Quad conj sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L386-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L386-L394

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.archQuad_conj_sub {k : archGroup K n} (hk : k ∈ archCompact K n) (a : archGroup K n) :
    archQuad (archVal (k * a * k⁻¹) - 1) = archQuad (archVal a - 1) := by sorry
