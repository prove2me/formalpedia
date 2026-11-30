-- Prove2me | Theorems.hex_24.hex_08.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_smul
-- name    : GroundTheory.Automorphic.AutomorphicForm.realCompM_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:57:14.150433+00:00
-- url     : https://prove2.me/theorems/24087d1d-ceaf-56e9-88f6-d09df640e2d8
-- title:
--   Automorphic Form: real Comp M smul
-- statement:
--   The Automorphic Form construction uses the real Comp M smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L371-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L371-L374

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

theorem GroundTheory.Automorphic.AutomorphicForm.realCompM_smul (v : {w : InfinitePlace K // IsReal w}) (c : ℝ) (X : ArchMatrix K n) :
    realCompM v (c • X) = c • realCompM v X := by sorry
