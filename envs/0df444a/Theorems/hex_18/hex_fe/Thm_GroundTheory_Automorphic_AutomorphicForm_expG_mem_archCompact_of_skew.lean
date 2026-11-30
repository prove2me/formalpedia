-- Prove2me | Theorems.hex_18.hex_fe.Thm_GroundTheory_Automorphic_AutomorphicForm_expG_mem_archCompact_of_skew
-- name    : GroundTheory.Automorphic.AutomorphicForm.expG_mem_archCompact_of_skew
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:03:18.827717+00:00
-- url     : https://prove2.me/theorems/18fe9439-0dcb-4582-8e47-66a5ad1bf357
-- title:
--   Automorphic Form: exp G mem arch Compact of skew
-- statement:
--   The Automorphic Form construction uses the exp G mem arch Compact of skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L449-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L449-L497

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.expG_mem_archCompact_of_skew (Z : archLie K n)
    (hZ : (mat (Z : ArchMatrix K n))ᴴ = -mat (Z : ArchMatrix K n)) :
    (isExpLieAlgebra K n).expG Z ∈ archCompact K n := by sorry
