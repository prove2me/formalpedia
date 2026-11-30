-- Prove2me | Theorems.hex_27.hex_a6.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_exp_mem_unitaryGroup
-- name    : GroundTheory.Automorphic.AutomorphicForm.complexCompM_exp_mem_unitaryGroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:03:50.351975+00:00
-- url     : https://prove2.me/theorems/27a613e1-6513-4c9c-9ead-037cd4c2d5a2
-- title:
--   Automorphic Form: complex Comp M exp mem unitary Group
-- statement:
--   The Automorphic Form construction uses the complex Comp M exp mem unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L415-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L415-L421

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

theorem GroundTheory.Automorphic.AutomorphicForm.complexCompM_exp_mem_unitaryGroup {Y : ArchMatrix K n} (hY : (mat Y)ᴴ = -mat Y)
    (v : {w : InfinitePlace K // IsComplex w}) :
    complexCompM v (NormedSpace.exp Y) ∈ unitaryGroup (Fin n) ℂ := by sorry
