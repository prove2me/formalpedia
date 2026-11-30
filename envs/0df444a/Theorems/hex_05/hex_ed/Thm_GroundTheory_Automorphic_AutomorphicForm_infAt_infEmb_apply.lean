-- Prove2me | Theorems.hex_05.hex_ed.Thm_GroundTheory_Automorphic_AutomorphicForm_infAt_infEmb_apply
-- name    : GroundTheory.Automorphic.AutomorphicForm.infAt_infEmb_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:01:11.396894+00:00
-- url     : https://prove2.me/theorems/05ed625f-17cc-458d-9430-928a0768dc82
-- title:
--   Automorphic Form: inf At inf Emb apply
-- statement:
--   The Automorphic Form construction uses the inf At inf Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L423-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L423-L429

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GroundTheory.Automorphic.AutomorphicForm.infAt_infEmb_apply (x : archGroup K n) (w : InfinitePlace K) (a b : Fin n) :
    Reduction.infAt w (infEmb K n x) a b =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
        (mat ((x : (ArchMatrix K n)ˣ) : ArchMatrix K n) a b) w := by sorry
