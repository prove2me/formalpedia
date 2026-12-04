-- Prove2me | Theorems.hex_09.hex_03.Thm_GroundTheory_Automorphic_AutomorphicForm_archQuad_conj
-- name    : GroundTheory.Automorphic.AutomorphicForm.archQuad_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:57.100876+00:00
-- url     : https://prove2.me/theorems/0903e86b-428e-5991-8feb-8bc7a37e6fc3
-- title:
--   Automorphic Form: arch Quad conj
-- statement:
--   The Automorphic Form construction uses the arch Quad conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L255-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L255-L259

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

theorem GroundTheory.Automorphic.AutomorphicForm.archQuad_conj {k : archGroup K n} (hk : k ∈ archCompact K n) (X : ArchMatrix K n) :
    archQuad (((k : (ArchMatrix K n)ˣ) : ArchMatrix K n) * X *
      (((k⁻¹ : archGroup K n) : (ArchMatrix K n)ˣ) : ArchMatrix K n)) = archQuad X := by sorry
