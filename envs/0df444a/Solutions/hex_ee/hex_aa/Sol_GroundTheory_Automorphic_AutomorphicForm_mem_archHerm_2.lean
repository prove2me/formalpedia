-- Prove2me | solution 2 for GroundTheory.Automorphic.AutomorphicForm.mem_archHerm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:38.314053+00:00
-- url     : https://prove2.me/submissions/0e2ef863-6cf8-4d79-ad64-11f5667fc555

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
theorem solution {X : (isExpLieAlgebra K n).lieSubalgebra} :
    X ∈ archHerm K n ↔ (mat (X : ArchMatrix K n))ᴴ = mat (X : ArchMatrix K n) := by 
  exact Iff.rfl
