-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.continuous_complexCompM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:01:40.936467+00:00
-- url     : https://prove2.me/submissions/b2c7d73e-2868-4217-8e5a-840176ec5add

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_4f.hex_75.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_matHom
import Theorems.hex_04.hex_03.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_complexComp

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
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (v : {w : InfinitePlace K // IsComplex w}) :
    Continuous (complexCompM (K := K) (n := n) v) :=
  (continuous_id.matrix_map (continuous_complexComp v)).comp continuous_matHom
end GroundTheory.Automorphic.AutomorphicForm
