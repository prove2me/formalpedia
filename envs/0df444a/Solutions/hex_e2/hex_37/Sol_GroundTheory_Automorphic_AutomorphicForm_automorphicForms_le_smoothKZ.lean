-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.automorphicForms_le_smoothKZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:35:14.050265+00:00
-- url     : https://prove2.me/submissions/34a00812-018d-41f7-bd87-ed74ab04d6f4

import Mathlib
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Theorems.hex_7e.hex_ee.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_isSmoothKZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution : automorphicForms K n ≤ smoothKZ K n :=
  fun _ hφ => hφ.isSmoothKZ
end GroundTheory.Automorphic.AutomorphicForm
