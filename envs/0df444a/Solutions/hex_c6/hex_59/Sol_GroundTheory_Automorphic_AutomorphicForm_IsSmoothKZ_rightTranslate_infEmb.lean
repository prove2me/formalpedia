-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.IsSmoothKZ.rightTranslate_infEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:31:40.246543+00:00
-- url     : https://prove2.me/submissions/0e747a3f-c9a6-4fc2-9f89-b555fa5866bf

import Mathlib
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Theorems.hex_80.hex_13.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_rightTranslate_of_mem_maxCompact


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
namespace IsSmoothKZ
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsSmoothKZ φ)
    {a : archGroup K n} (ha : a ∈ archCompact K n) : IsSmoothKZ (rightTranslate (infEmb K n a) φ) where
  isLeftInvariant := hφ.isLeftInvariant.translate _
  isSmooth := hφ.isSmooth.rightTranslate_infEmb a
  isKFinite := hφ.isKFinite.rightTranslate_of_mem_maxCompact ha
  isZFinite := hφ.isZFinite.map_rtInf a
end IsSmoothKZ
end GroundTheory.Automorphic.AutomorphicForm
