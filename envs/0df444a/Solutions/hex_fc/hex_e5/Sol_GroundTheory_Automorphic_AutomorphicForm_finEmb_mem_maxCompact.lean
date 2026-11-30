-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.finEmb_mem_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:32:17.420112+00:00
-- url     : https://prove2.me/submissions/d450a871-49dc-4372-91ea-4233cae805f4

import Mathlib
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Theorems.hex_d7.hex_9e.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff_forall
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb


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
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {y : AdelicGLn.FiniteAdelicGL K n}
    (hy : y ∈ AdelicGLn.integralFiniteGL K n) : finEmb K n y ∈ maxCompact := by
  rw [AdelicGLn.mem_integralFiniteGL_iff_forall] at hy
  refine ⟨fun w => ?_, fun v => ?_⟩
  · have : infAt w (finEmb K n y) = 1 := by
      show (AdelicGLn.infiniteEquiv K n (AdelicGLn.prodEquiv K n (finEmb K n y)).1) w = 1
      rw [prodEquiv_finEmb, map_one]
      rfl
    rw [this]
    exact one_mem _
  · have : finAt v (finEmb K n y) = AdelicGLn.finiteRestrictedEquiv K n y v := by
      show (AdelicGLn.finiteRestrictedEquiv K n (AdelicGLn.prodEquiv K n (finEmb K n y)).2) v = _
      rw [prodEquiv_finEmb]
    rw [this]
    exact hy v
end GroundTheory.Automorphic.AutomorphicForm
