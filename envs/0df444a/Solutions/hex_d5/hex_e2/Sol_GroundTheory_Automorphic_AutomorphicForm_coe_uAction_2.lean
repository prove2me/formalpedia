-- Prove2me | solution 2 for GroundTheory.Automorphic.AutomorphicForm.coe_uAction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:59.43237+00:00
-- url     : https://prove2.me/submissions/bc172938-2b0a-44a4-9998-58056d561809

import Mathlib
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_cc.hex_16.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_LeftTranslate
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_a0.hex_43.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ArchSliceUAction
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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (u : UEnv K n) (φ : archSmooth K n) :
    ((uAction u φ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = uActFun u φ := by 
  rfl
