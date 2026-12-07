-- Prove2me | solution 2 for GroundTheory.Automorphic.HermitianForm.toSesq_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:45:31.840734+00:00
-- url     : https://prove2.me/submissions/a992e5dc-b2ec-43f2-8716-020201523ab9

import Mathlib
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {V V' V'' : Type*} [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']
  [AddCommGroup V''] [Module E V'']
open GroundTheory.Automorphic.HermitianForm
theorem solution (h : HermitianForm F E V) (c : E) (x y : V) :
    h.toSesq x (c • y) = c * h.toSesq x y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
