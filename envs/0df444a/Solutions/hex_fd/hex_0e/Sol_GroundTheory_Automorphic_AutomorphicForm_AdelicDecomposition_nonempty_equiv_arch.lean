-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.AdelicDecomposition.nonempty_equiv_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:00:42.19184+00:00
-- url     : https://prove2.me/submissions/4800ca54-aa27-4a17-9486-0abacebd6e0f

import Mathlib
import Definitions.hex_9f.hex_54.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKMain
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Theorems.hex_58.hex_24.Thm_GroundTheory_Automorphic_GKTensor_GKLModule_Decomposition_nonempty_equiv_arch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module Filter IsDedekindDomain NumberField GKTensor RestrictedTensor
open GroundTheory.Automorphic.AutomorphicForm
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
open GroundTheory.Automorphic.AutomorphicForm.AdelicDecomposition
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {Mx : AdelicGKModule K n V}
namespace GroundTheory.Automorphic.AutomorphicForm.AdelicDecomposition
theorem _root_.solution (D D' : AdelicDecomposition Mx) :
    Nonempty (D.toDecomposition.π₁.rep.Equiv D'.toDecomposition.π₁.rep) :=
  GKLModule.Decomposition.nonempty_equiv_arch _ _
end GroundTheory.Automorphic.AutomorphicForm.AdelicDecomposition
