-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.apply_mul_toOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:22:02.367528+00:00
-- url     : https://prove2.me/submissions/3d6fa8f3-fe61-43a6-8b72-f3727bd0478b

import Mathlib
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Theorems.hex_85.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_centralSection_of_mem
import Theorems.hex_78.hex_d2.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_toOne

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
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n)
    (x g : AdelicGLn.AdelicGL K n) :
    (φ : AdelicGLn.AdelicGL K n → ℂ) (x * (toOne g : AdelicGLn.AdelicGL K n)) =
      (φ : AdelicGLn.AdelicGL K n → ℂ) (x * g) := by
  rw [coe_toOne, ← map_inv, ← mul_assoc]
  exact apply_mul_centralSection_of_mem hφ _ _
end GroundTheory.Automorphic.AutomorphicForm
