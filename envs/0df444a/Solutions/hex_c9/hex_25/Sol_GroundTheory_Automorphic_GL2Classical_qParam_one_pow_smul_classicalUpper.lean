-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.qParam_one_pow_smul_classicalUpper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:46:58.126478+00:00
-- url     : https://prove2.me/submissions/71cb2228-a960-4b23-b59f-c6151b356a2f

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Theorems.hex_71.hex_f4.Thm_GroundTheory_Automorphic_GL2Classical_coe_classicalUpper_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (p : ℕ) [NeZero p]
local notation "𝕢₁" => Function.Periodic.qParam 1
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (j : ℕ) (τ : ℍ) (m : ℕ) :
    𝕢₁ ((toReal (classicalUpper p (j : ℤ)) • τ : ℍ) : ℂ) ^ m =
      Complex.exp (2 * π * I * (τ : ℂ) * m / p) * Complex.exp (2 * π * I * ((j : ℂ) * m) / p) := by
  rw [coe_classicalUpper_smul, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring
end GroundTheory.Automorphic.GL2Classical
