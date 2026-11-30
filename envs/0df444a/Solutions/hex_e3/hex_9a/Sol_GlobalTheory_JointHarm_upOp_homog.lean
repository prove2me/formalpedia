-- Prove2me | solution 1 for GlobalTheory.JointHarm.upOp_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:14:42.313165+00:00
-- url     : https://prove2.me/submissions/6c51c5c4-89a2-4f00-aff2-935549ea4fde

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Theorems.hex_e5.hex_cc.Thm_GlobalTheory_JointHarm_upOp_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d : ℕ) (P : Pol p q r s)
    (hP : P.IsHomogeneous d) : (upOp M P).IsHomogeneous (d + 2) := by
  rw [upOp_apply]
  refine IsHomogeneous.sum _ _ _ fun l _ => IsHomogeneous.sum _ _ _ fun l' _ => ?_
  split_ifs
  · refine (homogeneousSubmodule _ ℂ (d + 2)).smul_mem _ ?_
    have := ((isHomogeneous_X ℂ l).mul (isHomogeneous_X ℂ l')).mul hP
    rwa [add_comm] at this
  · exact isHomogeneous_zero _ _ _
end GlobalTheory.JointHarm
