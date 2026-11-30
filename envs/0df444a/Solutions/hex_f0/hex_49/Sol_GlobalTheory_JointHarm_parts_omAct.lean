-- Prove2me | solution 1 for GlobalTheory.JointHarm.parts_omAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:10:42.176128+00:00
-- url     : https://prove2.me/submissions/0a51ecb5-b110-44a6-ac75-b377393d1b49

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Theorems.hex_c2.hex_fd.Thm_GlobalTheory_JointHarm_parts_of_add
import Theorems.hex_56.hex_1d.Thm_GlobalTheory_JointHarm_omAct_odd
import Theorems.hex_e3.hex_9a.Thm_GlobalTheory_JointHarm_upOp_homog
import Theorems.hex_41.hex_0f.Thm_GlobalTheory_JointHarm_dnOp_homog
import Theorems.hex_59.hex_83.Thm_GlobalTheory_JointHarm_dnOp_low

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
theorem _root_.solution {M : Matrix (Ln p q r s) (Ln p q r s) ℂ} (h : Odd' M) (P : Pol p q r s) :
    plusPart (omAct p q r s M) P = upOp M P ∧ minusPart (omAct p q r s M) P = dnOp M P := by
  rw [omAct_odd h]
  exact parts_of_add _ _ (upOp_homog M) (dnOp_homog M) (dnOp_low M) P
end GlobalTheory.JointHarm
