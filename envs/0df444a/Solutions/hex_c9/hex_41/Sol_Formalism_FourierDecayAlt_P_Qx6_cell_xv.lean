-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.cell_xv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:01:24.726698+00:00
-- url     : https://prove2.me/submissions/8025d530-73b2-499a-83c3-fde86963fac9

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_c5.hex_b1.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_first_basis
import Theorems.hex_10.hex_4e.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_fvec
import Theorems.hex_ab.hex_57.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_posL_e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (z' : Fin (2 * r + k + 1) → ℂ) (l : Fin r) (j : Fin (mdim k r l.castSucc)) :
    xv k r z' l.castSucc j = if j = e0 k l then 1 else 0 := by
  unfold xv
  rw [cell_fvec]
  by_cases h : j = e0 k l
  · subst h
    simp [level_position_first_basis, bvec]
  · have : posL k r l.castSucc j ≠ eI k r l := fun h' => h ((cell_posL_e l j).1 h')
    simp [h, this, bvec]
end Formalism.FourierDecayAlt.P.Qx6
