-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.hermitian_invariant_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:34.717485+00:00
-- url     : https://prove2.me/submissions/340c98de-2f1e-4bfa-ae9e-666b1485eff3

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_82.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGDifferentiableAt
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Theorems.hex_22.hex_11.Thm_Formalism_FourierDecayAlt_P_CutMP_TemperedBoundGL3_unipotent_fixes_base_vector
import Theorems.hex_40.hex_16.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_UH
import Theorems.hex_f4.hex_72.Thm_Formalism_FourierDecayAlt_P_B2x7_herm_UH
import Theorems.hex_ac.hex_f3.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_UH
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_e0.hex_bf.Thm_Formalism_FourierDecayAlt_P_Qx3_weyl_cell_mem_unitary
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_2d.hex_a7.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_weyl_cell_mem_unitary
import Theorems.hex_62.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_herm_UH
import Theorems.hex_a8.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
theorem _root_.solution (l : Fin r) {a : ℂ} (ha : a ≠ 0) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (x : Mx k r) (v : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) ((w1 k r l a * x) *ᵥ v) z = herm (Hpk k r) (x *ᵥ v) z := by
  rw [← Matrix.mulVec_mulVec]
  conv_lhs => rw [← unipotent_fixes_base_vector l a hz]
  exact Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH (Qx3.weyl_cell_mem_unitary l ha) _ _
end Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
